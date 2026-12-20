import Lean.Server.Rpc.RequestHandling
import Distill.Core.Document
import Distill.Core.Invariants
import Distill.Informalize

/-!
# Distill Structured Bidirectional RPC Interface

Exposes the Lean LSP RPC methods powering Distill's unified document editor:
- `Distill.translate`: legacy line-oriented compatibility endpoint
- `Distill.inspect`: structured `DocumentInspection` (`schemaVersion := 2`, backward-compatible
  with v1) with persistent declaration/step IDs, `anchorHash` (Condition 5), `sourceMode`,
  `englishSource?`, `leanSource?`, hoverable semantic atoms, `VerificationSummary`, and
  `InfoTree`-derived `semanticTokens`
- `Distill.goalAt`: on-demand Lean + English proof context at 0-based `{ line, character }`
- `Distill.resolveAtom`: on-demand hover metadata (with full `def` body on definition hover)
- `Distill.expandStep`: on-demand sub-step expansion
- `Distill.convertStep`: per-step bidirectional conversion (`lean` ↔ `english`) returning the
  exact replacement span and target-language source text.
-/

open Lean Server Elab Meta Distill.Core Distill.Informalize

namespace Distill

/-! ## Legacy Line-Oriented Compatibility (`Distill.translate`) -/

structure TranslateParams where
  deriving FromJson, ToJson

def translateTree (tree : InfoTree) : IO (Array LineTranslation) := do
  let res ← informalizeTree tree
  return res.flatMap (·.2.1)

def translateTrees (trees : Array InfoTree) : IO (Array LineTranslation) := do
  let lines ← trees.flatMapM translateTree
  return (lines.toList.mergeSort (·.line ≤ ·.line)).toArray

@[server_rpc_method]
def translate (_ : TranslateParams) : RequestM (RequestTask (Array LineTranslation)) := do
  let doc ← RequestM.readDoc
  RequestM.mapTaskCostly doc.cmdSnaps.waitAll fun (snaps, _) =>
    translateTrees (snaps.toArray.map (·.infoTree))

/-! ## InfoTree Semantic Tokens -/

private def classifyConstM (decl : Name) : MetaM String := do
  if decl == ``sorryAx then return "sorry"
  let env ← getEnv
  match env.find? decl with
  | some (.thmInfo _) => return "theorem"
  | some (.ctorInfo _) => return "constructor"
  | some (.inductInfo _) => return "type"
  | some (.defnInfo info) => return if info.type.isSort then "type" else "definition"
  | some (.axiomInfo info) =>
    let isP ← try Meta.isProp info.type catch _ => pure false
    return if isP then "theorem" else "definition"
  | _ => return "definition"

def extractSemanticTokens (tree : InfoTree) : IO (Array SemanticToken) := do
  let some ctx := commandContext? tree | return #[]
  let fm := ctx.fileMap
  let mut tokens : Array SemanticToken := #[]
  let mut seen : Std.HashSet (Nat × Nat × Nat) := {}
  let addTok (pos endPos : String.Pos.Raw) (tokType : String) (leanName? : Option String)
      (tokens : Array SemanticToken) (seen : Std.HashSet (Nat × Nat × Nat)) :
      Array SemanticToken × Std.HashSet (Nat × Nat × Nat) :=
    let start := fm.toPosition pos
    let stop := fm.toPosition endPos
    if start.line != stop.line || stop.column ≤ start.column then (tokens, seen)
    else
      let key := (start.line - 1, start.column, stop.column - start.column)
      if seen.contains key then (tokens, seen)
      else (tokens.push { line := key.1, startChar := key.2.1, length := key.2.2,
                          tokenType := tokType, leanName? }, seen.insert key)
  let infos := tree.deepestNodes fun _ info _ =>
    match info with
    | .ofTermInfo ti => if ti.stx.isIdent then some (Sum.inl ti) else none
    | .ofTacticInfo ti => if (ti.stx.getPos? (canonicalOnly := true)).isSome then some (Sum.inr ti) else none
    | _ => none
  for item in infos do
    match item with
    | .inl ti =>
      if let (some pos, some endPos) :=
          (ti.stx.getPos? (canonicalOnly := true), ti.stx.getTailPos? (canonicalOnly := true)) then
        match ti.expr.consumeMData with
        | .const c _ =>
          let tokType ← try ctx.runMetaM ti.lctx (classifyConstM c) catch _ => pure "definition"
          let (t', s') := addTok pos endPos tokType (some (toString c)) tokens seen
          tokens := t'; seen := s'
        | .fvar fv =>
          let isPropVar ← match ti.lctx.find? fv with
            | some ldecl =>
              try ctx.runMetaM ti.lctx (Meta.isProp ldecl.type) catch _ => pure false
            | none => pure false
          let tokType := if isPropVar then "hypothesis" else "variable"
          let name? := (ti.lctx.find? fv).map (fun d => toString d.userName.eraseMacroScopes)
          let (t', s') := addTok pos endPos tokType name? tokens seen
          tokens := t'; seen := s'
        | _ => pure ()
    | .inr ti =>
      if let some head := ti.stx.getHead? then
        if let (some pos, some endPos) :=
            (head.getPos? (canonicalOnly := true), head.getTailPos? (canonicalOnly := true)) then
          let raw := (head.reprint.getD "").trimAscii.toString
          if raw == "sorry" || raw == "admit" then
            let (t', s') := addTok pos endPos "sorry" (some raw) tokens seen
            tokens := t'; seen := s'
  return tokens


/-- Extract maximal elaborated term/prop math spans from an `InfoTree`, rendering each
expression to LaTeX directly from Lean's elaborated `Expr` and the active notation registry. -/
private def isPlainProseOrIdent (raw : String) : Bool :=
  -- Reject bare words, dotted Lean names (e.g. `Distill.Set.Subset.`), or hyphenated prose
  -- that contain no math symbols, operators, or application parentheses.
  let hasMathChar := raw.any fun c =>
    c == '=' || c == '≠' || c == '<' || c == '>' || c == '≤' || c == '≥' ||
    c == '∈' || c == '∉' || c == '⊆' || c == '⊂' || c == '⊇' || c == '∩' || c == '∪' ||
    c == '∅' || c == '→' || c == '↔' || c == '⇒' || c == '⇔' || c == '∀' || c == '∃' ||
    c == '∧' || c == '∨' || c == '¬' || c == '×' || c == '∘' || c == '⊞' ||
    c == '+' || c == '*' || c == '/' || c == '^' || c == '(' || c == ')' ||
    c == '{' || c == '}' || c == '[' || c == ']' || c == '\\' || c == '∖'
  !hasMathChar

def extractMathSpans (tree : InfoTree) : IO (Array MathSpan) := do
  let some topCtx := commandContext? tree | return #[]
  let fm := topCtx.fileMap
  let rawNodes := tree.collectNodesBottomUp fun ctx info _ acc =>
    match info with
    | .ofTermInfo ti =>
      if ti.isBinder then
        match ti.stx.getPos? (canonicalOnly := true), ti.stx.getTailPos? (canonicalOnly := true) with
        | some pos, some endPos =>
          let start := fm.toPosition pos
          let stop := fm.toPosition endPos
          let rawSrc := (String.Pos.Raw.extract fm.source pos endPos).trimAscii.toString
          let cs := rawSrc.toList
          let isSubVar := match cs with | c :: r => c.isAlpha && r.all (fun ch => ch.isDigit || ch == '_' || ch == '\'') | [] => false
          let okVar := ti.stx.isIdent && start.line == stop.line && stop.column > start.column &&
            !rawSrc.isEmpty && !rawSrc.contains '.' && !rawSrc.contains '-' &&
            (rawSrc.length == 1 || isSubVar)
          if okVar then
            (ctx, ti, start.line - 1, start.column, stop.line - 1, stop.column, rawSrc) :: acc
          else acc
        | _, _ => acc
      else
        match ti.stx.getPos? (canonicalOnly := true), ti.stx.getTailPos? (canonicalOnly := true) with
        | some pos, some endPos =>
          let start := fm.toPosition pos
          let stop := fm.toPosition endPos
          let stxKind := ti.stx.getKind.toString
          let rawSrc := (String.Pos.Raw.extract fm.source pos endPos).trimAscii.toString
          if start.line == stop.line && stop.column > start.column && !rawSrc.isEmpty then
            if stxKind == "Lean.Parser.Command.declId" || stxKind.startsWith "Distill." then
              acc
            else if ti.stx.isIdent then
              match ti.expr.consumeMData with
              | .const c _ =>
                if c == ``EmptyCollection.emptyCollection then
                  (ctx, ti, start.line - 1, start.column, stop.line - 1, stop.column, rawSrc) :: acc
                else acc
              | .fvar _ =>
                let cs := rawSrc.toList
                let isSubVar := match cs with | c :: r => c.isAlpha && r.all (fun ch => ch.isDigit || ch == '_' || ch == '\'') | [] => false
                let okVar := !rawSrc.contains '.' && !rawSrc.contains '-' &&
                  (rawSrc.length == 1 || isSubVar)
                if okVar then
                  (ctx, ti, start.line - 1, start.column, stop.line - 1, stop.column, rawSrc) :: acc
                else acc
              | _ => acc
            else if !isPlainProseOrIdent rawSrc then
              (ctx, ti, start.line - 1, start.column, stop.line - 1, stop.column, rawSrc) :: acc
            else acc
          else acc
        | _, _ => acc
    | _ => acc
  -- Sort by (startLine asc, startCol asc, spanLen desc) and keep maximal non-overlapping spans per line
  let sorted := rawNodes.mergeSort fun a b =>
    let (_, _, al, ac, _, ae, _) := a
    let (_, _, bl, bc, _, be, _) := b
    if al != bl then al < bl
    else if ac != bc then ac < bc
    else (ae - ac) > (be - bc)
  let mut kept : Array (ContextInfo × TermInfo × Nat × Nat × Nat × Nat × String) := #[]
  for item in sorted do
    let (_, _, ln, sc, _, ec, _) := item
    let covered := kept.any fun (_, _, kln, ksc, _, kec, _) =>
      kln == ln && ksc <= sc && ec <= kec
    if !covered then
      kept := kept.push item
  let mut spans : Array MathSpan := #[]
  for (ctx, ti, sl, sc, el, ec, raw) in kept do
    let e := ti.expr.consumeMData
    if !e.hasSorry && !e.getUsedConstants.contains ``sorryAx then
      let latex ← try ctx.runMetaM ti.lctx (exprToLatex e) catch _ => pure raw
      if (latex.splitOn "sorry").length <= 1 then
        spans := spans.push { startLine := sl, startCol := sc, endLine := el, endCol := ec, raw, latex }
  return spans

/-! ## Structured Document Inspection (`Distill.inspect`) -/

structure InspectParams where
  deriving FromJson, ToJson

def inspectTree (tree : InfoTree) (hasErrors : Bool := false) :
    IO (Array InteractiveDecl × Array SemanticToken × Array LineTranslation) := do
  let tokens ← try extractSemanticTokens tree catch _ => pure #[]
  let res ← informalizeTree tree (hasErrors := hasErrors)
  let decls := res.map (·.1)
  let lines := res.flatMap (·.2.1)
  return (decls, tokens, lines)

def inspectTreesWithStatus (entries : Array (InfoTree × Bool)) : IO DocumentInspection := do
  let mut tokens : Array SemanticToken := #[]
  let mut mathSpans : Array MathSpan := #[]
  let mut extractedWithErr : Array (ExtractedDecl × Bool) := #[]
  let mut fileNotations : Array (Name × NotationEntry) := #[]
  let mut lastEnv? : Option Environment := none
  for (tree, hasErr) in entries do
    let t ← try extractSemanticTokens tree catch _ => pure #[]
    tokens := tokens ++ t
    let ms ← try extractMathSpans tree catch _ => pure #[]
    mathSpans := mathSpans ++ ms
    if let some ctx := commandContext? tree then
      lastEnv? := some ctx.env
    let fnots := extractFileNotations tree
    fileNotations := fileNotations ++ fnots
    let eds ← extractTree tree
    for ed in eds do
      extractedWithErr := extractedWithErr.push (ed, hasErr)
  if let some env := lastEnv? then
    for (dn, _) in env.constants.map₂.toList do
      if let some hit := detectInstanceNotation? env dn then
        if !fileNotations.any (fun (t, e) => t == hit.1 && e.symbol == hit.2.symbol) then
          fileNotations := fileNotations.push hit
  let mut decls : Array InteractiveDecl := #[]
  let mut lines : Array LineTranslation := #[]
  for (ed, hasErr) in extractedWithErr do
    let extras := fileNotations.filterMap fun (target, entry) =>
      if target == ed.declName || ed.declName.toString.endsWith s!".{target}" || target.toString.endsWith s!".{ed.declName}" then
        some entry
      else none
    let (d, l, _) ← informalizeDecl ed (hasErrors := hasErr) (extraNotations := extras)
    decls := decls.push d
    lines := lines ++ l
  let allNotations := match lastEnv? with
    | some env => collectAllNotations env (fileNotations.map (·.2))
    | none => builtinLogicNotations
  return {
    schemaVersion := 2
    declarations := (decls.toList.mergeSort (·.span.startLine ≤ ·.span.startLine)).toArray
    semanticTokens := tokens
    lines := (lines.toList.mergeSort (·.line ≤ ·.line)).toArray
    notations := allNotations
    mathSpans := mathSpans
  }

def inspectTrees (trees : Array InfoTree) : IO DocumentInspection :=
  inspectTreesWithStatus (trees.map (·, false))

@[server_rpc_method]
def inspect (_ : InspectParams) : RequestM (RequestTask DocumentInspection) := do
  let doc ← RequestM.readDoc
  RequestM.mapTaskCostly doc.cmdSnaps.waitAll fun (snaps, _) =>
    inspectTreesWithStatus (snaps.toArray.map fun s => (s.infoTree, s.msgLog.hasErrors))

/-! ## On-Demand Proof Context (`Distill.goalAt`) -/

structure GoalAtParams where
  line : Nat
  character : Nat
  deriving FromJson, ToJson, Repr

structure GoalAtResult where
  found : Bool
  line : Nat
  character : Nat
  tactic? : Option String := none
  goalsBefore : Array GoalContext := #[]
  goalsAfter : Array GoalContext := #[]
  deriving Inhabited, Repr, FromJson, ToJson

def goalAtTrees (trees : Array InfoTree) (line character : Nat) : IO GoalAtResult := do
  let targetPos : Position := { line := line + 1, column := character }
  let mut exactMatches : Array (Nat × ContextInfo × TacticInfo) := #[]
  let mut lineMatches : Array (Nat × ContextInfo × TacticInfo) := #[]
  for tree in trees do
    let some rootCtx := commandContext? tree | continue
    let fm := rootCtx.fileMap
    let nodes := tree.collectNodesBottomUp fun ci info _ acc =>
      match info with
      | .ofTacticInfo ti =>
        if isContainerTacticKind ti.stx.getKind then acc
        else match ti.stx.getPos? (canonicalOnly := true), ti.stx.getTailPos? (canonicalOnly := true) with
        | some s, some e =>
          let sp := fm.toPosition s
          let ep := fm.toPosition e
          let spanLen := e.byteIdx - s.byteIdx
          if (sp.line < targetPos.line || (sp.line == targetPos.line && sp.column ≤ targetPos.column)) &&
             (targetPos.line < ep.line || (targetPos.line == ep.line && targetPos.column ≤ ep.column + 1)) then
            (true, spanLen, ci, ti) :: acc
          else if sp.line == targetPos.line then
            (false, spanLen, ci, ti) :: acc
          else acc
        | _, _ => acc
      | _ => acc
    for (isExact, spanLen, ci, ti) in nodes do
      if isExact then exactMatches := exactMatches.push (spanLen, ci, ti)
      else lineMatches := lineMatches.push (spanLen, ci, ti)
  let candidates := if !exactMatches.isEmpty then exactMatches else lineMatches
  let sorted := (candidates.toList.mergeSort (·.1 ≤ ·.1)).toArray
  let some (_, ci, ti) := sorted[0]? | return { found := false, line, character }
  let goalsBefore ← (ti.goalsBefore.toArray.filterMapM (renderGoalContext ci ti.mctxBefore ·))
  let goalsAfter ← (ti.goalsAfter.toArray.filterMapM (renderGoalContext ci ti.mctxAfter ·))
  let raw := syntaxSourceString ti.stx
  let firstLine := (raw.splitOn "\n").headD raw
  return { found := true, line, character, tactic? := some firstLine, goalsBefore, goalsAfter }

@[server_rpc_method]
def goalAt (params : GoalAtParams) : RequestM (RequestTask GoalAtResult) := do
  let doc ← RequestM.readDoc
  RequestM.mapTaskCostly doc.cmdSnaps.waitAll fun (snaps, _) =>
    goalAtTrees (snaps.toArray.map (·.infoTree)) params.line params.character

/-! ## On-Demand Atom Hover Resolution (`Distill.resolveAtom`) -/

structure ResolveAtomParams where
  kind : AtomKind
  leanName : String
  title : String
  deriving FromJson, ToJson, Repr

def resolveAtomInTrees (trees : Array InfoTree) (params : ResolveAtomParams) : IO AtomInfo := do
  let some ctx := trees.reverse.findSome? commandContext? |
    return { kind := params.kind, title := params.title, leanName? := some params.leanName }
  try
    ctx.runMetaM {} (constHoverInfo params.kind params.title params.leanName.toName)
  catch _ =>
    return { kind := params.kind, title := params.title, leanName? := some params.leanName }

@[server_rpc_method]
def resolveAtom (params : ResolveAtomParams) : RequestM (RequestTask AtomInfo) := do
  let doc ← RequestM.readDoc
  RequestM.mapTaskCostly doc.cmdSnaps.waitAll fun (snaps, _) =>
    resolveAtomInTrees (snaps.toArray.map (·.infoTree)) params

/-! ## On-Demand Step Expansion (`Distill.expandStep`) -/

structure ExpandStepParams where
  decl : String
  stepId : String
  deriving FromJson, ToJson, Repr

private partial def findStepById (steps : Array InteractiveStep) (stepId : String) :
    Option InteractiveStep := Id.run do
  for s in steps do
    if s.id == stepId then return some s
    if let some hit := findStepById s.children stepId then return some hit
  return none

private partial def findExtractedStepById (declName : String) (steps : Array ExtractedStep)
    (targetId : String) (pathPrefix : List Nat := []) : Option ExtractedStep := Id.run do
  for s in steps do
    let path := pathPrefix ++ [s.idx]
    let sid := makeDocumentId declName path
    if sid == targetId then return some s
    if let some hit := findExtractedStepById declName s.children targetId path then
      return some hit
  return none

def expandStepInTrees (trees : Array InfoTree) (params : ExpandStepParams) :
    IO (Array InteractiveStep) := do
  let insp ← inspectTrees trees
  for d in insp.declarations do
    if d.declName == params.decl then
      if let some step := findStepById d.steps params.stepId then
        if !step.children.isEmpty then
          return step.children
  -- Otherwise look up recorded `ImplicitDetail` automation leaves for this step
  for tree in trees do
    let decls ← extractTree tree
    for decl in decls do
      if toString decl.declName == params.decl then
        if let some ex := findExtractedStepById (toString decl.declName) decl.steps params.stepId then
          if !ex.implicitDetails.isEmpty then
            return renderImplicitDetails params.stepId ex.span ex.implicitDetails
  return #[]

@[server_rpc_method]
def expandStep (params : ExpandStepParams) : RequestM (RequestTask (Array InteractiveStep)) := do
  let doc ← RequestM.readDoc
  RequestM.mapTaskCostly doc.cmdSnaps.waitAll fun (snaps, _) =>
    expandStepInTrees (snaps.toArray.map (·.infoTree)) params

/-! ## Bidirectional Per-Step Conversion (`Distill.convertStep`) -/

structure ConvertStepParams where
  decl : String
  stepId : String
  /-- `"english"` or `"lean"` -/
  targetMode : String
  deriving FromJson, ToJson, Repr

structure ConvertStepResult where
  ok : Bool
  span? : Option RpcSpan := none
  replacement? : Option String := none
  reason? : Option String := none
  deriving Inhabited, Repr, FromJson, ToJson

def convertStepInTrees (trees : Array InfoTree) (params : ConvertStepParams) :
    IO ConvertStepResult := do
  let insp ← inspectTrees trees
  for d in insp.declarations do
    if d.declName == params.decl then
      if let some step := findStepById d.steps params.stepId then
        let span? := step.leanSpans[0]?
        let replacement? :=
          if params.targetMode == "english" then step.englishSource?
          else if params.targetMode == "lean" then step.leanSource?
          else none
        match span?, replacement? with
        | some sp, some rep =>
          return { ok := true, span? := some sp, replacement? := some rep }
        | _, _ =>
          return { ok := false, reason? := some s!"No {params.targetMode} translation available for step {params.stepId}" }
  return { ok := false, reason? := some s!"Step {params.stepId} not found in {params.decl}" }

@[server_rpc_method]
def convertStep (params : ConvertStepParams) : RequestM (RequestTask ConvertStepResult) := do
  let doc ← RequestM.readDoc
  RequestM.mapTaskCostly doc.cmdSnaps.waitAll fun (snaps, _) =>
    convertStepInTrees (snaps.toArray.map (·.infoTree)) params

end Distill
