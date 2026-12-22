import Lean.Server.Rpc.RequestHandling
import Distill.Core.Document
import Distill.Core.Invariants
import Distill.Informalize
import Distill.Informalize.Symbols
import Distill.English

/-!
# Distill Structured Bidirectional RPC Interface

Exposes the Lean LSP RPC methods powering Distill's unified document editor:
- `Distill.translate`: legacy line-oriented compatibility endpoint
- `Distill.inspect`: structured `DocumentInspection` (`schemaVersion := 2`, backward-compatible
  with v1) with persistent declaration/step IDs, `anchorHash`, `sourceMode`,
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



/-! ## InfoTree Semantic Tokens -/

/-- Classify a global constant name into a frontend semantic-highlight token category. -/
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

/-- Extract deduplicated 0-based single-line semantic tokens from an `InfoTree` for variables,
hypotheses, definitions, theorems, constructors, types, and `sorry`/`admit`. -/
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
      else
        let tok : SemanticToken := {
          line := key.1
          startChar := key.2.1
          length := key.2.2
          tokenType := tokType
          leanName?
        }
        (tokens.push tok, seen.insert key)
  let infos := tree.deepestNodes fun _ info _ =>
    match info with
    | .ofTermInfo ti =>
      if ti.stx.isIdent then some (Sum.inl ti) else none
    | .ofTacticInfo ti =>
      if (ti.stx.getPos? (canonicalOnly := true)).isSome then some (Sum.inr ti) else none
    | _ => none
  for item in infos do
    match item with
    | .inl ti =>
      let pos? := ti.stx.getPos? (canonicalOnly := true)
      let endPos? := ti.stx.getTailPos? (canonicalOnly := true)
      if let (some pos, some endPos) := (pos?, endPos?) then
        match ti.expr.consumeMData with
        | .const c _ =>
          let tokType ←
            try ctx.runMetaM ti.lctx (classifyConstM c) catch _ => pure "definition"
          let (t', s') := addTok pos endPos tokType (some (toString c)) tokens seen
          tokens := t'
          seen := s'
        | .fvar fv =>
          let isPropVar ←
            match ti.lctx.find? fv with
            | some ldecl =>
              try ctx.runMetaM ti.lctx (Meta.isProp ldecl.type) catch _ => pure false
            | none => pure false
          let tokType := if isPropVar then "hypothesis" else "variable"
          let name? := (ti.lctx.find? fv).map (fun d => toString d.userName.eraseMacroScopes)
          let (t', s') := addTok pos endPos tokType name? tokens seen
          tokens := t'
          seen := s'
        | _ => pure ()
    | .inr ti =>
      if let some head := ti.stx.getHead? then
        let pos? := head.getPos? (canonicalOnly := true)
        let endPos? := head.getTailPos? (canonicalOnly := true)
        if let (some pos, some endPos) := (pos?, endPos?) then
          let raw := (head.reprint.getD "").trimAscii.toString
          if raw == "sorry" || raw == "admit" then
            let (t', s') := addTok pos endPos "sorry" (some raw) tokens seen
            tokens := t'
            seen := s'
  return tokens

/-- True when `raw` is a bare word, dotted Lean name, or hyphenated prose fragment with no math
operators, symbols, or application delimiters. -/
private def isPlainProseOrIdent (raw : String) : Bool :=
  let hasMathChar := raw.any fun c =>
    c == '=' || c == '≠' || c == '<' || c == '>' || c == '≤' || c == '≥' ||
    c == '∈' || c == '∉' || c == '⊆' || c == '⊂' || c == '⊇' || c == '∩' || c == '∪' ||
    c == '∅' || c == '→' || c == '↔' || c == '⇒' || c == '⇔' || c == '∀' || c == '∃' ||
    c == '∧' || c == '∨' || c == '¬' || c == '×' || c == '∘' || c == '⊞' ||
    c == '+' || c == '*' || c == '/' || c == '^' || c == '(' || c == ')' ||
    c == '{' || c == '}' || c == '[' || c == ']' || c == '\\' || c == '∖'
  !hasMathChar

/-- True when `raw` is a single-letter math variable optionally followed by subscript digits,
underscores, or primes (e.g. `x`, `x₁`, `x'`, `a_0`). -/
private def isShortMathVar (raw : String) : Bool :=
  if raw.contains '.' || raw.contains '-' then false
  else if raw.length == 1 then true
  else
    match raw.toList with
    | c :: r => c.isAlpha && r.all (fun ch => ch.isDigit || ch == '_' || ch == '\'')
    | [] => false

/-- Extract maximal non-overlapping elaborated term/prop math spans from an `InfoTree`, rendering
each expression to LaTeX directly from Lean's elaborated `Expr` and the active notation registry.
Line numbers in the returned `MathSpan`s are 0-based (matching LSP positions). -/
def extractMathSpans (tree : InfoTree) (symbolTable : SymbolTable := {}) :
    IO (Array MathSpan × SymbolTable) := do
  let some topCtx := commandContext? tree | return (#[], symbolTable)
  let mut table := { symbolTable with types := {} }
  -- Long proofs repeat the same formulas, and rendering one is the slow part.
  let mut rendered : Std.HashMap Expr (String × Array SymbolRef) := {}
  let fm := topCtx.fileMap
  let rawNodes := tree.collectNodesBottomUp fun ctx info _ acc =>
    match info with
    | .ofTermInfo ti =>
      let pos? := ti.stx.getPos? (canonicalOnly := true)
      let endPos? := ti.stx.getTailPos? (canonicalOnly := true)
      match pos?, endPos? with
      | some pos, some endPos =>
        let start := fm.toPosition pos
        let stop := fm.toPosition endPos
        let rawSrc := (String.Pos.Raw.extract fm.source pos endPos).trimAscii.toString
        let entry := (ctx, ti, start.line - 1, start.column, stop.line - 1, stop.column, rawSrc)
        if ti.isBinder then
          let okVar :=
            ti.stx.isIdent && start.line == stop.line && stop.column > start.column &&
            !rawSrc.isEmpty && isShortMathVar rawSrc
          if okVar then entry :: acc else acc
        else if start.line == stop.line && stop.column > start.column && !rawSrc.isEmpty then
          let stxKind := ti.stx.getKind.toString
          if stxKind == "Lean.Parser.Command.declId" || stxKind.startsWith "Distill." then
            acc
          else if ti.stx.isIdent then
            match ti.expr.consumeMData with
            | .const c _ =>
              if c == ``EmptyCollection.emptyCollection then entry :: acc else acc
            | .fvar _ =>
              if isShortMathVar rawSrc then entry :: acc else acc
            | _ => acc
          else if !isPlainProseOrIdent rawSrc then
            entry :: acc
          else acc
        else acc
      | _, _ => acc
    | _ => acc
  -- Sort by (startLine asc, startCol asc, spanLen desc) and keep maximal non-overlapping spans
  -- per line so sub-expressions are absorbed by their enclosing formula.
  let sorted := rawNodes.mergeSort fun a b =>
    let (_, _, al, ac, _, ae, _) := a
    let (_, _, bl, bc, _, be, _) := b
    if al != bl then al < bl
    else if ac != bc then ac < bc
    else (ae - ac) > (be - bc)
  let mut kept : Array (ContextInfo × TermInfo × Nat × Nat × Nat × Nat × String) := #[]
  for item in sorted do
    let (_, _, ln, sc, _, ec, _) := item
    -- Kept spans on a line end further and further right, so only the last one can cover this.
    let covered := kept.back?.any fun (_, _, kln, ksc, _, kec, _) =>
      kln == ln && ksc <= sc && ec <= kec
    if !covered then
      kept := kept.push item
  let mut spans : Array MathSpan := #[]
  for (ctx, ti, sl, sc, el, ec, raw) in kept do
    let e := ti.expr.consumeMData
    if !e.hasSorry && !e.getUsedConstants.contains ``sorryAx then
      let (latex, symbols) ← match rendered[e]? with
        | some r => pure r
        | none => do
          let latex ← try ctx.runMetaM ti.lctx (exprToLatex e) catch _ => pure raw
          let (symbols, table') ←
            try ctx.runMetaM ti.lctx (collectSymbols e table) catch _ => pure (#[], table)
          table := table'
          rendered := rendered.insert e (latex, symbols)
          pure (latex, symbols)
      if (latex.splitOn "sorry").length <= 1 then
        spans := spans.push {
          startLine := sl
          startCol := sc
          endLine := el
          endCol := ec
          raw
          latex
          symbols
        }
  return (spans, table)

/-! ## Structured Document Inspection (`Distill.inspect`) -/

/-- Empty parameter payload for `Distill.inspect`. -/
structure InspectParams where
  deriving FromJson, ToJson

/-- Inspect an array of `(InfoTree, hasErrors)` command snapshots into a complete
`DocumentInspection` (declarations, semantic tokens, line translations, active notations, and
math spans). -/
def inspectTreesWithStatus (entries : Array (InfoTree × Bool)) : IO DocumentInspection := do
  let mut tokens : Array SemanticToken := #[]
  let mut mathSpans : Array MathSpan := #[]
  let mut symbolTable : SymbolTable := {}
  let mut extractedWithErr : Array (ExtractedDecl × Bool) := #[]
  let mut fileNotations : Array (Name × NotationEntry) := #[]
  let mut lastEnv? : Option Environment := none
  let cache ← RenderCache.new
  for (tree, hasErr) in entries do
    let tree ← cache.attach tree
    let t ← try extractSemanticTokens tree catch _ => pure #[]
    tokens := tokens ++ t
    let (ms, table) ← try extractMathSpans tree symbolTable catch _ => pure (#[], symbolTable)
    symbolTable := table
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
      let declStr := ed.declName.toString
      let tgtStr := target.toString
      if target == ed.declName || declStr.endsWith s!".{target}" ||
         tgtStr.endsWith s!".{ed.declName}" then
        some entry
      else none
    let (d, l) ← informalizeDecl ed (hasErrors := hasErr) (extraNotations := extras)
    decls := decls.push d
    lines := lines ++ l
  let allNotations :=
    match lastEnv? with
    | some env => collectAllNotations env (fileNotations.map (·.2))
    | none => builtinLogicNotations
  return {
    schemaVersion := 2
    declarations := (decls.toList.mergeSort (·.span.startLine ≤ ·.span.startLine)).toArray
    semanticTokens := tokens
    lines := (lines.toList.mergeSort (·.line ≤ ·.line)).toArray
    notations := allNotations
    mathSpans
    symbolAtoms := symbolTable.atoms
  }

/-- Compute the 0-based line range `[startLine, endLine]` covered by all canonical syntax nodes
(including enclosing command nodes, not just leaves) in a command `InfoTree`. -/
private def treeLineRange? (tree : InfoTree) : Option (Nat × Nat) :=
  match commandContext? tree with
  | none => none
  | some ctx =>
    let fm := ctx.fileMap
    tree.foldInfo (init := none) fun _ info acc =>
      match info.stx.getPos? (canonicalOnly := true),
            info.stx.getTailPos? (canonicalOnly := true) with
      | some p, some q =>
        let sp := fm.toPosition p
        let ep := fm.toPosition q
        let lo0 := if sp.line > 0 then sp.line - 1 else 0
        let hi0 := if ep.line > 0 then ep.line - 1 else lo0
        match acc with
        | none => some (lo0, hi0)
        | some (lo, hi) => some (min lo lo0, max hi hi0)
      | _, _ => acc

/-- Inspect command `InfoTree`s together with a `MessageLog`, matching each error message to the
command `InfoTree` whose span contains it (matching `Distill.inspect`'s per-snapshot error status).
Unlocated errors (`m.pos.line == 0`) conservatively mark all trees as errored. -/
def inspectTreesWithMessages (trees : Array InfoTree) (msgs : MessageLog) : IO DocumentInspection := do
  let hasUnlocatedErr := msgs.toArray.any fun m => m.severity == .error && m.pos.line == 0
  let errLines : Array Nat :=
    msgs.toArray.filterMap fun m =>
      if m.severity == .error && m.pos.line > 0 then some (m.pos.line - 1) else none
  let entries := trees.map fun t =>
    let hasErr :=
      if hasUnlocatedErr then true
      else if errLines.isEmpty then false
      else
        match treeLineRange? t with
        | some (lo, hi) => errLines.any fun ln => ln ≥ lo && ln ≤ hi
        | none => true
    (t, hasErr)
  inspectTreesWithStatus entries

/-- Inspect an array of error-free command `InfoTree`s into a `DocumentInspection`. -/
def inspectTrees (trees : Array InfoTree) : IO DocumentInspection :=
  inspectTreesWithStatus (trees.map (·, false))

/-- Primary RPC endpoint returning the full structured `DocumentInspection` for the current
document, propagating per-snapshot error flags into each declaration's `VerificationSummary`. -/
@[server_rpc_method]
def inspect (_ : InspectParams) : RequestM (RequestTask DocumentInspection) := do
  let doc ← RequestM.readDoc
  RequestM.mapTaskCostly doc.cmdSnaps.waitAll fun (snaps, _) =>
    inspectTreesWithStatus (snaps.toArray.map fun s => (s.infoTree, s.msgLog.hasErrors))

/-- Empty parameter payload for `Distill.translate`. -/
structure TranslateParams where
  deriving FromJson, ToJson

/-- Informalize command `InfoTree`s into legacy line-indexed translations via `inspectTrees`. -/
def translateTrees (trees : Array InfoTree) : IO (Array LineTranslation) := do
  return (← inspectTrees trees).lines

/-- Legacy RPC endpoint returning line-by-line English translations for the current document. -/
@[server_rpc_method]
def translate (_ : TranslateParams) : RequestM (RequestTask (Array LineTranslation)) := do
  let doc ← RequestM.readDoc
  RequestM.mapTaskCostly doc.cmdSnaps.waitAll fun (snaps, _) =>
    translateTrees (snaps.toArray.map (·.infoTree))

/-! ## On-Demand Proof Context (`Distill.goalAt`) -/

/-- Cursor position (0-based LSP line and UTF-16/UTF-8 character column) for `Distill.goalAt`. -/
structure GoalAtParams where
  line : Nat
  character : Nat
  deriving FromJson, ToJson, Repr

/-- Proof goals before and after the innermost tactic covering a cursor position. -/
structure GoalAtResult where
  found : Bool
  line : Nat
  character : Nat
  tactic? : Option String := none
  goalsBefore : Array GoalContext := #[]
  goalsAfter : Array GoalContext := #[]
  deriving Inhabited, Repr, FromJson, ToJson

/-- Find the innermost non-container tactic covering 0-based `(line, character)` across `trees`
and render its before/after goal contexts. Falls back to the narrowest tactic on the same line
when the cursor sits outside any exact tactic span. -/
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
        else
          let s? := ti.stx.getPos? (canonicalOnly := true)
          let e? := ti.stx.getTailPos? (canonicalOnly := true)
          match s?, e? with
          | some s, some e =>
            let sp := fm.toPosition s
            let ep := fm.toPosition e
            let spanLen := e.byteIdx - s.byteIdx
            let afterStart :=
              sp.line < targetPos.line ||
              (sp.line == targetPos.line && sp.column ≤ targetPos.column)
            let beforeEnd :=
              targetPos.line < ep.line ||
              (targetPos.line == ep.line && targetPos.column ≤ ep.column + 1)
            if afterStart && beforeEnd then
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
  let goalsBefore ← ti.goalsBefore.toArray.filterMapM (renderGoalContext ci ti.mctxBefore ·)
  let goalsAfter ← ti.goalsAfter.toArray.filterMapM (renderGoalContext ci ti.mctxAfter ·)
  let raw := syntaxSourceString ti.stx
  let firstLine := (raw.splitOn "\n").headD raw
  return { found := true, line, character, tactic? := some firstLine, goalsBefore, goalsAfter }

/-- RPC endpoint returning the rendered Lean + English proof context at the cursor position. -/
@[server_rpc_method]
def goalAt (params : GoalAtParams) : RequestM (RequestTask GoalAtResult) := do
  let doc ← RequestM.readDoc
  RequestM.mapTaskCostly doc.cmdSnaps.waitAll fun (snaps, _) =>
    goalAtTrees (snaps.toArray.map (·.infoTree)) params.line params.character

/-! ## On-Demand Atom Hover Resolution (`Distill.resolveAtom`) -/

/-- Parameters identifying a semantic atom to resolve in the document's final environment. -/
structure ResolveAtomParams where
  kind : AtomKind
  leanName : String
  title : String
  deriving FromJson, ToJson, Repr

/-- Resolve rich hover metadata (signature, body, and English explanation) for an atom in `trees`. -/
def resolveAtomInTrees (trees : Array InfoTree) (params : ResolveAtomParams) : IO AtomInfo := do
  let some ctx := trees.reverse.findSome? commandContext? |
    return { kind := params.kind, title := params.title, leanName? := some params.leanName }
  try
    ctx.runMetaM {} (constHoverInfo params.kind params.title params.leanName.toName)
  catch _ =>
    return { kind := params.kind, title := params.title, leanName? := some params.leanName }

/-- RPC endpoint resolving full hover metadata for a clicked or hovered semantic atom. -/
@[server_rpc_method]
def resolveAtom (params : ResolveAtomParams) : RequestM (RequestTask AtomInfo) := do
  let doc ← RequestM.readDoc
  RequestM.mapTaskCostly doc.cmdSnaps.waitAll fun (snaps, _) =>
    resolveAtomInTrees (snaps.toArray.map (·.infoTree)) params

/-! ## On-Demand Step Expansion (`Distill.expandStep`) -/

/-- Parameters identifying a step whose child derivation steps should be returned. -/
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

/-- Look up `params.stepId` inside `params.decl` and return its child `InteractiveStep`s. -/
def expandStepInTrees (trees : Array InfoTree) (params : ExpandStepParams) :
    IO (Array InteractiveStep) := do
  let insp ← inspectTrees trees
  for d in insp.declarations do
    if d.declName == params.decl then
      if let some step := findStepById d.steps params.stepId then
        return step.children
  return #[]

/-- RPC endpoint returning the child derivation steps of a foldable step. -/
@[server_rpc_method]
def expandStep (params : ExpandStepParams) : RequestM (RequestTask (Array InteractiveStep)) := do
  let doc ← RequestM.readDoc
  RequestM.mapTaskCostly doc.cmdSnaps.waitAll fun (snaps, _) =>
    expandStepInTrees (snaps.toArray.map (·.infoTree)) params

/-! ## Bidirectional Per-Step Conversion (`Distill.convertStep`) -/

/-- Parameters requesting conversion of one step to `"english"` or `"lean"`. -/
structure ConvertStepParams where
  decl : String
  stepId : String
  /-- `"english"` or `"lean"` -/
  targetMode : String
  deriving FromJson, ToJson, Repr

/-- Replacement span and target-language text produced by `Distill.convertStep`. -/
structure ConvertStepResult where
  ok : Bool
  span? : Option RpcSpan := none
  replacement? : Option String := none
  reason? : Option String := none
  deriving Inhabited, Repr, FromJson, ToJson

/-- Compute the replacement span and target-language source text for a single step in `trees`. -/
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
          let msg := s!"No {params.targetMode} translation available for step {params.stepId}"
          return { ok := false, reason? := some msg }
  return { ok := false, reason? := some s!"Step {params.stepId} not found in {params.decl}" }

/-- RPC endpoint returning the exact source edit to convert one step between English and Lean. -/
@[server_rpc_method]
def convertStep (params : ConvertStepParams) : RequestM (RequestTask ConvertStepResult) := do
  let doc ← RequestM.readDoc
  RequestM.mapTaskCostly doc.cmdSnaps.waitAll fun (snaps, _) =>
    convertStepInTrees (snaps.toArray.map (·.infoTree)) params

end Distill
