import Distill.Informalizer.Pipeline
import Distill.Informalizer.Invariants
import Distill.Informalizer.Document
import Distill.Bidirectional.Invariants
import Lean.Server.Rpc.RequestHandling

/-!
# The structured, versioned RPC interface for Distill

This module exposes both the legacy line-oriented `Distill.translate` method (preserved for
compatibility) and the structured, versioned document interface (schema v1) that powers
interactivity and establishes the foundation for bidirectional Distill:

* `Distill.inspect`: returns `DocumentInspection` (`schemaVersion := 1`) with persistent
  declaration/step IDs, hierarchical proof steps, many-to-many source spans, IR-originating
  semantic atoms, `VerificationSummary`, InfoTree-derived `semanticTokens`, and compatibility
  `lines`.
* `Distill.goalAt`: on-demand proof context inspection at a 0-based `{ line, character }`
  position, returning before/after goals in both Lean and English across nested proof blocks
  and multiple goals.
* `Distill.resolveAtom`: on-demand hover metadata resolution (English definition/theorem
  statement, Lean type signature, defining module, source line, docstring) from Lean's
  `Environment` and registered translators.
* `Distill.expandStep`: on-demand rendering of a step's `expansion?` detail block by persistent
  step ID.
-/

open Lean Server Elab Meta

namespace Distill

open Distill.Informalizer Distill.Informalizer.IR

/-! ## Legacy line-oriented interface (compatibility) -/

structure LineTranslation where
  /-- zero-based line in the document -/
  line : Nat
  /-- As JSON, a list of rich text nodes (`text`, `math`, `code`, or `atom`). -/
  english : Text
  deriving FromJson, ToJson, Repr, BEq

structure TranslateParams where
  deriving FromJson, ToJson

/-- The English of one proof, line by line. `env` is the environment after its declaration. -/
def lineTranslations (env : Environment) (p : Informalized) : Array LineTranslation := Id.run do
  let mut out := #[]
  let nameLine? := (declRangeExt.find? (asyncMode := .local) env p.ir.decl).map
    (·.selectionRange.pos.line)
  if let some statement := p.english.statement? then
    -- The line of the declaration's name, or of the proof if it has none (`example`).
    if let some line := nameLine? <|> nodeLine? p.ir 0 then
      out := out.push { line := line - 1, english := statement }
  -- A step that no tactic stands for (the conclusion of a split, what is left to prove) is shown
  -- with the step before it, or else where the proof starts.
  let mut last? := (nodeLine? p.ir 0 <|> nameLine?).map (· - 1)
  for s in p.english.steps do
    let line? := (stepLine? p.ir s).map (· - 1) <|> last?
    if let some line := line? then
      out := out.push { line, english := s.text }
      last? := some line
  return out

/-- The English of the proofs in the InfoTree of one elaborated command. -/
def translateTree (tree : InfoTree) : IO (Array LineTranslation) := do
  let some ctx := commandContext? tree | return #[]
  return (← informalizeTree tree).flatMap (lineTranslations ctx.env)

/-- The English of the proofs in a document, given the InfoTrees of its commands, by line. -/
def translateTrees (trees : Array InfoTree) : IO (Array LineTranslation) := do
  let lines ← trees.flatMapM translateTree
  -- Stable, so a line's statement stays before its steps.
  return (lines.toList.mergeSort (·.line ≤ ·.line)).toArray

/-- Legacy RPC method preserved for compatibility. -/
@[server_rpc_method]
def translate (_ : TranslateParams) : RequestM (RequestTask (Array LineTranslation)) := do
  let doc ← RequestM.readDoc
  RequestM.mapTaskCostly doc.cmdSnaps.waitAll fun (snaps, _) =>
    translateTrees (snaps.toArray.map (·.infoTree))

/-! ## Structured, versioned document interface (schema v1) -/

/-- A single InfoTree-derived semantic syntax highlight token (0-based line and character). -/
structure SemanticToken where
  line : Nat
  startChar : Nat
  length : Nat
  /-- `"theorem" | "definition" | "type" | "tactic" | "variable" | "hypothesis" | "constructor" | "sorry"` -/
  tokenType : String
  leanName? : Option String := none
  deriving Inhabited, Repr, BEq, FromJson, ToJson

/-- One declaration in the structured document inspection payload. -/
structure InteractiveDecl where
  /-- Structural document path ID (`decl:<name>`). -/
  id : String
  declName : String
  role : String
  span : RpcSpan
  statement? : Option Text := none
  verification : VerificationSummary
  steps : Array InteractiveStep
  deriving Inhabited, Repr, FromJson, ToJson

/-- Top-level structured document payload returned by `Distill.inspect`. -/
structure DocumentInspection where
  schemaVersion : Nat := 1
  declarations : Array InteractiveDecl
  semanticTokens : Array SemanticToken
  lines : Array LineTranslation
  deriving Inhabited, Repr, FromJson, ToJson

structure InspectParams where
  deriving FromJson, ToJson

/-- Checks whether a declaration's `ProofIR` or `PresentedDecl` contains `sorry` or open goals.
Uses the formally verified `Distill.Informalizer.blockHasGapsAndSorry` from `Invariants.lean`. -/
private def proofGapsAndSorry (ir : ProofIR) (d : PresentedDecl) : Bool × Bool :=
  let (bGap, bSorry) := Distill.Informalizer.blockHasGapsAndSorry d.proof
  let irHasSorry := ir.goals.toList.any fun (_, gi) =>
    match gi.assignment? with
    | some a => a.proof.hasSorry
    | none => false
  let irHasOpen := ir.goals.toList.any fun (_, gi) => gi.assignment?.isNone
  (bGap || irHasOpen, bSorry || irHasSorry)

/-- Computes the 0-based `RpcSpan` of a declaration from `declRangeExt` or its `ProofIR` nodes. -/
private def declSpan (env : Environment) (ir : ProofIR) : RpcSpan :=
  match declRangeExt.find? (asyncMode := .local) env ir.decl with
  | some r =>
    { startLine := r.range.pos.line - 1
      startChar := r.range.pos.column
      endLine := r.range.endPos.line - 1
      endChar := r.range.endPos.column }
  | none =>
    let spans := nodeRpcSpans ir (ir.nodes.map (·.id))
    match spans[0]? with
    | some first =>
      let last := spans.back?.getD first
      { startLine := first.startLine
        startChar := first.startChar
        endLine := last.endLine
        endChar := last.endChar }
    | none => { startLine := 0, startChar := 0, endLine := 0, endChar := 0 }

/-- Builds a `VerificationSummary` using the formally verified `VerificationSummary.fromCheck`. -/
private def buildVerificationSummary (p : Informalized) : VerificationSummary :=
  let (hasGaps, hasSorry) := proofGapsAndSorry p.ir p.presented
  let skipped := p.skipped.map (fun s => toString s.pass)
  match p.verification? with
  | some v =>
    let stmtOk := match v.statement with | .failed _ => false | _ => true
    let proofOk := match v.proof with | .failed _ => false | _ => true
    VerificationSummary.fromCheck stmtOk proofOk hasSorry hasGaps skipped
  | none =>
    VerificationSummary.fromCheck false false hasSorry hasGaps skipped

/-- Classifies a Lean constant for InfoTree-driven semantic syntax highlighting. -/
private def classifyConst (env : Environment) (decl : Name) : String :=
  if decl == ``sorryAx then "sorry"
  else match env.find? decl with
  | some (.thmInfo _) => "theorem"
  | some (.ctorInfo _) => "constructor"
  | some (.inductInfo _) => "type"
  | some (.defnInfo info) =>
    if info.type.isSort then "type" else "definition"
  | some (.axiomInfo info) =>
    if info.type.isProp then "theorem" else "definition"
  | _ => "definition"

/-- Extracts InfoTree-derived semantic tokens (0-based line, startChar, length) for one command. -/
def extractSemanticTokens (tree : InfoTree) : IO (Array SemanticToken) := do
  let some ctx := commandContext? tree | return #[]
  let fileMap := ctx.fileMap
  let env := ctx.env
  let mut tokens : Array SemanticToken := #[]
  let mut seen : Std.HashSet (Nat × Nat × Nat) := {}
  let addTok (pos endPos : String.Pos.Raw) (tokType : String) (leanName? : Option String)
      (tokens : Array SemanticToken) (seen : Std.HashSet (Nat × Nat × Nat)) :
      Array SemanticToken × Std.HashSet (Nat × Nat × Nat) :=
    let start := fileMap.toPosition pos
    let stop := fileMap.toPosition endPos
    if start.line != stop.line || stop.column ≤ start.column then
      (tokens, seen)
    else
      let line := start.line - 1
      let col := start.column
      let len := stop.column - start.column
      let key := (line, col, len)
      if seen.contains key then (tokens, seen)
      else (tokens.push { line, startChar := col, length := len, tokenType := tokType, leanName? },
            seen.insert key)
  let infos := tree.deepestNodes fun _ info _ =>
    match info with
    | .ofTermInfo ti =>
      if ti.stx.isIdent then some (Sum.inl ti) else none
    | .ofTacticInfo ti =>
      if ti.stx.getPos? (canonicalOnly := true) |>.isSome then some (Sum.inr ti) else none
    | _ => none
  for item in infos do
    match item with
    | .inl ti =>
      if let (some pos, some endPos) :=
          (ti.stx.getPos? (canonicalOnly := true), ti.stx.getTailPos? (canonicalOnly := true)) then
        let e := ti.expr.consumeMData
        match e with
        | .const c _ =>
          let (t', s') := addTok pos endPos (classifyConst env c) (some (toString c)) tokens seen
          tokens := t'; seen := s'
        | .fvar fv =>
          let isPropVar ← match ti.lctx.find? fv with
            | some ldecl =>
              try ctx.runMetaM ti.lctx (Meta.isProp ldecl.type)
              catch _ => pure false
            | none => pure false
          let tokType := if isPropVar then "hypothesis" else "variable"
          let name? := (ti.lctx.find? fv).map (fun d => toString d.userName.eraseMacroScopes)
          let (t', s') := addTok pos endPos tokType name? tokens seen
          tokens := t'; seen := s'
        | _ => pure ()
    | .inr ti =>
      -- Highlight the tactic head token if it is a single-line identifier or keyword atom
      if let some head := ti.stx.getHead? then
        if let (some pos, some endPos) :=
            (head.getPos? (canonicalOnly := true), head.getTailPos? (canonicalOnly := true)) then
          let raw := (head.reprint.getD "").trimAscii.toString
          if raw == "sorry" || raw == "admit" then
            let (t', s') := addTok pos endPos "sorry" (some raw) tokens seen
            tokens := t'; seen := s'
  return tokens

/-- Inspects a single command's `InfoTree`, returning its interactive declarations, semantic
tokens, and compatibility line translations. -/
def inspectTree (tree : InfoTree) :
    IO (Array InteractiveDecl × Array SemanticToken × Array LineTranslation) := do
  let some ctx := commandContext? tree | return (#[], #[], #[])
  let tokens ← try extractSemanticTokens tree catch _ => pure #[]
  let proofs ← informalizeTree tree (config := { verify := true, interactive := true })
  let mut decls : Array InteractiveDecl := #[]
  let mut lines : Array LineTranslation := #[]
  for p in proofs do
    lines := lines ++ lineTranslations ctx.env p
    let summary := buildVerificationSummary p
    let steps ←
      if summary.proofVerified then
        try
          ctx.runMetaM {} (p.ir.withContext (renderInteractiveTree p.ir p.presented))
        catch _ =>
          pure (renderQuotedInteractiveTree p.ir p.presented)
      else
        pure (renderQuotedInteractiveTree p.ir p.presented)
    let declName := toString p.ir.decl
    decls := decls.push {
      id := makeDocumentId declName []
      declName
      role := roleLabel p.presented.role
      span := declSpan ctx.env p.ir
      statement? := p.english.statement?
      verification := summary
      steps
    }
  return (decls, tokens, lines)

/-- Converts a `DocDeclItem` into an `InteractiveDecl` for unified document inspection. -/
private def docDeclItemToInteractive (item : DocDeclItem) : InteractiveDecl :=
  {
    id := item.id
    declName := item.declName
    role := item.role
    span := item.span
    statement? := item.statement?
    verification := item.verification
    steps := item.steps
  }

/-- Inspects all commands in a document, optionally interleaving top-level comments from `source?`. -/
def inspectTreesWithSource (trees : Array InfoTree) (source? : Option String := none) :
    IO DocumentInspection := do
  let mut decls : Array InteractiveDecl := #[]
  let mut docItemsAll : Array DocDeclItem := #[]
  let mut notationsAll : Array NotationInstanceInfo := #[]
  let mut conceptsAll : Array ExtractedConceptCmd := #[]
  let mut tokens : Array SemanticToken := #[]
  let mut lines : Array LineTranslation := #[]
  let mut seenDecls : Std.HashSet Name := {}
  let finalEnv? : Option Environment :=
    trees.reverse.findSome? fun t =>
      match t with
      | .context (.commandCtx ci) _ => some (ci.cmdEnv?.getD ci.env)
      | _ => none
  let lastCtx? : Option ContextInfo :=
    trees.reverse.findSome? fun t =>
      match t with
      | .context (.commandCtx ci) _ =>
        some { ci with env := finalEnv?.getD (ci.cmdEnv?.getD ci.env), mctx := {} }
      | _ => none
  for tree in trees do
    let (d, t, l) ← inspectTree tree
    for item in d do
      seenDecls := seenDecls.insert item.declName.toName
    decls := decls ++ d
    tokens := tokens ++ t
    lines := lines ++ l
    let (docItems, notations, concepts, seen') ← extractDocDeclItems tree seenDecls finalEnv?
    seenDecls := seen'
    docItemsAll := docItemsAll ++ docItems
    notationsAll := notationsAll ++ notations
    conceptsAll := conceptsAll ++ concepts
  -- Fold notation instances into their target definitions when defined in the same file;
  -- emit standalone Notation blocks only when the target is imported.
  for n in notationsAll do
    let foldedIdx? :=
      match n.targetDecl? with
      | some target => docItemsAll.findIdx? (fun (di : DocDeclItem) => di.fullName? == some target)
      | none => none
    match foldedIdx? with
    | some idx =>
      let cur := docItemsAll[idx]!
      let noteStep : InteractiveStep := {
        id := s!"{cur.id}/notation:{n.span.startLine}"
        kind := "notation"
        text := renderNotationFoldText n
        leanSpans := #[n.span]
        originRelation := "direct"
        nodeIds := #[]
      }
      docItemsAll := docItemsAll.set! idx { cur with steps := cur.steps.push noteStep }
    | none =>
      docItemsAll := docItemsAll.push (renderStandaloneNotationItem n)
  -- Emit standalone Concept cards ONLY when the target declaration is NOT defined in this file;
  -- otherwise `distill_concept` is already merged into that definition as ONE English object.
  for c in conceptsAll do
    let targetDefinedLocally :=
      docItemsAll.any (fun (di : DocDeclItem) => di.fullName? == some c.spec.decl) ||
      decls.any (fun (d : InteractiveDecl) => d.declName.toName == c.spec.decl)
    if !targetDefinedLocally then
      if let some ctx := lastCtx? then
        try
          let item ← ctx.runMetaM {} (renderStandaloneConceptItem c)
          docItemsAll := docItemsAll.push item
        catch _ => pure ()
  for di in docItemsAll do
    decls := decls.push (docDeclItemToInteractive di)
  if let some src := source? then
    let occupied := (decls.map (·.span)) ++ (notationsAll.map (·.span)) ++ (conceptsAll.map (·.span))
    let comments := extractCommentItems src occupied
    for c in comments do
      decls := decls.push (docDeclItemToInteractive c)
  let sortedLines := (lines.toList.mergeSort (·.line ≤ ·.line)).toArray
  let sortedDecls := (decls.toList.mergeSort (·.span.startLine ≤ ·.span.startLine)).toArray
  return {
    schemaVersion := 1
    declarations := sortedDecls
    semanticTokens := tokens
    lines := sortedLines
  }

/-- Inspects all commands in a document (compatibility entry point without source comments). -/
def inspectTrees (trees : Array InfoTree) : IO DocumentInspection :=
  inspectTreesWithSource trees none

/-- Structured, versioned document inspection RPC method (`schemaVersion := 1`). -/
@[server_rpc_method]
def inspect (_ : InspectParams) : RequestM (RequestTask DocumentInspection) := do
  let doc ← RequestM.readDoc
  let source := doc.meta.text.source
  RequestM.mapTaskCostly doc.cmdSnaps.waitAll fun (snaps, _) =>
    inspectTreesWithSource (snaps.toArray.map (·.infoTree)) (some source)

/-! ## On-demand Proof Context Inspection (`Distill.goalAt`) -/

structure GoalAtParams where
  /-- 0-based line number. -/
  line : Nat
  /-- 0-based character column. -/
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

/-- Renders an array of `MVarId`s in a given `ContextInfo` + `MetavarContext` into structured
Lean + English `GoalContext`s. -/
private def renderGoalsAt (ci : ContextInfo) (mctx : MetavarContext) (goals : List MVarId) :
    IO (Array GoalContext) := do
  let ci := { ci with mctx }
  let mut out : Array GoalContext := #[]
  for g in goals do
    if let some mdecl := mctx.findDecl? g then
      try
        let gc ← ci.runMetaM mdecl.lctx do
          let decls := mdecl.lctx.decls.toList.filterMap id |>.toArray
          renderGoalContextInLCtx decls mdecl.type mdecl.userName
        out := out.push gc
      catch _ => pure ()
  return out

/-- Finds the innermost tactic goal state at 0-based `(line, character)` across `trees` (handling
nested proof blocks, multiple goals, and before/after contexts). -/
def goalAtTrees (trees : Array InfoTree) (line character : Nat) : IO GoalAtResult := do
  let targetPos : Position := { line := line + 1, column := character }
  -- Collect all tactic info nodes whose span covers `(line, character)`, or on the same line.
  let mut exactMatches : Array (Nat × ContextInfo × TacticInfo) := #[]
  let mut lineMatches : Array (Nat × ContextInfo × TacticInfo) := #[]
  for tree in trees do
    let some rootCtx := commandContext? tree | continue
    let fm := rootCtx.fileMap
    let nodes := tree.collectNodesBottomUp fun ci info _ acc =>
      match info with
      | .ofTacticInfo ti =>
        match ti.stx.getPos? (canonicalOnly := true), ti.stx.getTailPos? (canonicalOnly := true) with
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
  -- Pick the innermost (smallest span) tactic node.
  let sorted := (candidates.toList.mergeSort (·.1 ≤ ·.1)).toArray
  let some (_, ci, ti) := sorted[0]? |
    return { found := false, line, character }
  let goalsBefore ← renderGoalsAt ci ti.mctxBefore ti.goalsBefore
  let goalsAfter ← renderGoalsAt ci ti.mctxAfter ti.goalsAfter
  let tactic? := some (syntaxFirstLine ti.stx)
  return { found := true, line, character, tactic?, goalsBefore, goalsAfter }

/-- On-demand RPC method for Lean + English InfoView context at the cursor or selected step. -/
@[server_rpc_method]
def goalAt (params : GoalAtParams) : RequestM (RequestTask GoalAtResult) := do
  let doc ← RequestM.readDoc
  RequestM.mapTaskCostly doc.cmdSnaps.waitAll fun (snaps, _) =>
    goalAtTrees (snaps.toArray.map (·.infoTree)) params.line params.character

/-! ## On-demand Atom Hover Resolution (`Distill.resolveAtom`) -/

structure ResolveAtomParams where
  kind : AtomKind
  leanName : String
  title : String
  deriving FromJson, ToJson, Repr

/-- Resolves full hover metadata (English definition/theorem statement, Lean type signature,
defining module, source line, docstring) for a Lean constant or atom on demand. -/
def resolveAtomInTrees (trees : Array InfoTree) (params : ResolveAtomParams) : IO AtomInfo := do
  -- Use the latest command's environment so user-defined declarations in the same file are visible.
  let ctx? := trees.reverse.findSome? (commandContext? ·)
  let some ctx := ctx? |
    return { kind := params.kind, title := params.title, leanName? := some params.leanName }
  let declName := params.leanName.toName
  try
    ctx.runMetaM {} do
      let base ← constAtomInfo params.kind params.title declName
      let summary? ← match params.kind with
        | .definition =>
          match findConceptSpec? (← getEnv) declName with
          | some spec =>
            if !spec.definition.isEmpty then pure (some spec.definition)
            else pure base.doc?
          | none =>
            match ← (Render.renderer.phrase? Concept (mkConst declName)).run {} |>.run' {} with
            | some c => pure (some c.definition.toMarkup)
            | none => pure base.doc?
        | .theorem =>
          match ← (renderTheoremStatement declName #[]).run { interactive := false } |>.run' {} with
          | some stmt => pure (some stmt.toMarkup)
          | none => pure base.doc?
        | _ => pure base.doc?
      return { base with summary? := summary? <|> base.summary? }
  catch _ =>
    return { kind := params.kind, title := params.title, leanName? := some params.leanName }

/-- On-demand RPC method for resolving full atom hover metadata (definitions, theorems, tactics). -/
@[server_rpc_method]
def resolveAtom (params : ResolveAtomParams) : RequestM (RequestTask AtomInfo) := do
  let doc ← RequestM.readDoc
  RequestM.mapTaskCostly doc.cmdSnaps.waitAll fun (snaps, _) =>
    resolveAtomInTrees (snaps.toArray.map (·.infoTree)) params

/-! ## On-demand Proof Step Expansion (`Distill.expandStep`) -/

structure ExpandStepParams where
  decl : String
  stepId : String
  deriving FromJson, ToJson, Repr

/-- Resolves a step's `expansion?` detail sub-steps on demand by declaration name and persistent
`stepId`. -/
def expandStepInTrees (trees : Array InfoTree) (params : ExpandStepParams) :
    IO (Array InteractiveStep) := do
  for tree in trees do
    let some ctx := commandContext? tree | continue
    let proofs ← informalizeTree tree (config := { verify := true, interactive := true })
    for p in proofs do
      if toString p.ir.decl == params.decl then
        try
          let expanded? ← ctx.runMetaM {} (p.ir.withContext (renderStepExpansion p.ir p.presented params.stepId))
          if let some steps := expanded? then
            return steps
        catch _ => pure ()
  return #[]

/-- On-demand RPC method for expanding hidden proof step details (`ProofStep.expansion?`). -/
@[server_rpc_method]
def expandStep (params : ExpandStepParams) : RequestM (RequestTask (Array InteractiveStep)) := do
  let doc ← RequestM.readDoc
  RequestM.mapTaskCostly doc.cmdSnaps.waitAll fun (snaps, _) =>
    expandStepInTrees (snaps.toArray.map (·.infoTree)) params


/-! ## Bidirectional English Authoring RPCs (`applyEnglishStep`, `suggestEnglishSteps`, `composeEnglishDecl`) -/

open Distill.Bidirectional

structure ApplyEnglishStepParams where
  english : String
  line : Nat
  endLine? : Option Nat := none
  character : Nat := 0
  /-- `"insert" | "replace" | "delete"` -/
  mode : String := "insert"
  selectedCandidateId? : Option String := none
  nodeId : Nat := 0
  /-- When `false` (default), Distill never silently inserts unrequested `sorry` holes;
  instead it returns `needsPermission := true` with candidate actions for the user to approve. -/
  allowHoles : Bool := false
  deriving FromJson, ToJson, Repr

structure ApplyEnglishStepResult where
  intent : MathIntent
  leanSnippet? : Option String := none
  updatedLean? : Option String := none
  conflicts : Array Conflict := #[]
  /-- Detailed formal steps explaining what Distill unfolded/derived (for `+ Details` expansion). -/
  detailSteps : Array String := #[]
  /-- True when Distill is asking permission to insert a proof hole (`sorry`) or a suggested phrasing. -/
  needsPermission : Bool := false
  permissionPrompt? : Option String := none
  deriving Inhabited, Repr, FromJson, ToJson

/-- Formalizes a single English proof step in the live goal context at `(line, character)` and
produces a localized, source-preserving Lean edit. -/
private def sourceLineIsSorry (source : String) (line : Nat) : Bool :=
  let lines := (source.splitOn "\n").toArray
  match lines[line]? with
  | some l => (detectSorryLine l).isSome
  | none => false

/-- If `character` falls in the leading whitespace of `line`, advance it to the first non-whitespace
column on that line so `goalAtTrees` resolves the innermost tactic on `line` rather than an
enclosing multi-line `·` bullet block. -/
private def effectiveLineColumn (source : String) (line character : Nat) : Nat :=
  let lines := (source.splitOn "\n").toArray
  match lines[line]? with
  | none => character
  | some l =>
    let indent := (l.toList.takeWhile (fun c => c == ' ' || c == '\t')).length
    -- Skip leading `· ` / `. ` bullets or `| pat => ` match-arm prefixes so we land on the tactic/sorry
    let trimmed := (l.drop indent).toString
    let prefixShift :=
      if trimmed.startsWith "· " then 2
      else if trimmed.startsWith "·" then 1
      else if trimmed.startsWith ". " then 2
      else if trimmed.startsWith "|" then
        match trimmed.splitOn "=>" with
        | lhs :: rhs :: _ =>
          let rhsLead := (rhs.toList.takeWhile (fun c => c == ' ' || c == '\t')).length
          lhs.length + 2 + rhsLead
        | _ => 0
      else 0
    let firstCodeCol := indent + prefixShift
    if character < firstCodeCol then firstCodeCol else character

private def keepOpenGoalIfNonClosing (code : String) : String :=
  let lines := (code.splitOn "\n").filter (fun l => !l.trimAscii.toString.isEmpty)
  let last := (lines.getLast?.getD "").trimAscii.toString
  let isGoalCloser (l : String) : Bool :=
    l == "sorry" || l.endsWith "sorry" ||
    l == "rfl" || l == "assumption" || l == "trivial" || l == "contradiction" ||
    l.startsWith "exact " || l.startsWith "apply " || l.startsWith "refine " ||
    l.startsWith "decide" || l.startsWith "omega" || l.startsWith "simp"
  if isGoalCloser last || (code.splitOn "· sorry").length > 1 || (code.splitOn "=> sorry").length > 1 then
    code
  else
    code ++ "\nsorry"

/-- Fast lightweight goal extraction for English→Lean formalization: only pretty-prints
Lean types (`leanType`, `targetLean`) for the single active goal without running the full
English renderer on every hypothesis and both before/after states. -/
private def renderActiveGoalLite (ci : ContextInfo) (mctx : MetavarContext) (goals : List MVarId) :
    IO (Option GoalContext) := do
  let some g := goals.head? | return none
  let some mdecl := mctx.findDecl? g | return none
  let ci := { ci with mctx }
  try
    let gc ← ci.runMetaM mdecl.lctx do
      let mut hyps : Array HypContext := #[]
      for ldecl? in mdecl.lctx.decls do
        if let some ldecl := ldecl? then
          if !ldecl.isImplementationDetail then
            let tyFmt ← Meta.ppExpr ldecl.type
            let isProp ← try Meta.isProp ldecl.type catch _ => pure false
            let nm := toString ldecl.userName.eraseMacroScopes
            let tyStr := tyFmt.pretty
            hyps := hyps.push { name := nm, leanType := tyStr, english := .plain tyStr, isProp }
      let tgtFmt ← Meta.ppExpr mdecl.type
      let tgtStr := tgtFmt.pretty
      return {
        tag := toString mdecl.userName.eraseMacroScopes
        hypotheses := hyps
        targetLean := tgtStr
        targetEnglish := .plain tgtStr
        englishSummary := .plain tgtStr
      }
    return some gc
  catch _ => return none

private def activeGoalAtTreesLite (trees : Array InfoTree) (line character : Nat)
    (preferBefore : Bool) : IO (Option GoalContext) := do
  let targetPos : Position := { line := line + 1, column := character }
  let mut bestExact? : Option (Nat × ContextInfo × TacticInfo) := none
  let mut bestLine? : Option (Nat × ContextInfo × TacticInfo) := none
  for tree in trees do
    let some rootCtx := commandContext? tree | continue
    let fm := rootCtx.fileMap
    let nodes := tree.collectNodesBottomUp fun ci info _ acc =>
      match info with
      | .ofTacticInfo ti =>
        match ti.stx.getPos? (canonicalOnly := true), ti.stx.getTailPos? (canonicalOnly := true) with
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
      if isExact then
        match bestExact? with
        | none => bestExact? := some (spanLen, ci, ti)
        | some (curLen, _, _) => if spanLen < curLen then bestExact? := some (spanLen, ci, ti)
      else
        match bestLine? with
        | none => bestLine? := some (spanLen, ci, ti)
        | some (curLen, _, _) => if spanLen < curLen then bestLine? := some (spanLen, ci, ti)
  let some (_, ci, ti) := bestExact? <|> bestLine? | return none
  if preferBefore then
    match ← renderActiveGoalLite ci ti.mctxBefore ti.goalsBefore with
    | some g => return some g
    | none => renderActiveGoalLite ci ti.mctxAfter ti.goalsAfter
  else
    match ← renderActiveGoalLite ci ti.mctxAfter ti.goalsAfter with
    | some g => return some g
    | none => renderActiveGoalLite ci ti.mctxBefore ti.goalsBefore

def applyEnglishStepInTrees (trees : Array InfoTree) (source : String)
    (params : ApplyEnglishStepParams) : IO ApplyEnglishStepResult := do
  let effCol := effectiveLineColumn source params.line params.character
  -- Prefer `goalsBefore` when replacing or targeting a `sorry` / `· sorry` line
  let preferBefore := params.mode == "replace" || sourceLineIsSorry source params.line
  let activeGoal? ← activeGoalAtTreesLite trees params.line effCol preferBefore
  let env? : Option Environment :=
    (trees.reverse.findSome? (commandContext? ·)).map (·.env)
  let concepts : Array ConceptSpec :=
    match env? with
    | some env => allConceptSpecs env
    | none => #[]
  if params.mode == "delete" then
    let updated := spliceLeanStep source params.line (params.endLine?.getD params.line) "" "delete"
    let intent : MathIntent := {
      nodeId := { id := params.nodeId }
      surface := params.english
      elaboration := .elaborated ""
      status := { origin := .userAuthored, interpretation := .confirmed, verification := .unverified, correspondence := .verified }
    }
    return { intent, leanSnippet? := some "", updatedLean? := some updated, conflicts := #[] }
  let outcome := formalizeEnglishStepFull params.english activeGoal? { id := params.nodeId }
    params.selectedCandidateId? concepts env? params.allowHoles
  let intent := outcome.intent
  match intent.elaboration with
  | .elaborated code =>
    let code' :=
      if params.mode == "insert" && sourceLineIsSorry source params.line then
        keepOpenGoalIfNonClosing code
      else code
    let updated := spliceLeanStep source params.line (params.endLine?.getD params.line) code' params.mode
    return {
      intent
      leanSnippet? := some code
      updatedLean? := some updated
      conflicts := #[]
      detailSteps := outcome.detailSteps
      needsPermission := false
    }
  | .ambiguous =>
    let conflict : Conflict := {
      kind := .interpretation
      nodeId? := some intent.nodeId
      message := outcome.permissionPrompt?.getD
        "This English step has multiple valid interpretations. Choose the one you meant."
      resolutions := intent.candidates.map (·.label)
    }
    return {
      intent
      conflicts := #[conflict]
      detailSteps := outcome.detailSteps
      needsPermission := outcome.needsPermission
      permissionPrompt? := outcome.permissionPrompt?
    }
  | .unresolved hint =>
    let conflict : Conflict := {
      kind := .interpretation
      nodeId? := some intent.nodeId
      message := outcome.permissionPrompt?.getD hint
      resolutions :=
        if intent.candidates.isEmpty then #["Insert as proof gap (sorry)"]
        else intent.candidates.map (·.label)
    }
    return {
      intent
      conflicts := #[conflict]
      detailSteps := outcome.detailSteps
      needsPermission := outcome.needsPermission
      permissionPrompt? := outcome.permissionPrompt? <|> some hint
    }
  | .rejected diags =>
    let conflict : Conflict := {
      kind := .verification
      nodeId? := some intent.nodeId
      message := "; ".intercalate diags.toList
      resolutions := #[]
    }
    return { intent, conflicts := #[conflict], detailSteps := outcome.detailSteps }

/-- RPC method for the NNG-inspired English typewriter: formalizes an English proof step in live
goal context and returns a localized source-preserving Lean patch. -/
@[server_rpc_method]
def applyEnglishStep (params : ApplyEnglishStepParams) :
    RequestM (RequestTask ApplyEnglishStepResult) := do
  let doc ← RequestM.readDoc
  let source := doc.meta.text.source
  RequestM.mapTaskCostly doc.cmdSnaps.waitAll fun (snaps, _) =>
    applyEnglishStepInTrees (snaps.toArray.map (·.infoTree)) source params

structure SuggestEnglishParams where
  line : Nat
  character : Nat := 0
  prefixFilter : String := ""
  deriving FromJson, ToJson, Repr

structure SuggestEnglishResult where
  goal? : Option GoalContext := none
  suggestions : Array EnglishSuggestion := #[]
  deriving Inhabited, Repr, FromJson, ToJson

/-- Computes context-aware English proof step suggestions for the live goal at `(line, character)`. -/
def suggestEnglishInTrees (trees : Array InfoTree) (source : String) (params : SuggestEnglishParams) :
    IO SuggestEnglishResult := do
  let effCol := effectiveLineColumn source params.line params.character
  let preferBefore := sourceLineIsSorry source params.line
  let activeGoal? ← activeGoalAtTreesLite trees params.line effCol preferBefore
  let env? : Option Environment :=
    (trees.reverse.findSome? (commandContext? ·)).map (·.env)
  let suggestions := suggestEnglishSteps activeGoal? params.prefixFilter env?
  return { goal? := activeGoal?, suggestions }

/-- RPC method powering context-aware autocomplete in the English proof typewriter. -/
@[server_rpc_method]
def suggestEnglishStepsRpc (params : SuggestEnglishParams) :
    RequestM (RequestTask SuggestEnglishResult) := do
  let doc ← RequestM.readDoc
  let source := doc.meta.text.source
  RequestM.mapTaskCostly doc.cmdSnaps.waitAll fun (snaps, _) =>
    suggestEnglishInTrees (snaps.toArray.map (·.infoTree)) source params

structure ComposeDeclParams where
  kind : ComposedDeclKind
  name : String
  statement : String
  extra : String := ""
  deriving FromJson, ToJson, Repr

structure ComposeDeclResult where
  leanCode : String
  deriving Inhabited, Repr, FromJson, ToJson

/-- RPC method generating idiomatic Lean 4 code for a top-level English theorem, lemma,
definition, distill concept, or textbook passage note. -/
@[server_rpc_method]
def composeEnglishDecl (params : ComposeDeclParams) :
    RequestM (RequestTask ComposeDeclResult) := do
  let doc ← RequestM.readDoc
  RequestM.mapTaskCostly doc.cmdSnaps.waitAll fun (snaps, _) => do
    let concepts : Array ConceptSpec :=
      match (snaps.toArray.map (·.infoTree)).reverse.findSome? (commandContext? ·) with
      | some ctx => allConceptSpecs ctx.env
      | none => #[]
    let leanCode := composeLeanDecl params.kind params.name params.statement params.extra concepts
    return { leanCode }

end Distill
