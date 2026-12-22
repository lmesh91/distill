import Lean.Server.Rpc.RequestHandling
import Distill.Core.Document
import Distill.Core.Invariants
import Distill.English
import Distill.Translation.Document

/-!
# Distill Structured Bidirectional RPC Interface

Exposes the Lean LSP RPC methods powering Distill's unified document editor:
- `Distill.translate`: legacy line-oriented compatibility endpoint
- `Distill.changes`: what changed in the document since the client last asked, command by command.
  This is what the editor uses
- `Distill.inspect`: the whole document at once, as a structured `DocumentInspection` (`schemaVersion := 2`, backward-compatible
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

/-! ## A whole document at once (`Distill.inspect`) -/

/-- Empty parameter payload for `Distill.inspect`. -/
structure InspectParams where
  deriving FromJson, ToJson

/-- Put the translations of a document's commands, in order, into one `DocumentInspection`. -/
def assembleInspection (commands : Array CommandTranslation) (notations : Array NotationEntry) :
    DocumentInspection := Id.run do
  let mut mathSpans := #[]
  let mut symbolAtoms := #[]
  for c in commands do
    let first := symbolAtoms.size
    mathSpans := mathSpans ++ c.mathSpans.map fun m =>
      { m with symbols := m.symbols.map fun s => { s with atom := first + s.atom } }
    symbolAtoms := symbolAtoms ++ c.symbolAtoms
  let declarations := commands.flatMap (·.declarations)
  return {
    declarations := (declarations.toList.mergeSort (·.span.startLine ≤ ·.span.startLine)).toArray
    semanticTokens := commands.flatMap (·.semanticTokens)
    lines := (declarations.flatMap (·.lines) |>.toList.mergeSort (·.line ≤ ·.line)).toArray
    notations, mathSpans, symbolAtoms }

/-- Inspect an array of `(InfoTree, hasErrors)` command snapshots into a complete
`DocumentInspection` (declarations, semantic tokens, line translations, active notations, and
math spans). -/
def inspectTreesWithStatus (entries : Array (InfoTree × Bool)) : IO DocumentInspection := do
  let cache ← RenderCache.new
  let fileNotations := entries.flatMap (extractFileNotations ·.1)
  let commands ← entries.mapM fun (tree, hasErrors) =>
    return (← translateCommand cache tree hasErrors (notationsFor fileNotations)).translation
  let notations := match entries.reverse.findSome? (commandContext? ·.1) with
    | some ctx => collectAllNotations ctx.env (fileNotations.map (·.2))
    | none => builtinLogicNotations
  return assembleInspection commands notations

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

/-! ## Following a document as it is edited (`Distill.changes`) -/

/-- Which document `Distill.changes` compares with, and how much to say about it. -/
structure ChangesParams where
  /-- The last document that this client was sent. Without it, everything is new. -/
  base? : Option (WithRpcRef TranslatedDocument) := none
  /-- Leave out everything but which declarations there are and whether they are verified. -/
  verdictsOnly? : Option Bool := none
  deriving RpcEncodable

/-- What changed in a document since `ChangesParams.base?`. -/
structure DocumentChanges where
  /-- The document that this leads to, to compare with next time. The client releases it then. -/
  document : WithRpcRef TranslatedDocument
  /-- Every command is up to date. Until then, nothing may be said about the document as a whole. -/
  complete : Bool
  /-- How many commands are up to date. Those after it are from an earlier version of the text. -/
  current : Nat
  parts : Array DocumentPart
  /-- The active notation, if it is different. -/
  notations? : Option (Array NotationEntry)
  deriving RpcEncodable

/-- How long to collect translated commands before sending them. -/
private def batchMs : Nat := 100

/-- A task that ends when Lean has checked the first command that `base` does not have yet, or when
there are no more commands. `i` is the number of the first of `snaps`. -/
private partial def somethingNew (base : TranslatedDocument) (known : Nat)
    (snaps : AsyncList IO.Error Snapshots.Snapshot) (i : Nat := 0) : BaseIO (ServerTask Unit) := do
  match snaps with
  | .nil => return .pure ()
  | .cons snap rest =>
    if i < known || (← base.hasKept i snap) then somethingNew base known rest (i + 1)
    else return .pure ()
  | .delayed task =>
    let continue_ : Except IO.Error (AsyncList IO.Error Snapshots.Snapshot) →
        BaseIO (ServerTask Unit)
      | .ok rest => somethingNew base known rest i
      | .error _ => return .pure ()
    if ← task.hasFinished then continue_ (← task.wait)
    else ServerTask.BaseIO.bindTaskCheap task continue_

private def verdictOnly : DocumentPart → DocumentPart
  | .add line c =>
    .add line { declarations := c.declarations.map fun d =>
      { id := d.id, declName := d.declName, role := d.role, span := d.span, steps := #[],
        verification := d.verification } }
  | part => part

/-- What changed since the client last asked. It answers as soon as there is something new, while
Lean is still checking the rest, so the client asks again until the answer is `complete`. -/
@[server_rpc_method]
def changes (params : ChangesParams) : RequestM (RequestTask DocumentChanges) := do
  let doc ← RequestM.readDoc
  let base := (params.base?.map (·.val)).getD {}
  let version : Int := doc.meta.version
  let known := if version == base.version then base.current else 0
  RequestM.mapTaskCostly (← somethingNew base known doc.cmdSnaps) fun _ => do
    RequestM.checkCancelled
    let start ← IO.monoMsNow
    let cancelled := (← read).cancelTk.wasCancelledByCancelRequest
    let (snaps, _, isAll) ← doc.cmdSnaps.getFinishedPrefixWithTimeout (batchMs / 2).toUInt32
    let (document, parts) ← base.advance version doc.meta.text snaps.toArray isAll do
      return (← cancelled) || (← IO.monoMsNow) - start > batchMs
    RequestM.checkCancelled
    return {
      document := ← WithRpcRef.mk document
      complete := document.complete
      current := document.current
      parts := if params.verdictsOnly?.getD false then parts.map verdictOnly else parts
      notations? := if document.notations == base.notations then none else some document.notations }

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
  let fm := doc.meta.text
  let lineStart := fm.lspPosToUtf8Pos { line := params.line, character := 0 }
  let lineEnd := fm.lspPosToUtf8Pos { line := params.line + 1, character := 0 }
  RequestM.mapTaskCostly (doc.cmdSnaps.waitUntil (·.endPos ≥ lineEnd)) fun (snaps, _) =>
    -- Usually one command. Two can share a line.
    let onLine := snaps.filter fun s =>
      s.endPos ≥ lineStart && (s.stx.getPos?.getD 0) ≤ lineEnd
    goalAtTrees (onLine.toArray.map (·.infoTree)) params.line params.character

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
  let name := params.leanName.toName
  let (checked, _) ← doc.cmdSnaps.getFinishedPrefix
  -- The name was shown, so it is usually known already. If not, Lean may be about to get to it.
  let known : ServerTask (List Snapshots.Snapshot) :=
    if checked.getLast?.any (·.env.contains name) then .pure checked
    else doc.cmdSnaps.waitAll.mapCheap (·.1)
  RequestM.mapTaskCostly known fun snaps =>
    resolveAtomInTrees (snaps.getLast?.toArray.map (·.infoTree)) params

/-! ## On-Demand Step Expansion (`Distill.expandStep`) -/

/-- Parameters identifying a step whose child derivation steps should be returned. -/
structure ExpandStepParams where
  decl : String
  stepId : String
  deriving FromJson, ToJson, Repr

/-- The commands that declare `decl`, so that nothing else has to be translated. -/
private def treesDeclaring (trees : Array InfoTree) (decl : String) : Array InfoTree :=
  if decl == "_example" then trees else
  trees.filter fun tree => (commandContext? tree).any fun ctx =>
    (findCommandDeclNames tree ctx.env).any (toString · == decl)

private partial def findStepById (steps : Array InteractiveStep) (stepId : String) :
    Option InteractiveStep := Id.run do
  for s in steps do
    if s.id == stepId then return some s
    if let some hit := findStepById s.children stepId then return some hit
  return none

/-- Look up `params.stepId` inside `params.decl` and return its child `InteractiveStep`s. -/
def expandStepInTrees (trees : Array InfoTree) (params : ExpandStepParams) :
    IO (Array InteractiveStep) := do
  let insp ← inspectTrees (treesDeclaring trees params.decl)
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
  let insp ← inspectTrees (treesDeclaring trees params.decl)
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
