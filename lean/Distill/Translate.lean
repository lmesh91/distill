import Lean.Server.Rpc.RequestHandling
import Distill.Core.Invariants
import Distill.English
import Distill.Translation.File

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

/-! ## A whole document at once (`Distill.inspect`) -/

/-- Inspect an array of `(InfoTree, hasErrors)` command snapshots into a complete
`DocumentInspection` (declarations, semantic tokens, line translations, active notations, and
math spans). -/
def inspectTreesWithStatus (entries : Array (InfoTree × Bool)) (first? : Option Environment := none) (details : Details := .ofAll) : IO DocumentInspection := do
  let cache ← RenderCache.new
  let fileNotations := entries.flatMap (extractFileNotations ·.1)
  let mut commands := #[]
  let mut before? := first?
  let mut above : Array CommandAbove := #[]
  let mut environments : Array (Option Environment) := #[]
  for (tree, hasErrors) in entries do
    environments := environments.push before?
    let known := environments
    let result ← translateCommand cache tree hasErrors (notationsFor fileNotations) (before? := before?) (above := above)
      (environmentAbove? := fun n => known[n]?.join) (details := details)
    commands := commands.push (result.translation, 0)
    above := above.push { stx := (commandOf? tree).getD .missing, names := result.extracted.map (·.declName) }
    before? := (commandContext? tree).map (·.env) <|> before?
  let env? := (entries.reverse.findSome? (commandContext? ·.1)).map (·.env)
  return assembleInspection commands env? fileNotations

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
        let sp := editorPosition fm p
        let ep := editorPosition fm q
        let lo0 := if sp.line > 0 then sp.line - 1 else 0
        let hi0 := if ep.line > 0 then ep.line - 1 else lo0
        match acc with
        | none => some (lo0, hi0)
        | some (lo, hi) => some (min lo lo0, max hi hi0)
      | _, _ => acc

/-- Inspect command `InfoTree`s together with a `MessageLog`, matching each error message to the
command `InfoTree` whose span contains it (matching `Distill.inspect`'s per-snapshot error status).
Unlocated errors (`m.pos.line == 0`) conservatively mark all trees as errored. -/
def inspectTreesWithMessages (trees : Array InfoTree) (msgs : MessageLog) (first? : Option Environment := none) : IO DocumentInspection := do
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
  inspectTreesWithStatus entries first?

/-- Inspect an array of error-free command `InfoTree`s into a `DocumentInspection`. -/
def inspectTrees (trees : Array InfoTree) (details : Details := .ofAll) : IO DocumentInspection :=
  inspectTreesWithStatus (trees.map (·, false)) (details := details)

structure InspectParams where
  /-- An earlier version that this client was sent. Only what changed since then is translated. It
  must have arrived before the next edit: Lean stops checking a version when it gets a new one, and
  then its translation can be of half a proof. -/
  base? : Option (WithRpcRef TranslatedDocument) := none
  /-- Send a reference to this version, to be the next `base?`. The client has to release it. -/
  keep? : Option Bool := none
  /-- Nobody reads the answer, so it has no formulas and no steps: only what each theorem means, and whether it is proved. -/
  onlyChecked? : Option Bool := none
  /-- Answer with what a reader need not wait for. `Distill.confirm` gives the rest. -/
  draft? : Option Bool := none
  deriving RpcEncodable

/-- A `DocumentInspection`, with the reference that `InspectParams.keep?` asks for. -/
structure InspectResult where
  inspection : DocumentInspection
  document? : Option (WithRpcRef TranslatedDocument) := none

/-- The reference is one more field of the inspection. -/
instance : RpcEncodable InspectResult where
  rpcEncode r := do
    let inspection := toJson r.inspection
    let some document := r.document? | return inspection
    return inspection.setObjVal! "document" (← rpcEncode document)
  rpcDecode j := do
    let document? ← match j.getObjVal? "document" with
      | .ok ref => some <$> rpcDecode ref
      | .error _ => pure none
    return { inspection := ← fromJson? j, document? }

/-- Primary RPC endpoint returning the full structured `DocumentInspection` for the current
document, with the errors of each command in its declarations' `VerificationSummary`. -/
@[server_rpc_method]
def inspect (params : InspectParams) : RequestM (RequestTask InspectResult) := do
  let doc ← RequestM.readDoc
  let base := (params.base?.map (·.val)).getD {}
  RequestM.mapTaskCostly doc.cmdSnaps.waitAll fun (snaps, error?) => do
    let document ← base.update (snaps.toArray.map fun s => .of doc.meta.text s.stx s.cmdState)
      (isFinished := error?.isNone) (isOnlyChecked := params.onlyChecked?.getD false) (isOnDemand := true) (isDraft := params.draft?.getD false)
    let document? ← if params.keep?.getD false then some <$> WithRpcRef.mk document else pure none
    return { inspection := document.inspection, document? }

structure ConfirmParams where
  /-- What `Distill.inspect` answered with `draft` -/
  draft : WithRpcRef TranslatedDocument
  deriving RpcEncodable

/-- The verdict on a draft. What there is to read is what the client has. -/
structure ConfirmResult where
  accounting : Accounting
  isVerified : Bool
  /-- The Lean of some steps is not confirmed yet, and `Distill.writeLean` does that. -/
  isLeanOpen : Bool
  document : WithRpcRef TranslatedDocument
  deriving RpcEncodable

/-- Whether everything in a draft is proved. Until this has answered, nothing is verified. It does not wait for the Lean, unless the verdict can depend on that: see `judge`. -/
@[server_rpc_method]
def confirm (params : ConfirmParams) : RequestM (RequestTask ConfirmResult) :=
  RequestM.asTask do
    let draft := params.draft.val
    -- The next version may be there already.
    RequestM.checkCancelled
    let document ← draft.judge
    let inspection := document.inspection
    -- Nobody hears of a reference that is made for an answer that is not sent, so nobody releases it.
    RequestM.checkCancelled
    return { accounting := inspection.accounting, isVerified := inspection.isVerified, document := ← WithRpcRef.mk document
             isLeanOpen := draft.commands.any (·.isDraft) }

/-- The same document with Lean that does what each step does, and has nothing in it that it does not need. Whoever reads and writes English does not wait for this.
If a step cannot be said in Lean, this takes the verdict back. -/
@[server_rpc_method]
def writeLean (params : ConfirmParams) : RequestM (RequestTask InspectResult) :=
  RequestM.asTask do
    RequestM.checkCancelled
    let document ← params.draft.val.confirm
    RequestM.checkCancelled
    return { inspection := document.inspection, document? := some (← WithRpcRef.mk document) }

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
when the cursor sits outside any exact tactic span.

A step can have others below it, such as a claim with its proof, or cases. On its own lines, nothing of that has been said yet, so what comes after them is what the steps inside
begin with, and not what is known once everything is proved. -/
def goalAtTrees (trees : Array InfoTree) (line character : Nat) : IO GoalAtResult := do
  let targetPos : Position := { line := line + 1, column := character }
  let mut exactMatches : Array (Nat × ContextInfo × TacticInfo) := #[]
  let mut lineMatches : Array (Nat × ContextInfo × TacticInfo) := #[]
  let mut below : Array (ContextInfo × TacticInfo) := #[]
  for tree in trees do
    let some rootCtx := commandContext? tree | continue
    let fm := rootCtx.fileMap
    let nodes := tree.collectNodesBottomUp fun ci info _ acc =>
      match info with
      | .ofTacticInfo ti =>
        if isContainerTacticKind ti.stx.getKind || ti.stx.isToken "by" then acc
        else
          let s? := ti.stx.getPos? (canonicalOnly := true)
          let e? := ti.stx.getTailPos? (canonicalOnly := true)
          match s?, e? with
          | some s, some e =>
            let sp := editorPosition fm s
            let ep := editorPosition fm e
            let spanLen := e.byteIdx - s.byteIdx
            let afterStart :=
              sp.line < targetPos.line ||
              (sp.line == targetPos.line && sp.column ≤ targetPos.column)
            let beforeEnd :=
              targetPos.line < ep.line ||
              (targetPos.line == ep.line && targetPos.column ≤ ep.column + 1)
            if afterStart && beforeEnd then
              (some true, spanLen, ci, ti) :: acc
            else if sp.line == targetPos.line then
              (some false, spanLen, ci, ti) :: acc
            -- The bracket at the end of `rw [a, b]` is no step.
            else if sp.line > targetPos.line && !ti.goalsBefore.isEmpty && !ti.stx.isAtom then
              (none, spanLen, ci, ti) :: acc
            else acc
          | _, _ => acc
      | _ => acc
    for (isExact, spanLen, ci, ti) in nodes do
      match isExact with
      | some true => exactMatches := exactMatches.push (spanLen, ci, ti)
      | some false => lineMatches := lineMatches.push (spanLen, ci, ti)
      | none => below := below.push (ci, ti)
  let candidates := if !exactMatches.isEmpty then exactMatches else lineMatches
  let sorted := (candidates.toList.mergeSort (·.1 ≤ ·.1)).toArray
  let some (_, ci, ti) := sorted[0]? | return { found := false, line, character }
  let goalsBefore ← ti.goalsBefore.toArray.filterMapM (renderGoalContext ci ti.mctxBefore ·)
  let start (t : TacticInfo) : Nat := (t.stx.getPos?.getD 0).byteIdx
  let stop (t : TacticInfo) : Nat := (t.stx.getTailPos?.getD 0).byteIdx
  -- Its first line can have a tactic of its own, with what it says and nothing below.
  let fm := ci.fileMap
  let whole := candidates.foldl (init := stop ti) fun last (_, _, t) => if (editorPosition fm ⟨start t⟩).line == targetPos.line then max last (stop t) else last
  let inside := (below.filter fun (_, t) => start ti < start t && stop t ≤ whole).toList.mergeSort fun (_, a) (_, b) =>
    start a < start b || (start a == start b && stop a ≥ stop b)
  -- What they begin with: the goals of the outermost steps that none of them has left for a later one. Two cases have one each.
  let mut begins : Array (ContextInfo × MetavarContext × MVarId) := #[]
  let mut left : Std.HashSet MVarId := {}
  let mut outer? : Option (Nat × Nat) := none
  for (ci, t) in inside do
    let isOuter := outer?.all fun outer => outer == (start t, stop t) || outer.2 ≤ start t
    unless isOuter do continue
    outer? := some (start t, stop t)
    for g in t.goalsBefore do
      unless left.contains g do begins := begins.push (ci, t.mctxBefore, g)
      left := left.insert g
    left := left.insertMany t.goalsAfter
  let goalsAfter ← if begins.isEmpty then ti.goalsAfter.toArray.filterMapM (renderGoalContext ci ti.mctxAfter ·) else
    begins.filterMapM fun (ci, mctx, g) => renderGoalContext ci mctx g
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

/-- Explain an atom of `trees`: what it means in words, its docstring and its Lean signature. -/
def resolveAtomInTrees (trees : Array InfoTree) (params : ResolveAtomParams) : IO Explanation := do
  let unknown : Explanation :=
    { kind := params.kind, title := params.title, leanName? := some params.leanName }
  let some ctx := trees.reverse.findSome? commandContext? | return unknown
  let name := params.leanName.toName
  try
   let explanation ← ctx.runMetaM {} (explain params.kind params.title name)
   -- A class of a library, with all that it has from others
   if explanation.meaning?.isNone && isClass ctx.env name then
     if let some (said, _) ← sayAgainInFull? ctx name then
       let lines := said.lines.toList.map (·.2.text)
       return { explanation with meaning? := some (Array.flatten (lines.intersperse #[.text "\n"]).toArray) }
   ctx.runMetaM {} do
    -- What a theorem says, unless its author has said it better.
    let some (.thmInfo info) := (← getEnv).find? name | return explanation
    if explanation.doc?.isSome then return explanation
    let statement? ← try some <$> renderStatement name info.type catch _ => pure none
    return { explanation with meaning? := statement?.map (·.1.text) }
  catch _ => return unknown

/-- RPC endpoint resolving full hover metadata for a clicked or hovered semantic atom. -/
@[server_rpc_method]
def resolveAtom (params : ResolveAtomParams) : RequestM (RequestTask Explanation) := do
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
  let found := trees.filter fun tree => (commandContext? tree).any fun ctx =>
    (findCommandDeclNames tree ctx.env).any (toString · == decl)
  -- An example has no name in Lean, and neither has a theorem that Lean did not accept.
  if found.isEmpty then trees else found

private partial def findStepById (steps : Array InteractiveStep) (stepId : String) :
    Option InteractiveStep := Id.run do
  for s in steps do
    if s.id == stepId then return some s
    if let some hit := findStepById s.children stepId then return some hit
  return none

private def findStepIn (inspection : DocumentInspection) (decl stepId : String) : Option InteractiveStep :=
  (inspection.declarations.filter (·.declName == decl)).findSome? (findStepById ·.steps stepId)

/-- Look up `params.stepId` inside `params.decl` and return its child `InteractiveStep`s. Only the details of this step are found for that. -/
def expandStepInTrees (trees : Array InfoTree) (params : ExpandStepParams) :
    IO (Array InteractiveStep) := do
  let trees := treesDeclaring trees params.decl
  let find? (details : Details) := return findStepIn (← inspectTrees trees details) params.decl params.stepId
  let some step ← find? .onDemand | return ((← find? .ofAll).map (·.children)).getD #[]
  let (true, true, some span) := (step.hasExpansion, step.children.isEmpty, step.leanSpans[0]?) | return step.children
  return ((← find? (.ofStepAt span)).map (·.children)).getD #[]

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
  let trees := treesDeclaring trees params.decl
  -- A step is the same with its details and without them, and they can be steps themselves.
  for details in [Details.onDemand, .ofAll] do
    if let some step := findStepIn (← inspectTrees trees details) params.decl params.stepId then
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
