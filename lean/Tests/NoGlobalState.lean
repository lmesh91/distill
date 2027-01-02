import Lean
import Distill
import Distill.Library.Sets
import Distill.English.Automation
import Distill.English.Tactics
import Distill.Informalize.Extract

open Lean Meta Elab Command Distill Distill.Core Distill.Informalize

namespace Distill.Tests.NoGlobalState

/-- Explicit allowlist for any global mutable reference in `Distill.*`.
Any entry MUST include a written justification. -/
def allowedMutableRefs : Array (Name × String) := #[
  (`Distill.English.SaidFacts.used,
    "A field, not a global: each calculation notes in its own which of its facts it has used."),
  (`Distill.English.answers,
    "A cache of searches for proofs. The key is all that a search can look at: the goal, the facts with their names, the options and what the \
     document defines above. So it gives back what the same search has found before, and Lean checks the proof again."),
  (`Distill.English.kept,
    "What Lean knows after a step of a block, as it keeps that after each step of a proof. The key is all of the text up to there, and the state \
     that the step began with."),
  (`Distill.English.Kept.isChecked,
    "A field, not a global: it says whether Lean has finished checking what a kept step has added, and only becomes true."),
  (`Distill.English.refusals,
    "It only counts, and is compared with itself: if it has grown, a search is repeated that would otherwise be known to fail. Another proof at the \
     same time can make it grow, and then a search is repeated for nothing, with the same result."),
  (`Distill.Informalize.known,
    "A cache of what a text of Lean does. The key is all that this depends on: the text, the goals with their facts before and after, the options and \
     what the document defines above."),
  (``Distill.Core.RenderCache.formulas,
    "A field, not a global: each inspection creates its own cache and drops it when it is done."),
  (``Distill.Core.RenderCache.phrases,
    "A field, not a global: each inspection creates its own cache and drops it when it is done."),
  (``Distill.Core.RenderCache.notations,
    "A field, not a global: each inspection creates its own cache and drops it when it is done."),
  (``Distill.Core.RenderCache.needed,
    "A field, not a global: each inspection creates its own cache and drops it when it is done."),
  (``Distill.Core.RenderCache.constants,
    "A field, not a global: each inspection creates its own cache and drops it when it is done.")
]

private partial def exprContainsRefType : Expr → Bool
  | .const c _ =>
    c == ``IO.Ref || c == ``ST.Ref
  | .app f a => exprContainsRefType f || exprContainsRefType a
  | .forallE _ d b _ => exprContainsRefType d || exprContainsRefType b
  | .lam _ d b _ => exprContainsRefType d || exprContainsRefType b
  | .letE _ t v b _ => exprContainsRefType t || exprContainsRefType v || exprContainsRefType b
  | .mdata _ e => exprContainsRefType e
  | .proj _ _ e => exprContainsRefType e
  | _ => false

/-- Check whether `e` has return type `IO.Ref _`, `ST.Ref _`, or an IO/EIO/BaseIO/EST
computation returning a mutable reference (which catches both `initialize r : IO.Ref _`
constants and their `_init` functions). -/
private partial def isMutableRefReturnType (e : Expr) : Bool :=
  match e with
  | .forallE _ _ b _ => isMutableRefReturnType b
  | .mdata _ inner => isMutableRefReturnType inner
  | _ =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    match fn with
    | .const c _ =>
      if c == ``IO.Ref || c == ``ST.Ref then true
      else if c == ``IO || c == ``BaseIO || c == ``EIO || c == ``EST then
        args.any exprContainsRefType
      else false
    | _ => false

-- ============================================================================
-- 1. STATIC CHECK: zero global IO.Ref / ST.Ref constants in Distill.*
-- ============================================================================
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut scanned := 0
  let mut offenders : Array (Name × String) := #[]
  for (name, ci) in env.constants.map₁.toList do
    -- A private name begins with `_private` and its file.
    -- The function that sets one up (`initFn`) stands beside the reference, which counts.
    if (privateToUserName name).getRoot == `Distill && !name.components.any (·.toString.startsWith "initFn") then
      scanned := scanned + 1
      if isMutableRefReturnType ci.type then
        let allowed := allowedMutableRefs.any fun (an, just) => an == privateToUserName name && !just.trimAscii.toString.isEmpty
        if !allowed then
          offenders := offenders.push (name, toString ci.type)
  for (name, ci) in env.constants.map₂.toList do
    -- A private name begins with `_private` and its file.
    -- The function that sets one up (`initFn`) stands beside the reference, which counts.
    if (privateToUserName name).getRoot == `Distill && !name.components.any (·.toString.startsWith "initFn") then
      scanned := scanned + 1
      if isMutableRefReturnType ci.type then
        let allowed := allowedMutableRefs.any fun (an, just) => an == privateToUserName name && !just.trimAscii.toString.isEmpty
        if !allowed then
          offenders := offenders.push (name, toString ci.type)
  if !offenders.isEmpty then
    let mut msg := s!"NoGlobalState STATIC CHECK FAILED: found {offenders.size} global mutable reference(s) in Distill.*:\n"
    for (n, ty) in offenders do
      msg := msg ++ s!"  - {n} : {ty}\n"
    throwError msg
  IO.println s!"[PASS] NoGlobalState static check: scanned {scanned} Distill.* constants, 0 global mutable refs (allowlist size = {allowedMutableRefs.size})"

-- ============================================================================
-- 1b. One function sets how long a search may take. Whoever sets a limit by hand forgets that Lean checks lemmas on the same thread in some files,
--     and then a sentence is refused there that is accepted elsewhere.
-- ============================================================================
#eval show CommandElabM Unit from do
  let mut byHand : Array Name := #[]
  for (name, ci) in (← getEnv).constants.map₁.toList do
    if (privateToUserName name).getRoot == `Distill then
      if let some v := ci.value? (allowOpaque := true) then
        if v.getUsedConstants.contains ``Lean.Core.Context.mk then byHand := byHand.push (privateToUserName name)
  unless byHand == #[``Distill.withTimeLimit] do throwError "Use `withTimeLimit` instead of setting a limit by hand in {byHand}"

-- ============================================================================
-- 2. BEHAVIORAL CHECK: elaboration invariance across 4 contexts
--    (a) alone
--    (b) twice in a row in one file
--    (c) after an unrelated failing proof
--    (d) with the file's declarations in reverse order
-- ============================================================================

structure StepSnapshot where
  idx : Nat
  sourceMode : String
  hasSorry : Bool
  admittedDeps : Array Nat
  details : Array (String × String × String)
  recordedLeanTactics : Array String
  deriving BEq, Repr, Inhabited

structure DiagSnapshot where
  severity : String
  relLine : Nat
  text : String
  deriving BEq, Repr, Inhabited

structure ProofSnapshot where
  declName : String
  hasSorry : Bool
  hasOpenGoals : Bool
  diags : Array DiagSnapshot
  steps : Array StepSnapshot
  deriving BEq, Repr, Inhabited

private def sevToString : MessageSeverity → String
  | .information => "info"
  | .warning => "warning"
  | .error => "error"

private def sourceModeToString : StepSourceMode → String
  | .english => "english"
  | .lean => "lean"
  | .mixed => "mixed"

private def elabAndExtract (env : Environment) (src : String) (targetDecl : String) :
    IO ProofSnapshot := do
  let inputCtx := Parser.mkInputContext src "NoGlobalState.behavioral"
  let cmdState := { Command.mkState env {} (Elab.async.set {} true) with infoState := { enabled := true } }
  let s ← IO.processCommands inputCtx {} cmdState
  let trees := s.commandState.infoState.trees.toArray
  let mut foundDecl? : Option ExtractedDecl := none
  for t in trees do
    let decls ← extractTree t
    for d in decls do
      if d.declName.toString == targetDecl then
        foundDecl? := some d
  let some d := foundDecl?
    | throw <| IO.userError s!"NoGlobalState: declaration '{targetDecl}' not found in InfoTree"
  let startLine1 := d.span.startLine + 1
  let endLine1 := d.steps.foldl (fun mx st => max mx (st.span.endLine + 1)) (d.span.endLine + 1)
  let mut diags : Array DiagSnapshot := #[]
  for m in s.commandState.messages.toList do
    if m.pos.line >= startLine1 && m.pos.line <= endLine1 then
      let txt ← m.data.toString
      diags := diags.push {
        severity := sevToString m.severity
        relLine := m.pos.line - startLine1
        text := txt
      }
  let steps : Array StepSnapshot := d.steps.map fun st => {
    idx := st.idx
    sourceMode := sourceModeToString st.sourceMode
    hasSorry := st.hasSorry
    admittedDeps := st.admittedDeps
    details := st.generatedChildren.map fun det => (det.kind.toWire, det.englishSource?.getD "", det.leanSource?.getD "")
    recordedLeanTactics := st.recordedLeanTactics
  }
  return {
    declName := targetDecl
    hasSorry := d.hasSorry
    hasOpenGoals := d.hasOpenGoals
    diags
    steps
  }

private def headerPreamble : String :=
  "open Distill Distill.English\n\n"

private def proofRecovery (name : String) : String :=
s!"theorem {name} (A B C : Set α) (h2 : B ⊆ C) (h3 : x ∈ A) : x ∈ C := by
  We have x ∈ B ∩ C.
  Since x ∈ B, we have x ∈ C.
"

private def proofDetails (name : String) : String :=
s!"theorem {name} (A B C : Set α) (h1 : A ⊆ B) (h2 : B ⊆ C) (h3 : x ∈ A) : x ∈ C := by
  Since x ∈ A, we have x ∈ B.
  Since x ∈ B, we have x ∈ C.
"

private def proofWarning (name : String) : String :=
s!"theorem {name} (A B : Set α) (h1 : A ⊆ B) (h2 : x ∈ A) : x ∈ B := by
  Assume x ∈ A.
  Assume x ∈ A.
  Since x ∈ A, we have x ∈ B.
"

private def proofCases (name : String) : String :=
s!"theorem {name} (A B C : Set α) (h1 : A ⊆ C) (h2 : B ⊆ C) : A ∪ B ⊆ C := by
  Let x ∈ A ∪ B.
  There are two cases.
  Case 1: x ∈ A.
  Then x ∈ C.
  Case 2: x ∈ B.
  Then x ∈ C.
"

private def unrelatedFailingProof : String :=
"theorem unrelated_broken_proof (A B : Set α) : A ⊆ B := by
  Let x ∈ A.
  We have x ∈ B.
  Therefore x ∈ ∅.
"

private def assertSnapshotEq (label : String) (expected actual : ProofSnapshot) : IO Unit := do
  let expNorm := { expected with declName := "" }
  let actNorm := { actual with declName := "" }
  if expNorm != actNorm then
    throw <| IO.userError
      s!"NoGlobalState BEHAVIORAL MISMATCH ({label}):\n  EXPECTED: {repr expNorm}\n  ACTUAL:   {repr actNorm}"

#eval show CommandElabM Unit from do
  let env ← getEnv
  let cases : Array (String × (String → String)) := #[
    ("beh_recovery", proofRecovery),
    ("beh_details", proofDetails),
    ("beh_warning", proofWarning),
    ("beh_cases", proofCases)
  ]

  -- (a) Alone baselines
  let mut baselines : Array (String × ProofSnapshot) := #[]
  for (name, mkProof) in cases do
    let snap ← liftIO <| elabAndExtract env (headerPreamble ++ mkProof name) name
    if name == "beh_recovery" then
      let hasAdm := snap.steps.any (·.hasSorry)
      let hasVga := snap.steps.any fun st => !st.admittedDeps.isEmpty
      if !hasAdm || !hasVga then
        throwError s!"beh_recovery did not exercise admitted/verifiedGivenAdmitted: {repr snap}"
    if name == "beh_details" then
      let hasDet := snap.steps.any fun st => !st.details.isEmpty
      if !hasDet then
        throwError s!"beh_details did not exercise generated details: {repr snap}"
    if name == "beh_warning" then
      let hasWarn := snap.diags.any (·.severity == "warning")
      if !hasWarn then
        throwError s!"beh_warning did not exercise duplicate-assumption warning: {repr snap}"
    baselines := baselines.push (name, snap)

  -- (b) Twice in a row in one file
  for i in [:cases.size] do
    let (name, mkProof) := cases[i]!
    let (_, base) := baselines[i]!
    let name2 := name ++ "_copy2"
    let src := headerPreamble ++ mkProof name ++ "\n" ++ mkProof name2
    let snap1 ← liftIO <| elabAndExtract env src name
    let snap2 ← liftIO <| elabAndExtract env src name2
    liftIO <| assertSnapshotEq s!"twice-in-a-row #1 ({name})" base snap1
    liftIO <| assertSnapshotEq s!"twice-in-a-row #2 ({name})" base snap2

  -- (c) After an unrelated failing proof
  for i in [:cases.size] do
    let (name, mkProof) := cases[i]!
    let (_, base) := baselines[i]!
    let src := headerPreamble ++ unrelatedFailingProof ++ "\n" ++ mkProof name
    let snap ← liftIO <| elabAndExtract env src name
    liftIO <| assertSnapshotEq s!"after-failing-proof ({name})" base snap

  -- (d) All declarations in reverse order (and forward order)
  let fwdSrc := headerPreamble ++ String.intercalate "\n" (cases.toList.map fun (n, f) => f n)
  let revSrc := headerPreamble ++ String.intercalate "\n" (cases.toList.reverse.map fun (n, f) => f n)
  for i in [:cases.size] do
    let (name, _) := cases[i]!
    let (_, base) := baselines[i]!
    let snapFwd ← liftIO <| elabAndExtract env fwdSrc name
    let snapRev ← liftIO <| elabAndExtract env revSrc name
    liftIO <| assertSnapshotEq s!"forward-order ({name})" base snapFwd
    liftIO <| assertSnapshotEq s!"reverse-order ({name})" base snapRev

  IO.println s!"[PASS] NoGlobalState behavioral check: all {cases.size} proofs identical across (a) alone, (b) twice-in-a-row, (c) after-failing-proof, and (d) reverse-order"

end Distill.Tests.NoGlobalState
