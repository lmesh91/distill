import Lean
import Distill
import Distill.Library.Sets
import Distill.English.Automation
import Tests.NoHiddenReasoningLib

open Lean Meta Elab Command Tactic Distill Distill.Core Distill.English Distill.Informalize Distill.Tests.NoHiddenReasoning

namespace Distill.Tests.NoHiddenReasoningTest

private def regressionSuiteSrc : String :=
"open Distill Distill.English

theorem subset_inter_nhr (A B C : Set α) (h1 : C ⊆ A) (h2 : C ⊆ B) : C ⊆ A ∩ B := by
  Let x ∈ C.
  Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.
  Because C ⊆ B and x ∈ C, we have that x ∈ B by the definition of subset.
  Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection.

theorem diff_subset_nhr (A B : Set α) : A \\ B ⊆ A := by
  Let x ∈ A \\ B.
  Because x ∈ A \\ B, we have that x ∈ A by the definition of difference.
  Therefore, x ∈ A.

theorem inter_comm_eq_nhr (A B : Set α) : A ∩ B = B ∩ A := by
  We show both inclusions.
  First, we show that A ∩ B ⊆ B ∩ A.
  Let x ∈ A ∩ B.
  Since x ∈ A ∩ B, we have x ∈ A and x ∈ B.
  Therefore x ∈ B ∩ A.
  Next, we show that B ∩ A ⊆ A ∩ B.
  Let x ∈ B ∩ A.
  Since x ∈ B ∩ A, we have x ∈ B and x ∈ A.
  Therefore x ∈ A ∩ B.

theorem r9_cited_auto (A B C : Set α) (h1 : A ⊆ B) (h2 : B ⊆ C) (h3 : x ∈ A) : x ∈ C := by
  Since x ∈ A, we have x ∈ B.
  Since x ∈ B, we have x ∈ C.

theorem inter_comm_eng (A B : Set α) : A ∩ B ⊆ B ∩ A := by
  Let x ∈ A ∩ B.
  Since x ∈ A ∩ B, we have x ∈ A and x ∈ B.
  Therefore x ∈ B ∩ A.

example (A B C D : Set α) (h1 : A ⊆ C) (h2 : B ⊆ D) : A ∩ B ⊆ C ∩ D := by
  Let x ∈ A ∩ B.
  Since x ∈ A ∩ B, we have x ∈ A and x ∈ B.
  Since A ⊆ C, x ∈ A implies x ∈ C.
  Since B ⊆ D, x ∈ B implies x ∈ D.
  Thus x ∈ C and x ∈ D, which means x ∈ C ∩ D.
"

-- 1. Property test: zero hidden reasoning violations across the English regression suite
#eval show CommandElabM Unit from do
  let env ← getEnv
  let (verifiedSteps, violations) ← liftIO <| auditSource env regressionSuiteSrc "NoHiddenReasoning.regression"
  if verifiedSteps < 20 then
    throwError s!"NoHiddenReasoning: expected >=20 verified English steps in regression suite, got {verifiedSteps}"
  if !violations.isEmpty then
    let mut msg := s!"NoHiddenReasoning: found {violations.size} violation(s) across {verifiedSteps} verified steps:\n"
    for v in violations do
      msg := msg ++ s!"  [{v.declName}] step={v.stepIdx} src=\"{v.rawSource}\" hyps={v.missingHyps} consts={v.missingConsts} unavail={v.hasUnavailableDetail}\n"
    throwError msg
  IO.println s!"[PASS] NoHiddenReasoning regression suite: {verifiedSteps} verified steps, 0 violations"

-- 2. Negative test: a generated detail that fails to parse or elaborate must record
-- `kind == "explanation_unavailable"` with its Lean evidence (never silently dropped)
-- and MUST be flagged as a failure by `auditSource`.
#eval show CommandElabM Unit from do
  let env ← getEnv
  let src :=
    "open Lean Elab Tactic Distill Distill.English\n" ++
    "elab \"emit_unavail_detail_test\" : tactic => do\n" ++
    "  discard <| recordValidatedEnglishDetail .detail \"This is not valid Distill English syntax!!!\" \"exact trivial\" none\n" ++
    "  evalTactic (← `(tactic| exact trivial))\n" ++
    "theorem unavail_detail_check : True := by\n" ++
    "  emit_unavail_detail_test\n"
  let inputCtx := Parser.mkInputContext src "NoHiddenReasoning.unavail"
  let cmdState := { Command.mkState env {} (Elab.async.set {} true) with infoState := { enabled := true } }
  let s ← liftIO <| IO.processCommands inputCtx {} cmdState
  let mut foundUnavail := false
  for t in s.commandState.infoState.trees.toArray do
    let decls ← liftIO <| extractTree t
    for d in decls do
      if d.declName == `unavail_detail_check then
        for st in d.steps do
          if st.generatedChildren.any (fun det => det.kind == .explanationUnavailable && det.leanSource? == some "exact trivial") then
            foundUnavail := true
  if !foundUnavail then
    throwError "Expected recordValidatedEnglishDetail to record kind == 'explanation_unavailable' with leanTactic == 'exact trivial'"
  IO.println "[PASS] NoHiddenReasoning: failed detail generation emits explanation_unavailable with Lean evidence"

-- 3. Auxiliary `_proof_*` unfolding test: verify that `collectStepEvidence` inspects
-- the body of `_proof_*` theorems rather than skipping them, so a non-core theorem
-- hidden inside an auxiliary `_proof_*` constant is still reported.
#eval show CommandElabM Unit from do
  let env ← getEnv
  let src :=
    "theorem secret_domain_lemma (P : Prop) (h : P) : P := h\n" ++
    "theorem host._proof_1 (P : Prop) (h : P) : P := secret_domain_lemma P h\n"
  let inputCtx := Parser.mkInputContext src "NoHiddenReasoning.auxCheck"
  let cmdState := Command.mkState env {} {}
  let s ← liftIO <| IO.processCommands inputCtx {} cmdState
  let (_, usedConsts) := collectStepEvidence s.commandState.env {} [] (mkConst `host._proof_1)
  if !usedConsts.contains `secret_domain_lemma then
    throwError s!"Expected collectStepEvidence to unfold host._proof_1 and find secret_domain_lemma, got {usedConsts}"
  if usedConsts.contains `host._proof_1 then
    throwError s!"Expected host._proof_1 to be unfolded rather than returned raw, got {usedConsts}"
  IO.println "[PASS] NoHiddenReasoning: auxiliary _proof_* constants are unfolded and their inner constants checked"

end Distill.Tests.NoHiddenReasoningTest
