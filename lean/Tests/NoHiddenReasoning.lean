import Lean
import Distill
import Distill.Definitions.Sets
import Distill.Library.Sets
import Distill.English.Automation
import Tests.NoHiddenReasoningLib

open Lean Meta Elab Command Tactic Distill Distill.Core Distill.English Distill.Informalize Distill.Tests.NoHiddenReasoning

namespace Distill.Tests.NoHiddenReasoningTest

private def regressionSuiteSrc : String :=
"open Distill Distill.English

theorem union_monotonicity (A B C : Set α) (h1 : A ⊆ B) : A ∪ C ⊆ B ∪ C := by
  Let x ∈ A ∪ C.
  If x ∈ A, then x ∈ B, so x ∈ B ∪ C.
  If x ∈ C, then x ∈ B ∪ C.

theorem union_monotonicity_4 (A B C D : Set α) (h1 : A ⊆ C) (h2 : B ⊆ D) : A ∪ B ⊆ C ∪ D := by
  Let x ∈ A ∪ B.
  If x ∈ A, then x ∈ C, so x ∈ C ∪ D.
  If x ∈ B, then x ∈ D, so x ∈ C ∪ D.

theorem union_commutativity (A B : Set α) : A ∪ B = B ∪ A := by
  We show A ∪ B ⊆ B ∪ A.
  Let x ∈ A ∪ B.
  Case 1: x ∈ A.
  Then x ∈ B ∪ A.
  Case 2: x ∈ B.
  Then x ∈ B ∪ A.
  We show B ∪ A ⊆ A ∪ B.
  Let x ∈ B ∪ A.
  Case 1: x ∈ B.
  Then x ∈ A ∪ B.
  Case 2: x ∈ A.
  Then x ∈ A ∪ B.

theorem contradiction_empty (A : Set α) (x : α) (h1 : x ∉ A) : x ∈ ∅ → x ∈ A := by
  Assume x ∈ ∅.
  This is a contradiction.

theorem r9_cited_auto (A B C : Set α) (h1 : A ⊆ B) (h2 : B ⊆ C) (h3 : x ∈ A) : x ∈ C := by
  Since x ∈ A, we have x ∈ B.
  Since x ∈ B, we have x ∈ C.

theorem union_cases_exist (A B C : Set α) (h1 : A ⊆ C) (h2 : B ⊆ C) : A ∪ B ⊆ C := by
  Let x ∈ A ∪ B.
  There are two cases.
  Case 1: x ∈ A.
  Then x ∈ C.
  Case 2: x ∈ B.
  Then x ∈ C.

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
    "  recordValidatedEnglishDetail \"auto\" \"This is not valid Distill English syntax!!!\" \"exact trivial\" none\n" ++
    "  evalTactic (← `(tactic| exact trivial))\n" ++
    "theorem unavail_detail_check : True := by\n" ++
    "  emit_unavail_detail_test\n"
  let inputCtx := Parser.mkInputContext src "NoHiddenReasoning.unavail"
  let cmdState := { Command.mkState env {} {} with infoState := { enabled := true } }
  let s ← liftIO <| IO.processCommands inputCtx {} cmdState
  let mut foundUnavail := false
  for t in s.commandState.infoState.trees.toArray do
    let decls ← liftIO <| extractTree t
    for d in decls do
      if d.declName == `unavail_detail_check then
        for st in d.steps do
          if st.implicitDetails.any (fun det => det.kind == "explanation_unavailable" && det.leanTactic == "exact trivial") then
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
