import Lean
import Distill

/-!
# Recorded English→Lean Regression Suite (Item 2)

Verifies that the Lean view built strictly from recorded `RecordedLeanTactic` info-tree data
(zero candidate search, zero hardcoded simp lists) compiles cleanly through Lean 4 with 0 errors
and 0 `sorry` for every English test proof category, including:
1. Subset property of intersection (with definitional suffices)
2. Union monotonicity (2-set case split via `If ... Otherwise ...`)
3. Union monotonicity (4-set case split)
4. Union commutativity (extensionality + two inclusions + case splits)
5. Existential witness elimination & introduction (`Choose x such that ...`)
6. Existential assumption unpacking (`Suppose that there exists ...`)
7. Proof by contradiction (`Suppose for contradiction that ...`, `This is a contradiction.`)
8. Set difference (`A \ B ⊆ A`)
9. Function extensionality (`(fun x => f x) = f`)
-/

namespace Distill.Tests.RecordedLeanSuite

open Lean Elab Command Distill Distill.Core

private def elabWithEnv (env : Environment) (src : String) (fileName : String) :
    IO (Array InfoTree × MessageLog) := do
  let inputCtx := Parser.mkInputContext src fileName
  let commandState := Command.mkState env {} {}
  let commandState := { commandState with infoState := { enabled := true } }
  let s ← IO.processCommands inputCtx {} commandState
  return (s.commandState.infoState.trees.toArray, s.commandState.messages)

/-- Build the standalone Lean view for all declarations in an English source snippet using
ONLY `decl.leanHeader?` and each step's recorded `step.leanSource?`. -/
private def buildGeneratedLeanView (preamble : String) (doc : DocumentInspection) : String :=
  let declTexts := doc.declarations.toList.map fun d =>
    let header := d.leanHeader?.getD s!"theorem {d.declName} := by"
    let stepLines := d.steps.toList.filterMap (·.leanSource?) |>.flatMap fun s =>
      (s.splitOn "\n").map fun ln => s!"  {ln}"
    s!"{header}\n" ++ String.intercalate "\n" stepLines
  preamble ++ "\n\n" ++ String.intercalate "\n\n" declTexts

/-- Verify that an English proof elaborates cleanly, produces a recorded Lean view, and that
the generated Lean view ITSELF compiles cleanly with 0 errors and 0 `sorry`. -/
private def assertRecordedLeanCompiles (env : Environment) (label : String)
    (engPreamble leanPreamble engBody : String) : CommandElabM Unit := do
  let engSrc := engPreamble ++ "\n" ++ engBody
  let (engTrees, engMsgs) ← liftIO <| elabWithEnv env engSrc s!"{label}_eng.lean"
  if engMsgs.hasErrors then
    let errs := String.intercalate "\n  " (← liftIO <| engMsgs.toList.filter (·.severity == .error) |>.mapM (·.toString))
    throwError "[{label}] English source failed to elaborate:\n  {errs}"
  let doc ← liftIO <| Distill.inspectTrees engTrees
  if doc.declarations.isEmpty then
    throwError "[{label}] inspectTrees returned 0 declarations"
  let leanView := buildGeneratedLeanView leanPreamble doc
  let leanViewRenamed := leanView.replace "@[distill_name " "-- @[distill_name "
  let (_, leanMsgs) ← liftIO <| elabWithEnv env leanViewRenamed s!"{label}_lean.lean"
  if leanMsgs.hasErrors then
    let errs := String.intercalate "\n  " (← liftIO <| leanMsgs.toList.filter (·.severity == .error) |>.mapM (·.toString))
    throwError "[{label}] Generated Lean view FAILED to compile!\n--- Generated Lean ---\n{leanViewRenamed}\n--- Errors ---\n  {errs}"
  if (leanViewRenamed.splitOn "sorry").length > 1 then
    throwError "[{label}] Generated Lean view contains `sorry`!\n{leanViewRenamed}"
  IO.println s!"  [PASS] {label} ({doc.declarations.size} decl(s), Lean view compiled cleanly)"

#eval show CommandElabM Unit from do
  let env ← getEnv
  let engPre := "open Distill Distill.English"
  let leanPre := "open Distill"

  -- 1. Subset property of intersection (with definitional suffices)
  assertRecordedLeanCompiles env "subset_inter" engPre leanPre (
    "distill theorem recorded subset inter\n" ++
    "  Let A, B, and C be sets.\n" ++
    "  Suppose that C ⊆ A and C ⊆ B.\n" ++
    "  Then C ⊆ A ∩ B.\n" ++
    "proof\n" ++
    "  By the definition of subset, it suffices to show that if x ∈ C, x ∈ A ∩ B.\n" ++
    "  Let x ∈ C.\n" ++
    "  Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.\n" ++
    "  Similarly, because C ⊆ B and x ∈ C, we have that x ∈ B by the definition of subset.\n" ++
    "  Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection.\n")

  -- 2. Union monotonicity (2-set case split)
  assertRecordedLeanCompiles env "union_monotonicity" engPre leanPre (
    "distill theorem recorded union mono\n" ++
    "  Let A, B, and C be sets.\n" ++
    "  Suppose that A ⊆ B.\n" ++
    "  Then A ∪ C ⊆ B ∪ C.\n" ++
    "proof\n" ++
    "  Let x ∈ A ∪ C.\n" ++
    "  If x ∈ A, then x ∈ B by the definition of subset, so x ∈ B ∪ C by the definition of union.\n" ++
    "  Otherwise, x ∈ C, so x ∈ B ∪ C by the definition of union.\n")

  -- 3. Union monotonicity (4-set case split)
  assertRecordedLeanCompiles env "union_monotonicity_4" engPre leanPre (
    "distill theorem recorded union mono four\n" ++
    "  Let A, B, C, and D be sets.\n" ++
    "  Suppose that A ⊆ C and B ⊆ D.\n" ++
    "  Then A ∪ B ⊆ C ∪ D.\n" ++
    "proof\n" ++
    "  Let x ∈ A ∪ B.\n" ++
    "  If x ∈ A, then x ∈ C by the definition of subset, so x ∈ C ∪ D by the definition of union.\n" ++
    "  Otherwise, x ∈ B, so x ∈ D by the definition of subset, so x ∈ C ∪ D by the definition of union.\n")

  -- 4. Union commutativity (extensionality + two inclusions + case splits)
  assertRecordedLeanCompiles env "union_commutativity" engPre leanPre (
    "distill theorem recorded union comm\n" ++
    "  Let A and B be sets.\n" ++
    "  Then A ∪ B = B ∪ A.\n" ++
    "proof\n" ++
    "  We show both inclusions.\n" ++
    "  First, let x ∈ A ∪ B.\n" ++
    "  If x ∈ A, then x ∈ B ∪ A by the definition of union.\n" ++
    "  Otherwise, x ∈ B, so x ∈ B ∪ A by the definition of union.\n" ++
    "  Conversely, let x ∈ B ∪ A.\n" ++
    "  If x ∈ B, then x ∈ A ∪ B by the definition of union.\n" ++
    "  Otherwise, x ∈ A, so x ∈ A ∪ B by the definition of union.\n")

  -- 5. Existential witness elimination & introduction
  assertRecordedLeanCompiles env "existential_projection" engPre leanPre (
    "theorem recorded_ex_proj {α : Type} {P Q : α → Prop} (h : ∃ x, P x ∧ Q x) : ∃ x, Q x := by\n" ++
    "  Choose x such that P x ∧ Q x.\n" ++
    "  Because P x ∧ Q x, we have that Q x.\n" ++
    "  Therefore, there exists x such that Q x.\n")

  -- 6. Existential assumption unpacking
  assertRecordedLeanCompiles env "existential_assume" engPre leanPre (
    "theorem recorded_ex_assume {α : Type} {P Q : α → Prop} : (∃ x, P x ∧ Q x) → (∃ x, P x) := by\n" ++
    "  Suppose that there exists x such that P x ∧ Q x.\n" ++
    "  Because P x ∧ Q x, we have that P x.\n" ++
    "  Therefore, there exists x such that P x.\n")

  -- 7. Proof by contradiction
  assertRecordedLeanCompiles env "contradiction_empty" engPre leanPre (
    "theorem recorded_contra_empty {α : Type} {A : Set α} (h : A ⊆ ∅) (x : α) : ¬(x ∈ A) := by\n" ++
    "  Suppose for contradiction that x ∈ A.\n" ++
    "  Because A ⊆ ∅ and x ∈ A, we have that x ∈ ∅ by the definition of subset.\n" ++
    "  This is a contradiction.\n")

  -- 8. Set difference
  assertRecordedLeanCompiles env "set_difference" engPre leanPre (
    "distill theorem recorded sdiff sub\n" ++
    "  Let A and B be sets.\n" ++
    "  Then A \\ B ⊆ A.\n" ++
    "proof\n" ++
    "  Let x ∈ A \\ B.\n" ++
    "  Therefore, x ∈ A by the definition of set difference.\n")

  -- 9. Function extensionality
  assertRecordedLeanCompiles env "funext_id" (engPre ++ "\nattribute [distill_ext] funext") leanPre (
    "theorem recorded_funext {α β : Type} (f : α → β) : (fun x => f x) = f := by\n" ++
    "  Let x.\n" ++
    "  Therefore, f x = f x.\n")

  -- 10. Two-section extensionality proof (Group 7: goal splitting + indented sections -> 2 Lean · blocks)
  assertRecordedLeanCompiles env "two_section_extensionality" engPre leanPre (
    "distill theorem recorded two part ext\n" ++
    "  Let A and B be sets.\n" ++
    "  Then A ∩ B = B ∩ A.\n" ++
    "proof\n" ++
    "  By set extensionality, it suffices to show that A ∩ B ⊆ B ∩ A and B ∩ A ⊆ A ∩ B.\n" ++
    "  First, we show that A ∩ B ⊆ B ∩ A.\n" ++
    "    Let x ∈ A ∩ B.\n" ++
    "    Then x ∈ A and x ∈ B by the definition of intersection.\n" ++
    "    Hence x ∈ B ∩ A by the definition of intersection.\n" ++
    "  We also show that B ∩ A ⊆ A ∩ B.\n" ++
    "    Let x ∈ B ∩ A.\n" ++
    "    Then x ∈ B and x ∈ A by the definition of intersection.\n" ++
    "    Hence x ∈ A ∩ B by the definition of intersection.\n")

  -- 11. Explicit Remark: inside proof is commentary (not a proof step); unparseable text inside proof is still an error
  assertRecordedLeanCompiles env "remark_inside_proof" engPre leanPre (
    "distill theorem recorded remark demo\n" ++
    "  Let A and B be sets.\n" ++
    "  Then A ∩ B ⊆ A.\n" ++
    "proof\n" ++
    "  Remark: we unfold intersection and keep the left conjunct.\n" ++
    "  Let x ∈ A ∩ B.\n" ++
    "  Therefore, x ∈ A by the definition of intersection.\n")
  let (_, badMsgs) ← liftIO <| elabWithEnv env (engPre ++ "\n" ++
    "distill theorem bad_prose_in_proof\n  Let A be a set.\n  Then A ⊆ A.\nproof\n  this is unparseable random commentary without Remark prefix\n  Let x ∈ A.\n  Then x ∈ A.\n") "bad_prose_in_proof.lean"
  if !badMsgs.hasErrors then
    throwError "[bad_prose_in_proof] Expected error for unparseable text inside proof without Remark:"
  IO.println "  [PASS] unparseable_in_proof_rejected (errors as required)"

  -- 12. Pass 1 regression: Take k = t. (existential witness) + `or`/`implies` in distill theorem titles
  assertRecordedLeanCompiles env "take_witness_and_title_keywords" engPre leanPre (
    "distill theorem zero is even or implies self\n" ++
    "  Let x : Prop.\n" ++
    "  Suppose that x.\n" ++
    "  Then ∃ p : Prop, p.\n" ++
    "proof\n" ++
    "  Take p = x.\n" ++
    "  Then x.\n")

  -- 13. Pass 3 regression: chained unfolds (one -> add), local eq rw closer (RHS congruence), Choose unfold detail, single-paren exprToLatex
  let p3Pre := "open Distill Distill.English\n"
  let p3Defs := "distill inductive N3 where\n  | zero\n  | succ (n : N3)\n" ++
    "distill def one3 : N3 := N3.succ N3.zero\n" ++
    "distill def add3 : N3 → N3 → N3\n  | a, N3.zero => a\n  | a, N3.succ b => N3.succ (add3 a b)\n  notation \"⊞\" with precedence 65\n" ++
    "distill def even3 (n : N3) : Prop :=\n  ∃ k : N3, n = k ⊞ k\n" ++
    "distill def odd3 (n : N3) : Prop :=\n  ∃ k : N3, n = (k ⊞ k) ⊞ one3\n"
  assertRecordedLeanCompiles env "pass3_chained_unfold_and_rhs_congr" (p3Pre ++ p3Defs) p3Pre (
    "distill theorem succ even3 is odd3\n" ++
    "  Let n : N3.\n" ++
    "  Suppose that even3 n.\n" ++
    "  Then odd3 (N3.succ n).\n" ++
    "proof\n" ++
    "  Choose k such that n = k ⊞ k.\n" ++
    "  Take m = k.\n" ++
    "  Then N3.succ n = (k ⊞ k) ⊞ one3.\n" ++
    "distill theorem rhs congr3\n" ++
    "  Let a : N3.\n" ++
    "  Let b : N3.\n" ++
    "  Let c : N3.\n" ++
    "  Suppose that b = c.\n" ++
    "  Then a ⊞ b = a ⊞ c.\n" ++
    "proof\n" ++
    "  Then a ⊞ b = a ⊞ c.\n")

  IO.println "RECORDED LEAN REGRESSION SUITE PASSED: all 13 English proofs + remark/error/witness/pass3 checks passed!"

end Distill.Tests.RecordedLeanSuite
