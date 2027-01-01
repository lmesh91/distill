import Distill

/-!
# Indented proofs

A step with steps indented under it is proved by them: a goal (`We show that P.`), a claim
(`We have that P.`) or a case. The line above can end with "." or ":".
-/

open Distill Distill.Set Distill.English

/-! ## A claim with several parts, shown one at a time -/

#guard_msgs in
distill theorem parts of a claim
  Let A, B, and C be sets.
  Suppose that C ⊆ A and C ⊆ B.
  Then C ⊆ A ∩ B.
proof
  Let x ∈ C.
  We show that x ∈ A and x ∈ B.
    Since C ⊆ A and x ∈ C, x ∈ A.
    Since C ⊆ B and x ∈ C, x ∈ B.
  Since x ∈ A and x ∈ B, x ∈ A ∩ B.

/-- warning: This part is not finished: it is left to show that 'x ∈ A' and 'x ∈ B'. -/
#guard_msgs in
distill theorem a part is missing
  Let A, B, and C be sets.
  Suppose that C ⊆ A and C ⊆ B.
  Then C ⊆ A ∩ B.
proof
  Let x ∈ C.
  We show that x ∈ A and x ∈ B.
    Since C ⊆ A and x ∈ C, x ∈ A.
  Since x ∈ A and x ∈ B, x ∈ A ∩ B.

/-! ## Claims with a proof under them -/

#guard_msgs in
distill theorem claims with proofs
  Let A, B, and C be sets.
  Suppose that A ⊆ B and B ⊆ C.
  Then A ⊆ C.
proof
  Let x ∈ A.
  We have that x ∈ B:
    Since A ⊆ B and x ∈ A, x ∈ B.
  Then x ∈ C.
    exact hBC x hxB

/-- warning: This part is not finished: it is left to show that 'x ∈ C'. -/
#guard_msgs in
distill theorem a claim that is not proved
  Let A, B, and C be sets.
  Suppose that A ⊆ B.
  Then A ⊆ C.
proof
  Let x ∈ A.
  We have that x ∈ C.
    Since A ⊆ B and x ∈ A, x ∈ B.

/--
error: This line is indented as if it proved the step above, which already says why it holds. Align it with the other steps, or leave out the reason above.
-/
#guard_msgs in
distill theorem a reason and a proof
  Let A and B be sets.
  Suppose that A ⊆ B.
  Then A ⊆ B.
proof
  Let x ∈ A.
  Since A ⊆ B and x ∈ A, x ∈ B.
    Remark: this is not the proof of anything.

/-! ## Lines that end with ":" -/

#guard_msgs in
distill theorem cases with colons
  Let P be a proposition.
  Then P ∨ ¬P.
proof
  Case P:
    Since P, P ∨ ¬P.
  Case ¬P:
    We show that P ∨ ¬P:
      Since ¬P, P ∨ ¬P.

-- A helper claim whose proof goes on in the same sentence is still one sentence.
#guard_msgs in
distill theorem one sentence over two lines
  Let A and B be sets.
  Then A ∩ B ⊆ B ∩ A.
proof
  Observe that for any sets X and Y, X ∩ Y ⊆ Y ∩ X :
    let x ∈ X ∩ Y; then x ∈ X and x ∈ Y, so x ∈ Y ∩ X.
  Applying this inclusion to (A, B) gives A ∩ B ⊆ B ∩ A.

/-! ## The Lean of a section -/

namespace Distill.Tests.IndentedProofs

open Lean Elab Command Distill.Core

/-- The steps of the one theorem in `lines`. -/
private def stepsOf (lines : List String) : CommandElabM (Array InteractiveStep) := do
  let src := String.intercalate "\n" ("open Distill Distill.English" :: lines)
  let state := { Command.mkState (← getEnv) {} (Elab.async.set {} true) with infoState := { enabled := true } }
  let s ← IO.processCommands (Parser.mkInputContext src "indented.lean") {} state
  let trees := s.commandState.infoState.trees.toArray
  let inspection ← Distill.inspectTreesWithMessages trees s.commandState.messages
  return (inspection.declarations.flatMap (·.steps))

private def header : List String :=
  ["distill theorem a section", "  Let A, B, and C be sets.", "  Suppose that C ⊆ A and C ⊆ B.",
   "  Then C ⊆ A ∩ B.", "proof", "  Let x ∈ C."]

-- What is around the steps comes separately, so that Code view can show the steps one at a time.
run_cmd do
  let steps ← stepsOf (header ++ ["  We show that x ∈ A and x ∈ B.",
    "    Since C ⊆ A and x ∈ C, x ∈ A.", "    hav"])
  let some step := steps[1]? | throwError "no section"
  let frame : SectionFrame :=
    { opener := #["have h1 : x ∈ A ∧ x ∈ B := by"], bullet := false, closer := #["  sorry", "exact h1"] }
  unless step.leanFrame? == some frame do throwError "wrong frame: {repr step.leanFrame?}"
  unless step.children.any (·.leanSource?.isSome) do throwError "the steps have no Lean"

run_cmd do
  let steps ← stepsOf (header ++ ["  Case x ∈ A:", "    exact foo"])
  let some step := steps[1]? | throwError "no case"
  let some frame := step.leanFrame? | throwError "no frame"
  unless frame.bullet && frame.opener == #["by_cases hxA : x ∈ A"] do
    throwError "wrong frame: {repr frame}"

end Distill.Tests.IndentedProofs
