import Distill

/-!
How much a step may leave unsaid. A smaller step size never changes what is proved: it only points out
steps that use more than they say, and offers a sentence that says it.
-/

namespace Distill.Tests.StepSize

open Distill.Set Distill.English

variable (A B : Set Nat) (x y : Nat)

-- By default, what a step leaves unsaid is only a detail.
#guard_msgs in
example (h : A ⊆ B) (hx : x ∈ A) : x ∈ B := by
  Therefore, x ∈ B.

set_option distill.stepSize "medium"

-- Facts that are known can be left out.
#guard_msgs in
example (h : A ⊆ B) (hx : x ∈ A) : x ∈ B := by
  Therefore, x ∈ B.

/-- warning: This step uses arithmetic. It could say:
  Since x < y, we have that 2 * x + 1 < 2 * y by arithmetic. -/
#guard_msgs in
example (h : x < y) : 2 * x + 1 < 2 * y := by
  Since x < y, 2 * x + 1 < 2 * y.

#guard_msgs in
example (h : x < y) : 2 * x + 1 < 2 * y := by
  Since x < y, 2 * x + 1 < 2 * y by arithmetic.

set_option distill.stepSize "small"

/-- warning: This step uses facts that it does not name. It could say:
  Since A ⊆ B and x ∈ A, we have that x ∈ B by the definition of subset. -/
#guard_msgs in
example (h : A ⊆ B) (hx : x ∈ A) : x ∈ B := by
  Therefore, x ∈ B.

#guard_msgs in
example (h : A ⊆ B) (hx : x ∈ A) : x ∈ B := by
  Since A ⊆ B and x ∈ A, x ∈ B.

set_option distill.stepSize "tiny"

/-- error: distill.stepSize is "tiny", but it can only be "small", "medium" or "large" -/
#guard_msgs in
example (h : A ⊆ B) (hx : x ∈ A) : x ∈ B := by
  Therefore, x ∈ B.

end Distill.Tests.StepSize
