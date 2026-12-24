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

-- Facts that are known can be left out, and a calculation explains itself.
#guard_msgs in
example (h : A ⊆ B) (hx : x ∈ A) : x ∈ B := by
  Therefore, x ∈ B.

#guard_msgs in
example (h : x < y) : 2 * x + 1 < 2 * y := by
  Since x < y, 2 * x + 1 < 2 * y.

-- What is more than one idea is not left to the reader.
/-- warning: This leaves to the reader why '2 ∣ n ^ 3 - n'. Say it in more detail -/
#guard_msgs in
example (n k : Int) (h : n = 2 * k) : 2 ∣ n ^ 3 - n := by
  Then 2 ∣ n ^ 3 - n.

set_option distill.stepSize "small"

-- What the last two sentences said is still in mind.
#guard_msgs in
example (h : A ⊆ B) : A ∩ A ⊆ B := by
  Let x ∈ A ∩ A.
  Then x ∈ A.
  Therefore, x ∈ B since A ⊆ B.

-- What was said before that has to be named.
/-- warning: This step uses that 'A ⊆ B', which was said further above. It could say:
  Since A ⊆ B and z ∈ A, we have that z ∈ B by the definition of subset. -/
#guard_msgs in
example (h : A ⊆ B) (C : Set Nat) (k : C ⊆ A) : C ⊆ B := by
  Let z ∈ C.
  Since C ⊆ A, z ∈ A.
  Then z ∈ A or z ∈ C.
  Therefore, z ∈ B.

-- An equation with a variable is the value to put in its place.
#guard_msgs in
example (a b c : Int) (h : a = 2 * c) (k : b = 2) : a * b = 4 * c := by
  Then 0 = 0.
  Then 1 = 1.
  Then 2 = 2.
  Then a * b = 2 * c * 2 = 4 * c.

set_option distill.stepSize "tiny"

/-- error: distill.stepSize is "tiny", but it can only be "small", "medium" or "large" -/
#guard_msgs in
example (h : A ⊆ B) (hx : x ∈ A) : x ∈ B := by
  Therefore, x ∈ B.

end Distill.Tests.StepSize
