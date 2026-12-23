import Distill

/-!
Sentences that cannot be read, and what is suggested instead. Only sentences that can be read are
suggested, and never one that leaves out a "not".
-/

namespace Distill.Tests.Suggestions

open Distill.Set Distill.English

/-- error: This sentence cannot be read. Did you mean this?
  Since A ⊆ B and x ∈ A, x ∈ B. -/
#guard_msgs in
example (A B : Set α) (h : A ⊆ B) (x : α) (hx : x ∈ A) : x ∈ B := by
  Sinse A ⊆ B and x ∈ A, x ∈ B.

/-- error: This sentence cannot be read. Did you mean this?
  Therefore, x ∈ B.
  Suppose that x ∈ B. -/
#guard_msgs in
example (A B : Set α) (h : A ⊆ B) (x : α) (hx : x ∈ A) : x ∈ B := by
  It is thus established that x ∈ B.

-- The claim would be the opposite without "not".
/-- error: parse error near 'is surely not'; closest supported forms: `This is a contradiction.` | `Since P, Q (by ...).` | `Thus P (by ...).` -/
#guard_msgs in
example (A B : Set α) (h : A ⊆ B) (x : α) (hx : x ∈ A) : x ∈ B := by
  It is surely not the case, I think, that x ∈ B.

-- `5 5` can be read, but makes no sense.
/-- error: parse error near 'Banana 5 5'; closest supported forms: `Applying <theorem> gives P.` | `Because P, we have that Q (by ...).` | `Take x = a.` -/
#guard_msgs in
example (A B : Set α) (h : A ⊆ B) (x : α) (hx : x ∈ A) : x ∈ B := by
  Banana 5 5.

/-! A noun that nobody knows is an error wherever it is. Lean must not take the sentence for a remark about types. -/

/-- error: 'blorp' is not a kind of object that is known here -/
#guard_msgs in
example (n : Nat) (h : 2 < n) : 1 < n := by
  We have that n is a blorp.
  Therefore, 1 < n.

/-- error: 'blorp of' is not a kind of object that is known here -/
#guard_msgs in
example (A B : Set α) (h : A ⊆ B) (x : α) (hx : x ∈ A) : x ∈ B := by
  Since A is a blorp of B, x ∈ B.

/-- error: 'blorp' is not a kind of object that is known here -/
#guard_msgs in
example (n : Nat) (h : 2 < n) : 1 < n := by
  Therefore, n is a blorp.

end Distill.Tests.Suggestions
