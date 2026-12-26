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
/-- error: 'is surely not the case, …' cannot be read here, after 'It'. Sentences that can be read: `It suffices to show that P.` -/
#guard_msgs in
example (A B : Set α) (h : A ⊆ B) (x : α) (hx : x ∈ A) : x ∈ B := by
  It is surely not the case, I think, that x ∈ B.

-- `5 5` can be read, but makes no sense.
/-- error: 'Banana 5 5' cannot be read here. Sentences that can be read: `Since P, Q.` | `Therefore, P.` | `We show that P.` -/
#guard_msgs in
example (A B : Set α) (h : A ⊆ B) (x : α) (hx : x ∈ A) : x ∈ B := by
  Banana 5 5.

-- What is suggested says something here.
/-- error: This sentence cannot be read. Did you mean this?
  So A is a subset of B. -/
#guard_msgs in
example (A B : Set α) (h : A ⊆ B) : A ⊆ B := by
  So A is obviously a subset of B.

/-- error: 'is obviously an even number' cannot be read here, after 'So the sum'. Sentences that can be read: `Since P, Q.` | `Therefore, P.` | `We show that P.` -/
#guard_msgs in
example (A B : Set α) (h : A ⊆ B) : A ⊆ B := by
  So A ⊆ B.
  So the sum is obviously an even number.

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
