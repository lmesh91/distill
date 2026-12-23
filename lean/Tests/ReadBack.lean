import Distill

/-!
# Proofs in the words that Distill writes

Lean's proofs are put in English by `Move.say`. Here are proofs in those words, which have to check, and
mistakes in them, which have to be reported where they are.
-/

namespace Distill.Tests.ReadBack

open Distill Distill.Core Distill.English

set_option linter.unusedVariables false

/-! ## Calculations -/

example (a b c : Nat) (h : a = b) : a * c = c * b := by
  We have a * c = b * c (since a = b) = c * b (by commutativity of multiplication).

example (a b c : Nat) (h : a ≤ b) (k : b < c) : a < c + 1 := by
  Then a ≤ b (by assumption) < c (by assumption) = c + 0 (by arithmetic).
  Therefore, a < c + 1 by arithmetic.

example (P Q R : Prop) (h : P ↔ Q) (k : Q ↔ R) : P ↔ R := by
  We have P ↔ Q (since P ↔ Q) ↔ R (since Q ↔ R).

example (α : Type) (A B C : Set α) (h : A ⊆ B) (k : B = C) : A ⊆ C := by
  We have A ⊆ B (by assumption) = C (by assumption).

example (P : Nat → Prop) (a b c : Nat) (h : a = b) (k : b = c) (l : P c) : P a := by
  Since a = b and b = c, a = b = c.
  Therefore, P a.

example (a b c : Nat) (h : a = b) (k : b ≤ c) : a ≤ c := by
  We have a = b (by assumption) ≤ c (by arithmetic, since b ≤ c).

-- `∈` and `⊆` are not transitive, so these are two claims.
example (α : Type) (A B : Set α) (x : α) (h : x ∈ A) (k : A ⊆ B) : x ∈ B := by
  We have x ∈ A ⊆ B.
  Therefore, x ∈ B.

/-- error: 'b = c' does not follow by arithmetic from the facts given here. Say which facts it needs with "since", or add a step before it. -/
#guard_msgs(error, drop warning) in
example (a b c : Nat) (h : a = b) : a = c := by
  We have a = b (since a = b) = c (by arithmetic).

end Distill.Tests.ReadBack
