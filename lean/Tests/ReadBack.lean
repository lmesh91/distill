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

-- `∧` and `∨` are not relations, so this is one claim.
example (P Q R : Prop) (h : P) (k : Q) : P ∧ Q ∨ P ∧ R := by
  Then P ∧ Q.
  Hence P ∧ Q ∨ P ∧ R.

/-- error: it does not follow by arithmetic from the facts given here that 'b = c'. Say which facts it needs with "since", or add a step before it. -/
#guard_msgs(error, drop warning) in
example (a b c : Nat) (h : a = b) : a = c := by
  We have a = b (since a = b) = c (by arithmetic).

/-! ## What is left to show -/

example (P : Nat → Prop) (a b : Nat) (h : a = b) (k : P b) : P a := by
  Since a = b, it suffices to show that P b.
  Therefore, P b.

example (P : Prop) (x y : Nat) (h : x < y) (k : P) : x < y ∧ P := by
  By simplification, since x < y, it suffices to show that P.
  Therefore, P.

example (P Q R : Prop) (h : P) (k : Q) (l : R) : P ∧ Q ∧ R := by
  It suffices to show that P and Q and R.
  Since P and Q and R, P and Q and R.

example (P Q : Prop) (h : P) (k : P → Q) : P ∧ Q := by
  It suffices to show that P and Q.
  Then P.
  Then Q.

example (α : Type) (A B : Set α) (h : A ⊆ B) (k : B ⊆ A) : A = B := by
  By extensionality, it suffices to show that A ⊆ B and B ⊆ A.
  Therefore, A ⊆ B and B ⊆ A.

/-! ## Theorems among the facts -/

axiom Good : Nat → Prop
axiom Fine : Nat → Prop
axiom good_iff (n m : Nat) : Good (n + m) ↔ Fine n ∧ Fine m

#guard_msgs in
example (x y : Nat) (h : Good (x + y)) : Fine x := by
  Since Good (x + y) ↔ Fine x ∧ Fine y and Good (x + y), Fine x.

#guard_msgs in
example (x y : Nat) (h : Fine x) (k : Fine y) : Good (x + y) := by
  Since Good (x + y) ↔ Fine x ∧ Fine y and Fine x and Fine y, Good (x + y).

#guard_msgs in
example (n m : Nat) (h : n < m) : n + 1 ≤ m := by
  Since n + 1 ≤ m ↔ n < m and n < m, n + 1 ≤ m.

/-- warning: This gives as a reason that 'n = n', but that is not needed to see that 'n < m'. -/
#guard_msgs in
example (n m : Nat) (h : n < m) : n < m := by
  Since n = n and n < m, n < m.

/-! ## Contradictions -/

#guard_msgs in
example (n : Nat) (h : n < 3) (k : 3 < n) : False := by
  This is a contradiction by arithmetic.

#guard_msgs in
example (n : Nat) (h : n < 3) (k : 3 < n) : False := by
  This contradicts the fact that n < 3 by arithmetic.

example (n : Nat) (h : n < 3) (k : 3 < n) : False := by
  Since n < 3 and 3 < n, we have a contradiction by arithmetic.

/-! ## Elements of a type -/

class Grp (G : Type u) extends Mul G where
  one : G
  mul_one : ∀ a : G, a * one = a

distill noun Grp "group"
attribute [distill_name mul one] Grp.mul_one

distill theorem grp one
  Let G be a group.
  Let a be an element of G.
  Then a * Grp.one = a.
proof
  Then a * Grp.one = a by mul one.

distill theorem grp three
  Let G be a group.
  Let a, b ∈ G.
  If a = b, then b = a.
proof
  Suppose that a = b.
  Then b = a.

distill theorem grp four
  Let G be a group. For every element a of G, a * Grp.one = a.
proof
  Let a be an element of G.
  Then a * Grp.one = a by mul one.

/-! ## Values that show that something exists -/

@[distill_name image] def Img {α β : Type} (f : α → β) (A : Set α) : Set β := { y | ∃ x, x ∈ A ∧ f x = y }

example (α β : Type) (f : α → β) (B : Set α) (x : α) (h : x ∈ B) : f x ∈ Img f B := by
  Since x ∈ B, f x ∈ Img f B by the definition of image.

example : ∃ n : Nat, n = 2 ∧ n * n = 4 := by
  Take n = 2.
  Then n * n = 4 by computation.

example (P : Nat → Prop) (h : P 2) : ∃ n : Nat, n = 2 ∧ P n := by
  Take n = 2.
  Then P n.

-- What `n` is need not be shown, but can be said.
#guard_msgs in
example (A : Set Nat) (h : 2 ∈ A) : ∃ n, n ∈ A ∧ n = 2 := by
  Take n = 2.
  We show that 2 ∈ A and 2 = 2.
  We have that 2 = 2.
  Therefore, 2 ∈ A and 2 = 2.

example : ∃ n : Nat, n = 2 ∧ 0 < n := by
  We claim that n = 2 works.

/-! ## Names -/

distill theorem same'
  1 = 1.
proof
  Then 1 = 1.

distill theorem Cantor's little theorem''
  1 = 1.
proof
  Then 1 = 1.

example : 1 = 1 := same'
example : 1 = 1 := cantors_little_theorem''

end Distill.Tests.ReadBack

/-! Assumptions that share their words are as many as the objects, as when each is said by itself. -/

section
open Distill Distill.English

distill theorem injective functions
  Let f and g be functions from Int to Int.
  Suppose that f and g are injective.
  Then g ∘ f is injective.
proof
  Proof omitted.

example : ∀ f g : Int → Int, Function.Injective f → Function.Injective g → Function.Injective (g ∘ f) :=
  @injective_functions

distill theorem three positive numbers
  Let x, y, and z be integers.
  Suppose that x, y, and z are positive.
  Then x + y + z is positive.
proof
  Proof omitted.

example : ∀ x y z : Int, 0 < x → 0 < y → 0 < z → 0 < x + y + z := @three_positive_numbers

/- What is said of two objects together is one assumption, and so is a choice. -/
distill theorem equal or positive
  Let x and y be integers.
  Suppose that x and y are equal, and that x or y is positive.
  Then x is positive.
proof
  Proof omitted.

example : ∀ x y : Int, x = y → 0 < x ∨ 0 < y → 0 < x := @equal_or_positive
end
