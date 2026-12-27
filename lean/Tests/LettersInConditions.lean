import Distill.Course

/-!
# Letters in what a sentence assumes

"If x ∈ A implies x ∈ B, then A ⊆ B" is about every `x` in its condition. The smallest implication that has all of the letter is about all of them. With
two letters, one of them may stay the same, and then another theorem would be proved than the one that a reader sees. So the author has to say it.
-/

open Distill Distill.Set Distill.English

namespace Distill.Tests.LettersInConditions

variable {α : Type} (A B : Set α) (S : Set Int)

set_option linter.unusedVariables false

distill theorem subset
  Let A and B be sets. If x ∈ A implies x ∈ B, then A ⊆ B.
proof
  Proof omitted.

example : (∀ x, x ∈ A → x ∈ B) → A ⊆ B := subset

distill theorem parentheses
  Let A and B be sets. If (x ∈ A implies x ∈ B) implies A = B, then B ⊆ A.
proof
  Proof omitted.

example : ((∀ x, x ∈ A → x ∈ B) → A = B) → B ⊆ A := parentheses

distill theorem supposed
  Let S be a set of integers. Suppose (n ∈ S implies n > 0) implies 1 ∈ S. Then S = S.
proof
  Proof omitted.

example : ((∀ n, n ∈ S → n > 0) → 1 ∈ S) → S = S := supposed S

distill theorem zero
  Let f : ℤ → ℤ be a function. If f(x) = 0 implies x = 0, then f(1) ≠ 0.
proof
  Proof omitted.

example (f : Int → Int) : (∀ x, f x = 0 → x = 0) → f 1 ≠ 0 := zero f

distill theorem said for all
  Let R be a relation on ℤ. If for all x and y, x R y implies y R x, then R is symmetric.
proof
  Proof omitted.

example (R : Int → Int → Prop) : (∀ x y, R x y → R y x) → Symmetric R := said_for_all R

/-- What the claim is about is the same in the condition. -/
distill theorem shared
  Let A and B be sets. If x ∈ A implies x ∈ B, then x ∈ B.
proof
  Proof omitted.

example (x : α) : (x ∈ A → x ∈ B) → x ∈ B := shared x

/-- "We show both directions" is about one of the `x`. -/
distill theorem directions
  Let A and B be sets. Then x ∈ A ∩ B if and only if x ∈ B ∩ A.
proof
  We show both directions.
  · Suppose x ∈ A ∩ B. Then x ∈ B ∩ A.
  · Suppose x ∈ B ∩ A. Then x ∈ A ∩ B.

/-- Only one side has `k`, so there is one of it: with S = {0} and k = 0, `1 ∈ S` would not follow from every `k`. -/
distill theorem one side
  Let S be a set of integers. Suppose 0 ∈ S implies k ∈ S. Then S = S.
proof
  Proof omitted.

example (k : Int) : (0 ∈ S → k ∈ S) → S = S := one_side S

/-- It does not matter how the assumption says what `k` is. -/
distill theorem one side with a noun
  Let S be a set of integers. If k is an even integer implies 1 ∈ S, then S = S.
proof
  Proof omitted.

example (k : Int) : (Even k → 1 ∈ S) → S = S := one_side_with_a_noun S k

/-- Both sides of "if and only if" are assumed for the other one. -/
distill theorem in an equivalence
  Let A and B be sets. Then A ⊆ B if and only if (x ∈ A implies x ∈ B).
proof
  Proof omitted.

example : A ⊆ B ↔ ∀ x, x ∈ A → x ∈ B := in_an_equivalence

/-- "For every m > 0" is what both directions are about, too. -/
distill theorem directions with a condition
  Let n be an integer. Then for every integer m > 0, m = n if and only if n = m.
proof
  We show both directions.
  · Suppose m = n. Then n = m.
  · Suppose n = m. Then m = n.

/-! ## One of two letters may stay the same -/

/-- error: nothing above says what 'P' is -/
#guard_msgs in
distill theorem proposition
  Let A and B be sets. If x ∈ A implies x ∈ B and P, then A = ∅.
proof
  Proof omitted.

/-- error: is this about every 'n' and every 'k', or does one of them stay the same? Say it, as in 'for all n and k, …', or introduce the one that stays the same before. -/
#guard_msgs in
distill theorem below
  Let S be a set of integers. If n ∈ S implies n > k, then S = ∅.
proof
  Proof omitted.

/-- error: is this about every 'n' and every 'k', or does one of them stay the same? Say it, as in 'for all n and k, …', or introduce the one that stays the same before. -/
#guard_msgs in
distill theorem whenever below
  Let S be a set of integers. If n > k whenever n ∈ S, then S = ∅.
proof
  Proof omitted.

/-- error: is this about every 'n' and every 'k', or does one of them stay the same? Say it, as in 'for all n and k, …', or introduce the one that stays the same before. -/
#guard_msgs in
distill theorem supposed below
  Let S be a set of integers. Suppose that n ∈ S if and only if n > k. Then S = ∅.
proof
  Proof omitted.

/-- error: is this about every 'x' and every 'y', or does one of them stay the same? Say it, as in 'for all x and y, …', or introduce the one that stays the same before. -/
#guard_msgs in
distill theorem relation
  Let R be a relation on ℤ. If x R y implies y R x, then R is symmetric.
proof
  Proof omitted.

/-- `k` has been introduced, so it stays the same. -/
distill theorem introduced
  Let S be a set of integers and let k be an integer. If n ∈ S implies n > k, then k ∉ S.
proof
  Proof omitted.

example (k : Int) : (∀ n, n ∈ S → n > k) → k ∉ S := introduced S k

end Distill.Tests.LettersInConditions
