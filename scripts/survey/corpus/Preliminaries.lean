import Distill.Course

/-!
# The definitions that the corpus talks about

What a course would have defined before its first proof. They are given names in the same way as in
any library that uses Distill.
-/

open Distill Distill.English

/-! Most of it is in `Distill.Course`. -/

notation "ℕ" => Nat
notation "ℤ" => Int
notation "ℚ" => Rat

/-- There is a bijection from `α` to `β`. -/
@[distill_name same cardinality] def SameSize (α β : Type) : Prop := ∃ f : α → β, Bijective f

/-! ## Analysis, with rational numbers -/

@[distill_name upper bound] def UpperBound (S : Set Rat) (b : Rat) : Prop := ∀ x, x ∈ S → x ≤ b
@[distill_name bounded above] def BoundedAbove (S : Set Rat) : Prop := ∃ b, UpperBound S b
@[distill_name converges to] def ConvergesTo (a : Nat → Rat) (L : Rat) : Prop :=
  ∀ ε, 0 < ε → ∃ N, ∀ n, N ≤ n → -ε < a n - L ∧ a n - L < ε
@[distill_name increasing] def Increasing (f : Rat → Rat) : Prop := ∀ x y, x < y → f x < f y

/-! ## Groups -/

@[distill_name group] class Group (G : Type) extends Mul G, One G, Inv G where
  mul_assoc (a b c : G) : a * b * c = a * (b * c)
  one_mul (a : G) : 1 * a = a
  mul_one (a : G) : a * 1 = a
  inv_mul (a : G) : a⁻¹ * a = 1
  mul_inv (a : G) : a * a⁻¹ = 1
@[distill_name abelian] def Abelian (G : Type) [Group G] : Prop := ∀ a b : G, a * b = b * a
@[distill_name subgroup] structure Subgroup [Group G] (H : Set G) : Prop where
  one_mem : 1 ∈ H
  mul_mem : ∀ a b, a ∈ H → b ∈ H → a * b ∈ H
  inv_mem : ∀ a, a ∈ H → a⁻¹ ∈ H

/-! ## What these are called in a sentence -/

distill noun "largest integer" (m : Int) := ∀ k : Int, k ≤ m
distill noun "smallest integer" (m : Int) := ∀ k : Int, m ≤ k
distill phrase "{α} and {β} have the same cardinality" (α β : Type) := SameSize α β
distill noun UpperBound "upper bound of {S}"
distill noun UpperBound "upper bound for {S}"
distill adjective BoundedAbove "bounded above"
distill phrase ConvergesTo "{a} converges to {L}"
distill adjective "increasing" (f : Rat → Rat) := Increasing f
distill noun Group "group"
distill adjective Abelian "abelian"
distill noun "subgroup" [Group G] (H : Set G) := Subgroup H
