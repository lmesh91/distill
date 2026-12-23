import Distill

/-!
# The definitions that the corpus talks about

What a course would have defined before its first proof. They are given names in the same way as in
any library that uses Distill.
-/

open Distill Distill.English

/-! ## Numbers -/

notation "ℕ" => Nat
notation "ℤ" => Int
notation "ℚ" => Rat

@[distill_name even] def Even (n : Int) : Prop := ∃ k, n = 2 * k
@[distill_name odd] def Odd (n : Int) : Prop := ∃ k, n = 2 * k + 1
@[distill_name prime] def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p
/-- `a` and `b` leave the same remainder on division by `n`. -/
@[distill_name congruent] def Congruent (n a b : Int) : Prop := n ∣ a - b
notation:50 a " ≡ " b " (mod " n ")" => Congruent n a b

/-! ## Sets and functions -/

@[distill_name power set] def PowerSet (A : Set α) : Set (Set α) := { X | X ⊆ A }
@[distill_name image] def Image (f : α → β) (A : Set α) : Set β := { y | ∃ x, x ∈ A ∧ f x = y }
@[distill_name preimage] def Preimage (f : α → β) (B : Set β) : Set α := { x | f x ∈ B }
@[distill_name bijective] def Bijective (f : α → β) : Prop :=
  Function.Injective f ∧ Function.Surjective f
@[distill_name disjoint] def Disjoint (A B : Set α) : Prop := A ∩ B = ∅
/-- There is a bijection from `α` to `β`. -/
@[distill_name same cardinality] def SameSize (α β : Type) : Prop := ∃ f : α → β, Bijective f

/-! ## Relations -/

@[distill_name reflexive] def Reflexive (R : α → α → Prop) : Prop := ∀ x, R x x
@[distill_name symmetric] def Symmetric (R : α → α → Prop) : Prop := ∀ x y, R x y → R y x
@[distill_name transitive] def Transitive (R : α → α → Prop) : Prop := ∀ x y z, R x y → R y z → R x z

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

distill adjective Even "even"
distill adjective Odd "odd"
distill noun Even "even number"
distill noun Odd "odd number"
distill adjective Prime "prime"
distill noun Prime "prime[ number]"
distill noun "largest integer" (m : Int) := ∀ k : Int, k ≤ m
distill noun "smallest integer" (m : Int) := ∀ k : Int, m ≤ k
distill adjective "congruent to {b} modulo {n}" (n a b : Int) := Congruent n a b
distill phrase "{a} and {b} are congruent modulo {n}" (n a b : Int) := Congruent n a b
distill operation PowerSet "power set of {A}"
distill operation "image of {A}[ under {f}]" (f : α → β) (A : Set α) := Image f A
distill operation "preimage of {B}[ under {f}]" (f : α → β) (B : Set β) := Preimage f B
distill phrase "{A} and {B} are disjoint" (A B : Set α) := Disjoint A B
distill adjective "disjoint from {B}" (A B : Set α) := Disjoint A B
distill adjective "empty" (A : Set α) := A = ∅
distill adjective "nonempty" (A : Set α) := ∃ x, x ∈ A
distill adjective Bijective "bijective"
distill noun Function.Injective "injection"
distill noun Function.Surjective "surjection"
distill noun Bijective "bijection"
distill phrase "{α} and {β} have the same cardinality" (α β : Type) := SameSize α β
distill adjective Reflexive "reflexive"
distill adjective Symmetric "symmetric"
distill adjective Transitive "transitive"
distill noun UpperBound "upper bound of {S}"
distill noun UpperBound "upper bound for {S}"
distill adjective BoundedAbove "bounded above"
distill phrase ConvergesTo "{a} converges to {L}"
distill adjective "increasing" (f : Rat → Rat) := Increasing f
distill noun Group "group"
distill adjective Abelian "abelian"
distill noun "subgroup" [Group G] (H : Set G) := Subgroup H
