import Distill
open Distill Distill.English

/-! Structures and inductive types, and proofs that take several steps on one line. -/

namespace Gallery

/-- A point of the plane with natural coordinates. -/
structure Point where
  x : Nat
  y : Nat

/-- A bound for a function. -/
structure Bound (f : Nat → Int) where
  bound : Int
  isBound : ∀ n, f n ≤ bound

@[distill_noun "monoid"]
class Monoid (M : Type) where
  mul : M → M → M
  one : M
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)

inductive Tree where
  | leaf : Tree
  | node (left : Tree) (value : Nat) (right : Tree) : Tree

inductive Reachable (next : Nat → Nat) (start : Nat) : Nat → Prop where
  | here : Reachable next start start
  | after (n : Nat) (h : Reachable next start n) : Reachable next start (next n)

distill structure pointed set (α : Type) where
  A : Set α
  base : α
  base_mem : base ∈ A

distill inductive colour where
  | red : colour
  | mixed (amount : Nat) : colour

theorem both_ways (f : Nat → Int) (h : Function.Injective f) : ∀ a b, f a = f b ↔ a = b := by
  intro a b
  exact ⟨fun e => h e, fun e => by rw [e]⟩

theorem taken_apart (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by
  obtain ⟨hp, hq⟩ := h
  -- Now put it together again.
  exact ⟨hq, hp⟩

/-- There is no largest number. -/
axiom no_largest : ∀ n : Nat, ∃ m, m > n

end Gallery
