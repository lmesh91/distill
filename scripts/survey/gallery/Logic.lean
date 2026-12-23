import Distill
open Distill Distill.English

/-! Propositions and quantifiers, with every way to split a proof. -/

namespace Gallery

theorem and_swap' (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by
  obtain ⟨hp, hq⟩ := h
  exact ⟨hq, hp⟩

theorem or_swap' (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  cases h with
  | inl hp => exact Or.inr hp
  | inr hq => exact Or.inl hq

theorem contrapositive (P Q : Prop) (h : P → Q) : ¬ Q → ¬ P := by
  intro hq hp
  exact hq (h hp)

theorem double_negation (P : Prop) (h : ¬ ¬ P) : P := by
  by_cases hp : P
  · exact hp
  · exact absurd hp h

theorem not_all (P : Nat → Prop) (h : ¬ ∀ n, P n) : ∃ n, ¬ P n := by
  apply Classical.byContradiction
  intro k
  apply h
  intro n
  apply Classical.byContradiction
  intro hn
  exact k ⟨n, hn⟩

theorem not_exists' (P : Nat → Prop) : (¬ ∃ n, P n) ↔ ∀ n, ¬ P n := by
  constructor
  · intro h n hn
    exact h ⟨n, hn⟩
  · intro h ⟨n, hn⟩
    exact h n hn

theorem distribute (P Q R : Prop) : P ∧ (Q ∨ R) ↔ (P ∧ Q) ∨ (P ∧ R) := by
  constructor
  · rintro ⟨hp, hq | hr⟩
    · left
      exact ⟨hp, hq⟩
    · right
      exact ⟨hp, hr⟩
  · rintro (⟨hp, hq⟩ | ⟨hp, hr⟩)
    · exact ⟨hp, Or.inl hq⟩
    · exact ⟨hp, Or.inr hr⟩

theorem exists_forall (R : Nat → Nat → Prop) (h : ∃ y, ∀ x, R x y) : ∀ x, ∃ y, R x y := by
  intro x
  obtain ⟨y, hy⟩ := h
  exact ⟨y, hy x⟩

theorem by_contradiction (n : Nat) (h : ¬ n = 0) : 0 < n := by
  false_or_by_contra
  omega

theorem unique_zero (z : Nat) (h : ∀ n, n + z = n) : z = 0 := by
  have h0 := h 0
  simpa using h0

theorem choose_one (P : Nat → Prop) (h : P 3) (k : ∀ n, P n → P (n + 1)) : ∃ n, 4 < n ∧ P n :=
  ⟨5, by decide, k 4 (k 3 h)⟩

distill theorem either way
  Let P and Q be propositions.
  Suppose that P or Q.
  Suppose that P is false.
  Then Q.
proof
  Since P or Q, we consider two cases.
  Case 1: P holds.
    Since P and ¬P, we have a contradiction.
  Case 2: Q holds.
    Therefore, Q.

end Gallery
