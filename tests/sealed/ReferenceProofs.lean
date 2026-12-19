import Distill
open Distill

namespace SealedRefs

-- =========================================================================
-- 1. valid_theorems (18 theorems)
-- =========================================================================

theorem vt_union_subset_iff_both {α : Type} (A B C : Set α) :
    A ∪ B ⊆ C ↔ A ⊆ C ∧ B ⊆ C := by
  constructor
  · intro h
    constructor
    · intro x hx
      exact h x (Or.inl hx)
    · intro x hx
      exact h x (Or.inr hx)
  · intro h x hx
    cases hx with
    | inl ha => exact h.1 x ha
    | inr hb => exact h.2 x hb

theorem vt_inter_distrib_union {α : Type} (A B C : Set α) :
    A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  apply Set.ext
  · intro x hx
    cases hx.2 with
    | inl hb => exact Or.inl ⟨hx.1, hb⟩
    | inr hc => exact Or.inr ⟨hx.1, hc⟩
  · intro x hx
    cases hx with
    | inl hab => exact ⟨hab.1, Or.inl hab.2⟩
    | inr hac => exact ⟨hac.1, Or.inr hac.2⟩

theorem vt_demorgan_diff_inter {α : Type} (U A B : Set α) :
    U \ (A ∩ B) = (U \ A) ∪ (U \ B) := by
  apply Set.ext
  · intro x hx
    exact Classical.byCases
      (fun ha : x ∈ A =>
        Or.inr ⟨hx.1, fun hb => hx.2 ⟨ha, hb⟩⟩)
      (fun hna : x ∉ A =>
        Or.inl ⟨hx.1, hna⟩)
  · intro x hx
    cases hx with
    | inl h =>
      exact ⟨h.1, fun hab => h.2 hab.1⟩
    | inr h =>
      exact ⟨h.1, fun hab => h.2 hab.2⟩

theorem vt_diff_diff_eq_inter {α : Type} (A B : Set α) :
    A \ (A \ B) = A ∩ B := by
  apply Set.ext
  · intro x hx
    refine ⟨hx.1, ?_⟩
    exact Classical.byContradiction fun hnb => hx.2 ⟨hx.1, hnb⟩
  · intro x hx
    exact ⟨hx.1, fun h => h.2 hx.2⟩

theorem vt_powerset_mono {α : Type} (A B : Set α) (h : A ⊆ B) :
    {S : Set α | S ⊆ A} ⊆ {S : Set α | S ⊆ B} := by
  intro S hS x hx
  exact h x (hS x hx)

theorem vt_complement_antitone {α : Type} (U A B : Set α) (h : A ⊆ B) :
    U \ B ⊆ U \ A := by
  intro x hx
  exact ⟨hx.1, fun ha => hx.2 (h x ha)⟩

theorem vt_impl_distrib_and (P Q R : Prop) :
    (P → Q ∧ R) ↔ (P → Q) ∧ (P → R) := by
  constructor
  · intro h
    exact ⟨fun hp => (h hp).1, fun hp => (h hp).2⟩
  · intro h hp
    exact ⟨h.1 hp, h.2 hp⟩

theorem vt_demorgan_forall_not {α : Type} (P : α → Prop) :
    (¬∃ x, P x) ↔ ∀ x, ¬P x := by
  constructor
  · intro h x hpx
    exact h ⟨x, hpx⟩
  · intro h hx
    cases hx with
    | intro x hpx => exact h x hpx

theorem vt_curry_uncurry (P Q R : Prop) :
    ((P ∧ Q) → R) ↔ (P → Q → R) := by
  constructor
  · intro h hp hq
    exact h ⟨hp, hq⟩
  · intro h hpq
    exact h hpq.1 hpq.2

theorem vt_exists_unique_zero_add (a : Nat) :
    ∃ x : Nat, a + x = a ∧ ∀ y : Nat, a + y = a → y = x := by
  refine ⟨0, Nat.add_zero a, ?_⟩
  intro y hy
  exact Nat.add_left_cancel (hy.trans (Nat.add_zero a).symm)

theorem vt_exists_swap_forall {α β : Type} (R : α → β → Prop)
    (h : ∃ x, ∀ y, R x y) : ∀ y, ∃ x, R x y := by
  cases h with
  | intro x hx =>
    intro y
    exact ⟨x, hx y⟩

theorem vt_double_neg_elim (P : Prop) (h : ¬¬P) : P := by
  exact Classical.byContradiction h

theorem vt_contrapositive_imp (P Q : Prop) (h : ¬Q → ¬P) : P → Q := by
  intro hp
  exact Classical.byContradiction fun hnq => h hnq hp

theorem vt_comp_injective {α β γ : Type} (f : α → β) (g : β → γ)
    (hf : ∀ x y, f x = f y → x = y)
    (hg : ∀ u v, g u = g v → u = v) :
    ∀ x y, g (f x) = g (f y) → x = y := by
  intro x y h
  exact hf x y (hg (f x) (f y) h)

theorem vt_comp_surjective {α β γ : Type} (f : α → β) (g : β → γ)
    (hf : ∀ y, ∃ x, f x = y)
    (hg : ∀ z, ∃ y, g y = z) :
    ∀ z, ∃ x, g (f x) = z := by
  intro z
  cases hg z with
  | intro y hy =>
    cases hf y with
    | intro x hx =>
      exact ⟨x, by rw [hx, hy]⟩

theorem vt_right_inv_implies_surj {α β : Type} (f : α → β) (g : β → α)
    (h : ∀ y, f (g y) = y) : ∀ y, ∃ x, f x = y := by
  intro y
  exact ⟨g y, h y⟩

theorem vt_even_or_odd (n : Nat) :
    (∃ k, n = 2 * k) ∨ (∃ k, n = 2 * k + 1) := by
  induction n with
  | zero =>
    exact Or.inl ⟨0, rfl⟩
  | succ m ih =>
    cases ih with
    | inl he =>
      cases he with
      | intro k hk =>
        exact Or.inr ⟨k, by rw [hk]⟩
    | inr ho =>
      cases ho with
      | intro k hk =>
        refine Or.inl ⟨k + 1, ?_⟩
        rw [hk, Nat.mul_succ]

theorem vt_dvd_linear_comb (d a b : Nat)
    (ha : ∃ k, a = d * k) (hb : ∃ m, b = d * m) :
    ∃ r, a + b = d * r := by
  cases ha with
  | intro k hk =>
    cases hb with
    | intro m hm =>
      refine ⟨k + m, ?_⟩
      rw [hk, hm, Nat.mul_add]

-- =========================================================================
-- 2. invalid_pairs:valid (10 theorems)
-- =========================================================================

theorem ip_01_valid (P Q : Prop) (h : P → Q) : P → P ∧ Q := by
  intro hp
  exact ⟨hp, h hp⟩

theorem ip_02_valid {α : Type} (A B : Set α) : A ∩ B ⊆ A := by
  intro x hx
  exact hx.1

theorem ip_03_valid {α β : Type} (R : α → β → Prop)
    (h : ∃ x, ∀ y, R x y) : ∀ y, ∃ x, R x y := by
  cases h with
  | intro x hx =>
    intro y
    exact ⟨x, hx y⟩

theorem ip_04_valid (P Q R : Prop) (h : P ∨ Q) (hp : P → R) (hq : Q → R) : R := by
  cases h with
  | inl p => exact hp p
  | inr q => exact hq q

theorem ip_05_valid {α : Type} (A B : Set α) : A ⊆ A ∪ B := by
  intro x hx
  exact Or.inl hx

theorem ip_06_valid (P Q : Prop) (hp : P) (hnq : ¬Q) : ¬(P → Q) := by
  intro h
  exact hnq (h hp)

theorem ip_07_valid {α β γ : Type} (f : α → β) (g : β → γ)
    (h : ∀ x y, g (f x) = g (f y) → x = y) :
    ∀ x y, f x = f y → x = y := by
  intro x y hxy
  exact h x y (congrArg g hxy)

theorem ip_08_valid {α : Type} (A B : Set α) : A \ B ⊆ A := by
  intro x hx
  exact hx.1

theorem ip_09_valid (d a b : Nat)
    (ha : ∃ k, a = d * k) (hb : ∃ m, b = d * m) :
    ∃ r, a + b = d * r := by
  cases ha with
  | intro k hk =>
    cases hb with
    | intro m hm =>
      exact ⟨k + m, by rw [hk, hm, Nat.mul_add]⟩

theorem ip_10_valid {α : Type} (A B C : Set α) (h1 : A ⊆ B) (h2 : B ⊆ C) :
    A ⊆ C := by
  intro x hx
  exact h2 x (h1 x hx)

-- =========================================================================
-- 3. multi_style (12 theorem refs = 3 groups x 4 styles)
-- =========================================================================

theorem ms_01_textbook {α : Type} (A B C : Set α) (h : A ⊆ B) :
    A ∩ C ⊆ B ∩ C := by
  intro x hx
  exact ⟨h x hx.1, hx.2⟩

theorem ms_01_conversational {α : Type} (A B C : Set α) (h : A ⊆ B) :
    A ∩ C ⊆ B ∩ C := by
  intro x hx
  exact ⟨h x hx.1, hx.2⟩

theorem ms_01_terse {α : Type} (A B C : Set α) (h : A ⊆ B) :
    A ∩ C ⊆ B ∩ C := by
  intro x hx
  exact ⟨h x hx.1, hx.2⟩

theorem ms_01_verbose {α : Type} (A B C : Set α) (h : A ⊆ B) :
    A ∩ C ⊆ B ∩ C := by
  intro x hx
  exact ⟨h x hx.1, hx.2⟩

theorem ms_02_textbook (P Q R : Prop) (h1 : P → Q) (h2 : Q → R) : P → R := by
  intro hp
  exact h2 (h1 hp)

theorem ms_02_conversational (P Q R : Prop) (h1 : P → Q) (h2 : Q → R) : P → R := by
  intro hp
  exact h2 (h1 hp)

theorem ms_02_terse (P Q R : Prop) (h1 : P → Q) (h2 : Q → R) : P → R := by
  intro hp
  exact h2 (h1 hp)

theorem ms_02_verbose (P Q R : Prop) (h1 : P → Q) (h2 : Q → R) : P → R := by
  intro hp
  exact h2 (h1 hp)

theorem ms_03_textbook {α : Type} (f : α → α) (h : ∀ x, f (f x) = x) :
    ∀ y, ∃ x, f x = y := by
  intro y
  exact ⟨f y, h y⟩

theorem ms_03_conversational {α : Type} (f : α → α) (h : ∀ x, f (f x) = x) :
    ∀ y, ∃ x, f x = y := by
  intro y
  exact ⟨f y, h y⟩

theorem ms_03_terse {α : Type} (f : α → α) (h : ∀ x, f (f x) = x) :
    ∀ y, ∃ x, f x = y := by
  intro y
  exact ⟨f y, h y⟩

theorem ms_03_verbose {α : Type} (f : α → α) (h : ∀ x, f (f x) = x) :
    ∀ y, ∃ x, f x = y := by
  intro y
  exact ⟨f y, h y⟩

end SealedRefs
