import DistillMathlib

/-!
# A gallery of ordinary proofs

Proofs from the first years of a mathematics degree, written as people write Lean. They are
here and in `Gallery/` to be read in English: `python3 gallery.py` writes what Distill says to `docs/mathlib/gallery.md`.
-/

namespace Gallery

open Set Function

/-! ## Numbers -/

theorem even_square {n : ℤ} (h : Even n) : Even (n ^ 2) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨2 * k ^ 2, by rw [hk]; ring⟩

theorem odd_add_odd {m n : ℤ} (hm : Odd m) (hn : Odd n) : Even (m + n) := by
  obtain ⟨a, rfl⟩ := hm
  obtain ⟨b, rfl⟩ := hn
  use a + b + 1
  ring

theorem dvd_transitive {a b c : ℕ} (h : a ∣ b) (k : b ∣ c) : a ∣ c := by
  rcases h with ⟨m, rfl⟩
  rcases k with ⟨n, rfl⟩
  exact ⟨m * n, by ring⟩

theorem even_or_odd' (n : ℕ) : (∃ k, n = 2 * k) ∨ ∃ k, n = 2 * k + 1 := by
  induction n with
  | zero => left; exact ⟨0, rfl⟩
  | succ n ih =>
    rcases ih with ⟨k, hk⟩ | ⟨k, hk⟩
    · right
      exact ⟨k, by omega⟩
    · left
      exact ⟨k + 1, by omega⟩

theorem sum_first (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem two_pow_gt (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    calc k + 1 < 2 ^ k + 1 := by omega
      _ ≤ 2 ^ k + 2 ^ k := by gcongr; exact Nat.one_le_two_pow
      _ = 2 ^ (k + 1) := by ring

theorem even_of_even_square {n : ℕ} (h : Even (n ^ 2)) : Even n := by
  by_contra hn
  rw [Nat.not_even_iff_odd] at hn
  have : Odd (n ^ 2) := hn.pow
  exact absurd h (Nat.not_even_iff_odd.mpr this)

theorem no_largest : ¬ ∃ N : ℕ, ∀ n, n ≤ N := by
  rintro ⟨N, hN⟩
  have := hN (N + 1)
  omega

theorem square_mod_three (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h
  · left; simp [pow_two, Int.mul_emod, h]
  · right; simp [pow_two, Int.mul_emod, h]
  · right; simp [pow_two, Int.mul_emod, h]

/-! ## Sets and functions -/

theorem inter_distrib {α : Type*} (A B C : Set α) : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  ext x
  constructor
  · rintro ⟨hA, hB | hC⟩
    · left; exact ⟨hA, hB⟩
    · right; exact ⟨hA, hC⟩
  · rintro (⟨hA, hB⟩ | ⟨hA, hC⟩)
    · exact ⟨hA, Or.inl hB⟩
    · exact ⟨hA, Or.inr hC⟩

theorem comp_injective {α β γ : Type*} {f : α → β} {g : β → γ} (hg : Injective g) (hf : Injective f) :
    Injective (g ∘ f) := by
  intro x y h
  apply hf
  apply hg
  exact h

theorem comp_surjective {α β γ : Type*} {f : α → β} {g : β → γ} (hg : Surjective g)
    (hf : Surjective f) : Surjective (g ∘ f) := by
  intro z
  obtain ⟨y, hy⟩ := hg z
  obtain ⟨x, hx⟩ := hf y
  use x
  rw [comp_apply, hx, hy]

theorem image_of_union {α β : Type*} (f : α → β) (A B : Set α) : f '' (A ∪ B) = f '' A ∪ f '' B := by
  ext y
  constructor
  · rintro ⟨x, hx | hx, rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨x, hx, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨x, Or.inl hx, rfl⟩
    · exact ⟨x, Or.inr hx, rfl⟩

theorem subset_preimage_image {α β : Type*} (f : α → β) (A : Set α) : A ⊆ f ⁻¹' (f '' A) := by
  intro x hx
  exact ⟨x, hx, rfl⟩

theorem cantor {α : Type*} (f : α → Set α) : ¬ Surjective f := by
  intro hf
  obtain ⟨a, ha⟩ := hf {x | x ∉ f x}
  have h : a ∈ f a ↔ a ∉ f a := by
    constructor
    · intro h
      rw [ha] at h
      exact h
    · intro h
      rw [ha]
      exact h
  tauto

theorem disjoint_of_subset {α : Type*} {A B C : Set α} (h : A ⊆ B) (hBC : B ∩ C = ∅) : A ∩ C = ∅ := by
  by_contra hne
  obtain ⟨x, hxA, hxC⟩ := nonempty_iff_ne_empty.mpr hne
  have hx : x ∈ B ∩ C := ⟨h hxA, hxC⟩
  rw [hBC] at hx
  exact hx

/-! ## Analysis -/

theorem limit_unique {a : ℕ → ℝ} {L M : ℝ} (hL : ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| < ε)
    (hM : ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - M| < ε) : L = M := by
  by_contra h
  have hpos : 0 < |L - M| / 2 := by
    have := abs_pos.mpr (sub_ne_zero.mpr h)
    linarith
  obtain ⟨N₁, h₁⟩ := hL _ hpos
  obtain ⟨N₂, h₂⟩ := hM _ hpos
  have h₃ := h₁ (max N₁ N₂) (le_max_left _ _)
  have h₄ := h₂ (max N₁ N₂) (le_max_right _ _)
  have h₅ : |L - M| ≤ |a (max N₁ N₂) - L| + |a (max N₁ N₂) - M| := by
    rw [abs_sub_comm (a _) L]
    exact abs_sub_le _ _ _
  linarith

theorem limit_add {a b : ℕ → ℝ} {L M : ℝ} (ha : ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| < ε)
    (hb : ∀ ε > 0, ∃ N, ∀ n ≥ N, |b n - M| < ε) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n + b n - (L + M)| < ε := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := ha (ε / 2) (by linarith)
  obtain ⟨N₂, h₂⟩ := hb (ε / 2) (by linarith)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h₃ := h₁ n (le_trans (le_max_left _ _) hn)
  have h₄ := h₂ n (le_trans (le_max_right _ _) hn)
  calc |a n + b n - (L + M)| = |(a n - L) + (b n - M)| := by ring_nf
    _ ≤ |a n - L| + |b n - M| := abs_add_le _ _
    _ < ε := by linarith

theorem zero_of_small {x : ℝ} (h : ∀ ε > 0, |x| < ε) : x = 0 := by
  by_contra hx
  have := h |x| (abs_pos.mpr hx)
  exact lt_irrefl _ this

theorem am_gm (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  have h : 0 ≤ (x - y) ^ 2 := sq_nonneg _
  linarith [sub_sq x y]

theorem bernoulli {x : ℝ} (hx : -1 ≤ x) (n : ℕ) : 1 + n * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 0 ≤ 1 + x := by linarith
    have : (1 + n * x) * (1 + x) ≤ (1 + x) ^ n * (1 + x) := mul_le_mul_of_nonneg_right ih h
    push_cast
    rw [pow_succ]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg x)]

theorem exists_root : ∃ x : ℝ, 0 ≤ x ∧ x ^ 2 = 2 := by
  refine ⟨√2, Real.sqrt_nonneg 2, ?_⟩
  exact Real.sq_sqrt (by norm_num)

theorem abs_cases' (x : ℝ) : |x| = x ∨ |x| = -x := by
  by_cases h : 0 ≤ x
  · left
    exact abs_of_nonneg h
  · right
    push_neg at h
    exact abs_of_neg h

/-! ## Algebra -/

theorem inverse_unique {G : Type*} [Group G] {a b : G} (h : a * b = 1) : b = a⁻¹ := by
  calc b = 1 * b := (one_mul b).symm
    _ = a⁻¹ * a * b := by rw [inv_mul_cancel]
    _ = a⁻¹ * (a * b) := mul_assoc _ _ _
    _ = a⁻¹ := by rw [h, mul_one]

theorem commutes_of_squares {G : Type*} [Group G] (h : ∀ g : G, g * g = 1) (a b : G) : a * b = b * a := by
  have inv : ∀ g : G, g⁻¹ = g := fun g => inv_eq_of_mul_eq_one_left (h g)
  rw [← inv (a * b), mul_inv_rev, inv a, inv b]

theorem ker_trivial {G H : Type*} [Group G] [Group H] (f : G →* H) (h : f.ker = ⊥) : Injective f := by
  intro x y hxy
  have : x * y⁻¹ ∈ f.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, mul_inv_cancel]
  rw [h, Subgroup.mem_bot] at this
  exact mul_inv_eq_one.mp this

theorem inter_subgroup {G : Type*} [Group G] (H K : Subgroup G) {x y : G} (hx : x ∈ H ∧ x ∈ K)
    (hy : y ∈ H ∧ y ∈ K) : x * y⁻¹ ∈ H ∧ x * y⁻¹ ∈ K := by
  obtain ⟨hxH, hxK⟩ := hx
  obtain ⟨hyH, hyK⟩ := hy
  constructor
  · exact H.mul_mem hxH (H.inv_mem hyH)
  · exact K.mul_mem hxK (K.inv_mem hyK)

/-! ## Topology and logic -/

theorem closed_inter {X : Type*} [TopologicalSpace X] {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) :
    IsClosed (A ∩ B) := by
  rw [← isOpen_compl_iff, compl_inter]
  exact hA.isOpen_compl.union hB.isOpen_compl

theorem continuous_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} {g : Y → Z} (hg : Continuous g) (hf : Continuous f) : Continuous (g ∘ f) := by
  constructor
  intro U hU
  exact (hU.preimage hg).preimage hf

theorem not_forall' {α : Type*} (P : α → Prop) (h : ¬ ∀ x, P x) : ∃ x, ¬ P x := by
  by_contra hne
  apply h
  intro x
  by_contra hx
  exact hne ⟨x, hx⟩

end Gallery
