import DistillMathlib

/-! # Analysis: suprema, sequences, continuity, derivatives and inequalities -/

namespace Gallery

open Set Filter Topology

/-! ## Suprema -/

theorem sup_unique {A : Set ℝ} {s t : ℝ} (hs : IsLUB A s) (ht : IsLUB A t) : s = t := by
  apply le_antisymm
  · exact hs.2 ht.1
  · exact ht.2 hs.1

theorem near_sup {A : Set ℝ} {s : ℝ} (hs : IsLUB A s) {ε : ℝ} (hε : 0 < ε) : ∃ a ∈ A, s - ε < a := by
  by_contra h
  push_neg at h
  have h₁ : s - ε ∈ upperBounds A := h
  have h₂ : s ≤ s - ε := hs.2 h₁
  linarith

theorem sup_mono {A B : Set ℝ} {s t : ℝ} (h : A ⊆ B) (hs : IsLUB A s) (ht : IsLUB B t) : s ≤ t := by
  apply hs.2
  intro a ha
  exact ht.1 (h ha)

theorem archimedean (x : ℝ) : ∃ n : ℕ, x < n := by
  exact exists_nat_gt x

theorem one_over_n {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, 0 < n ∧ 1 / (n : ℝ) < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have h₁ : 0 < 1 / ε := by positivity
  have h₂ : (0 : ℝ) < n := h₁.trans hn
  refine ⟨n, by exact_mod_cast h₂, ?_⟩
  rw [div_lt_iff₀ h₂]
  rw [div_lt_iff₀ hε] at hn
  linarith

/-! ## Sequences -/

theorem limit_const (c : ℝ) : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |c - c| < ε := by
  intro ε hε
  use 0
  intro n hn
  rw [sub_self, abs_zero]
  exact hε

theorem limit_scaled {a : ℕ → ℝ} {L c : ℝ} (hc : c ≠ 0) (h : ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| < ε) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, |c * a n - c * L| < ε := by
  intro ε hε
  have hc' : 0 < |c| := abs_pos.mpr hc
  obtain ⟨N, hN⟩ := h (ε / |c|) (by positivity)
  use N
  intro n hn
  calc |c * a n - c * L| = |c| * |a n - L| := by rw [← mul_sub, abs_mul]
    _ < |c| * (ε / |c|) := by gcongr; exact hN n hn
    _ = ε := by field_simp

theorem convergent_bounded {a : ℕ → ℝ} {L : ℝ} (h : ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| < ε) :
    ∃ N, ∀ n ≥ N, |a n| < |L| + 1 := by
  obtain ⟨N, hN⟩ := h 1 one_pos
  use N
  intro n hn
  have h₁ := hN n hn
  calc |a n| = |(a n - L) + L| := by rw [sub_add_cancel]
    _ ≤ |a n - L| + |L| := abs_add_le _ _
    _ < |L| + 1 := by linarith

theorem squeeze {a b c : ℕ → ℝ} {L : ℝ} (hab : ∀ n, a n ≤ b n) (hbc : ∀ n, b n ≤ c n)
    (ha : ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| < ε) (hc : ∀ ε > 0, ∃ N, ∀ n ≥ N, |c n - L| < ε) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, |b n - L| < ε := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := ha ε hε
  obtain ⟨N₂, h₂⟩ := hc ε hε
  use max N₁ N₂
  intro n hn
  have h₃ := abs_lt.mp (h₁ n (le_of_max_le_left hn))
  have h₄ := abs_lt.mp (h₂ n (le_of_max_le_right hn))
  rw [abs_lt]
  constructor
  · linarith [hab n]
  · linarith [hbc n]

theorem limit_nonneg {a : ℕ → ℝ} {L : ℝ} (ha : ∀ n, 0 ≤ a n) (h : ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| < ε) :
    0 ≤ L := by
  by_contra hL
  push_neg at hL
  obtain ⟨N, hN⟩ := h (-L) (by linarith)
  have h₁ := hN N le_rfl
  rw [abs_lt] at h₁
  linarith [ha N]

theorem cauchy_of_convergent {a : ℕ → ℝ} {L : ℝ} (h : ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| < ε) :
    ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, |a m - a n| < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / 2) (by linarith)
  refine ⟨N, fun m hm n hn => ?_⟩
  have h₁ := hN m hm
  have h₂ := hN n hn
  calc |a m - a n| = |(a m - L) - (a n - L)| := by ring_nf
    _ ≤ |a m - L| + |a n - L| := abs_sub _ _
    _ < ε := by linarith

theorem limit_of_sum {a b : ℕ → ℝ} {L M : ℝ} (ha : Tendsto a atTop (𝓝 L)) (hb : Tendsto b atTop (𝓝 M)) :
    Tendsto (fun n => a n + b n) atTop (𝓝 (L + M)) := by
  exact ha.add hb

theorem monotone_converges {a : ℕ → ℝ} (ha : Monotone a) (hb : BddAbove (range a)) :
    ∃ L, Tendsto a atTop (𝓝 L) := by
  use ⨆ n, a n
  exact tendsto_atTop_ciSup ha hb

/-! ## Continuity -/

theorem linear_continuous (a b x₀ : ℝ) : ∀ ε > 0, ∃ δ > 0, ∀ x, |x - x₀| < δ → |(a * x + b) - (a * x₀ + b)| < ε := by
  intro ε hε
  refine ⟨ε / (|a| + 1), by positivity, ?_⟩
  intro x hx
  have h : (a * x + b) - (a * x₀ + b) = a * (x - x₀) := by ring
  rw [h, abs_mul]
  calc |a| * |x - x₀| ≤ |a| * (ε / (|a| + 1)) := by gcongr
    _ < (|a| + 1) * (ε / (|a| + 1)) := by gcongr; linarith
    _ = ε := by field_simp

theorem continuous_sum {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) : Continuous fun x => f x + g x := by
  exact hf.add hg

theorem fixed_point {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (h₀ : 0 ≤ f 0) (h₁ : f 1 ≤ 1) :
    ∃ x ∈ Icc (0 : ℝ) 1, f x = x := by
  have hg : ContinuousOn (fun x => f x - x) (Icc 0 1) := hf.sub continuousOn_id
  have h : (0 : ℝ) ∈ Icc (f 1 - 1) (f 0 - 0) := by
    constructor
    · linarith
    · linarith
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' zero_le_one hg h
  refine ⟨x, hx, ?_⟩
  have : f x - x = 0 := hfx
  linarith

theorem lipschitz_uniform {f : ℝ → ℝ} {C : ℝ} (hC : 0 < C) (h : ∀ x y, |f x - f y| ≤ C * |x - y|) :
    ∀ ε > 0, ∃ δ > 0, ∀ x y, |x - y| < δ → |f x - f y| < ε := by
  intro ε hε
  refine ⟨ε / C, div_pos hε hC, ?_⟩
  intro x y hxy
  calc |f x - f y| ≤ C * |x - y| := h x y
    _ < C * (ε / C) := by gcongr
    _ = ε := by field_simp

theorem positive_near {f : ℝ → ℝ} {a : ℝ} (hf : ∀ ε > 0, ∃ δ > 0, ∀ x, |x - a| < δ → |f x - f a| < ε)
    (ha : 0 < f a) : ∃ δ > 0, ∀ x, |x - a| < δ → 0 < f x := by
  obtain ⟨δ, hδ, h⟩ := hf (f a) ha
  refine ⟨δ, hδ, ?_⟩
  intro x hx
  have h₁ := h x hx
  rw [abs_lt] at h₁
  linarith

/-! ## Derivatives -/

theorem deriv_square (x : ℝ) : HasDerivAt (fun x => x ^ 2) (2 * x) x := by
  have h := hasDerivAt_pow 2 x
  simpa using h

theorem constant_of_deriv_zero {f : ℝ → ℝ} (hf : Differentiable ℝ f) (h : ∀ x, deriv f x = 0) (x y : ℝ) :
    f x = f y := by
  exact is_const_of_deriv_eq_zero hf h x y

theorem same_derivative {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (h : ∀ x, deriv f x = deriv g x) : ∃ c, ∀ x, f x = g x + c := by
  use f 0 - g 0
  intro x
  have hd : ∀ x, deriv (fun x => f x - g x) x = 0 := by
    intro x
    rw [deriv_fun_sub (hf x) (hg x), h x, sub_self]
  have := is_const_of_deriv_eq_zero (hf.sub hg) hd x 0
  simp only [Pi.sub_apply] at this
  linarith

/-! ## Inequalities -/

theorem am_gm_roots {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √x * √y ≤ (x + y) / 2 := by
  have h : 0 ≤ (√x - √y) ^ 2 := sq_nonneg _
  have hx' : √x ^ 2 = x := Real.sq_sqrt hx
  have hy' : √y ^ 2 = y := Real.sq_sqrt hy
  nlinarith

theorem reverse_triangle (x y : ℝ) : |x| - |y| ≤ |x - y| := by
  have h : |x| ≤ |x - y| + |y| := by
    calc |x| = |(x - y) + y| := by rw [sub_add_cancel]
      _ ≤ |x - y| + |y| := abs_add_le _ _
  linarith

theorem cauchy_schwarz_two (a b c d : ℝ) : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  have h : 0 ≤ (a * d - b * c) ^ 2 := sq_nonneg _
  linarith [show (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) - (a * c + b * d) ^ 2 = (a * d - b * c) ^ 2 by ring]

theorem square_mono {x y : ℝ} (hx : 0 ≤ x) (h : x < y) : x ^ 2 < y ^ 2 := by
  have hy : 0 < y := lt_of_le_of_lt hx h
  calc x ^ 2 = x * x := by ring
    _ ≤ x * y := by gcongr
    _ < y * y := by gcongr
    _ = y ^ 2 := by ring

theorem le_of_forall_small {x y : ℝ} (h : ∀ ε > 0, x ≤ y + ε) : x ≤ y := by
  by_contra hxy
  push_neg at hxy
  have := h ((x - y) / 2) (by linarith)
  linarith

end Gallery
