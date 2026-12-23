import DistillMathlib

/-! # Homework from first courses

Exercises that students are given, with the argument that a good answer has. -/

namespace Gallery

open Set Filter Topology

/-! ## Homework in analysis -/

theorem upper_bound_in_set {A : Set ℝ} {a : ℝ} (ha : a ∈ A) (h : a ∈ upperBounds A) : IsLUB A a := by
  constructor
  · exact h
  · intro b hb
    exact hb ha

theorem bound_from_larger_sup {A B : Set ℝ} {s t : ℝ} (hA : IsLUB A s) (hB : IsLUB B t) (hst : s < t) :
    ∃ b ∈ B, b ∈ upperBounds A := by
  by_contra h
  push_neg at h
  have hs : s ∈ upperBounds B := by
    intro b hb
    by_contra hsb
    push_neg at hsb
    apply h b hb
    intro a ha
    have : a ≤ s := hA.1 ha
    linarith
  have : t ≤ s := hB.2 hs
  linarith

theorem sup_of_rationals {a b : ℝ} (hab : a < b) : IsLUB {x : ℝ | x ∈ Set.range ((↑) : ℚ → ℝ) ∧ a ≤ x ∧ x ≤ b} b := by
  constructor
  · rintro x ⟨-, -, hx⟩
    exact hx
  · intro c hc
    by_contra hcb
    push_neg at hcb
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (max_lt hab hcb)
    have haq : a < q := lt_of_le_of_lt (le_max_left a c) hq₁
    have hcq : c < q := lt_of_le_of_lt (le_max_right a c) hq₁
    have : (q : ℝ) ≤ c := hc ⟨⟨q, rfl⟩, haq.le, hq₂.le⟩
    linarith

theorem root_sequence_bounded {x : ℕ → ℝ} (h₀ : x 0 = 0) (h : ∀ n, x (n + 1) = √(2 + x n)) (n : ℕ) :
    0 ≤ x n ∧ x n ≤ 2 := by
  induction n with
  | zero =>
    rw [h₀]
    norm_num
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := ih
    rw [h n]
    constructor
    · exact Real.sqrt_nonneg _
    · rw [Real.sqrt_le_left (by norm_num)]
      linarith

theorem root_sequence_increasing {x : ℕ → ℝ} (h : ∀ n, x (n + 1) = √(2 + x n)) (hx : ∀ n, 0 ≤ x n ∧ x n ≤ 2) :
    Monotone x := by
  apply monotone_nat_of_le_succ
  intro n
  obtain ⟨h₁, h₂⟩ := hx n
  rw [h n]
  apply Real.le_sqrt_of_sq_le
  nlinarith

theorem subsequence_converges {a : ℕ → ℝ} {L : ℝ} (h : ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| < ε)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : ∀ ε > 0, ∃ N, ∀ n ≥ N, |a (φ n) - L| < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  use N
  intro n hn
  apply hN
  calc φ n ≥ n := hφ.id_le n
    _ ≥ N := hn

/-! ## Homework in algebra -/

theorem dvd_refl' (a : ℤ) : a ∣ a := by
  use 1
  ring

theorem dvd_not_symmetric : ¬ ∀ a b : ℤ, a ∣ b → b ∣ a := by
  intro h
  have h₁ : (1 : ℤ) ∣ 2 := by
    use 2
    norm_num
  have h₂ : (2 : ℤ) ∣ 1 := h 1 2 h₁
  omega

section
variable {G : Type*} [Group G]

theorem trivial_of_coprime_powers {g : G} {m n : ℕ} (hm : g ^ m = 1) (hn : g ^ n = 1) (h : m.Coprime n) : g = 1 := by
  have h₁ : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one hm
  have h₂ : orderOf g ∣ n := orderOf_dvd_of_pow_eq_one hn
  have h₃ : orderOf g ∣ m.gcd n := Nat.dvd_gcd h₁ h₂
  rw [h] at h₃
  rw [← orderOf_eq_one_iff]
  exact Nat.dvd_one.mp h₃

/-- The elements that commute with `a` form a subgroup. -/
theorem centralizer_closed (a : G) :
    a * 1 = 1 * a ∧ (∀ x y, a * x = x * a → a * y = y * a → a * (x * y) = x * y * a) ∧
      ∀ x, a * x = x * a → a * x⁻¹ = x⁻¹ * a := by
  refine ⟨by simp, ?_, ?_⟩
  · intro x y hx hy
    calc a * (x * y) = a * x * y := by rw [mul_assoc]
      _ = x * a * y := by rw [hx]
      _ = x * (a * y) := by rw [mul_assoc]
      _ = x * (y * a) := by rw [hy]
      _ = x * y * a := by rw [mul_assoc]
  · intro x hx
    calc a * x⁻¹ = x⁻¹ * (x * a) * x⁻¹ := by group
      _ = x⁻¹ * (a * x) * x⁻¹ := by rw [hx]
      _ = x⁻¹ * a := by group

theorem cyclic_inter_trivial {a b : G} (h : (orderOf a).Coprime (orderOf b)) :
    Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  have h₁ : orderOf x ∣ orderOf a := orderOf_dvd_of_mem_zpowers hx.1
  have h₂ : orderOf x ∣ orderOf b := orderOf_dvd_of_mem_zpowers hx.2
  have h₃ : orderOf x ∣ (orderOf a).gcd (orderOf b) := Nat.dvd_gcd h₁ h₂
  rw [h] at h₃
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h₃)

end

/-! ## Homework in linear algebra -/

section
variable {n : ℕ}

theorem trace_add' (A B : Matrix (Fin n) (Fin n) ℝ) : (A + B).trace = A.trace + B.trace := by
  calc (A + B).trace = ∑ i, (A i i + B i i) := rfl
    _ = ∑ i, A i i + ∑ i, B i i := Finset.sum_add_distrib
    _ = A.trace + B.trace := rfl

theorem trace_comm (A B : Matrix (Fin n) (Fin n) ℝ) : (A * B).trace = (B * A).trace := by
  calc (A * B).trace = ∑ i, ∑ j, A i j * B j i := rfl
    _ = ∑ j, ∑ i, A i j * B j i := Finset.sum_comm
    _ = ∑ j, ∑ i, B j i * A i j := by simp only [mul_comm]
    _ = (B * A).trace := rfl

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem subspace_criterion {S : Set V} (hne : S.Nonempty) (h : ∀ x ∈ S, ∀ y ∈ S, ∀ c : K, c • x + y ∈ S) :
    (0 : V) ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) ∧ ∀ x ∈ S, ∀ c : K, c • x ∈ S := by
  obtain ⟨v, hv⟩ := hne
  have h₀ : (0 : V) ∈ S := by
    have := h v hv v hv (-1)
    rwa [neg_one_smul, neg_add_cancel] at this
  refine ⟨h₀, ?_, ?_⟩
  · intro x hx y hy
    have := h x hx y hy 1
    rwa [one_smul] at this
  · intro x hx c
    have := h x hx 0 h₀ c
    rwa [add_zero] at this

end

/-! ## Homework in discrete mathematics -/

theorem odd_product_iff (a b : ℤ) : Odd (a * b) ↔ Odd a ∧ Odd b := by
  constructor
  · intro h
    by_contra hab
    rw [not_and_or, Int.not_odd_iff_even, Int.not_odd_iff_even] at hab
    rcases hab with ha | hb
    · have : Even (a * b) := ha.mul_right b
      exact Int.not_even_iff_odd.mpr h this
    · have : Even (a * b) := hb.mul_left a
      exact Int.not_even_iff_odd.mpr h this
  · rintro ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
    use 2 * k * l + k + l
    rw [hk, hl]
    ring

theorem irrational_add_rational {x y : ℝ} (hx : Irrational x) (hy : ¬ Irrational y) : Irrational (x + y) := by
  intro h
  rw [irrational_iff_ne_rational] at hy
  push_neg at hy
  obtain ⟨a, b, hb, hy⟩ := hy
  obtain ⟨q, hq⟩ := h
  apply hx
  use q - a / b
  push_cast
  linarith

theorem sum_of_squares_formula (n : ℕ) : 6 * ∑ i ∈ Finset.range (n + 1), i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

end Gallery
