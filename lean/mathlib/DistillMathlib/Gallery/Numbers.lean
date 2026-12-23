import DistillMathlib

/-! # Numbers: direct proofs, contrapositives, contradictions and induction -/

namespace Gallery

open Finset

/-! ## Even and odd -/

theorem odd_square {n : ℤ} (h : Odd n) : Odd (n ^ 2) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨2 * k ^ 2 + 2 * k, by ring⟩

theorem even_mul_any {m n : ℤ} (h : Even m) : Even (m * n) := by
  obtain ⟨k, hk⟩ := h
  use k * n
  rw [hk]
  ring

theorem odd_mul_odd {m n : ℤ} (hm : Odd m) (hn : Odd n) : Odd (m * n) := by
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hn
  refine ⟨2 * a * b + a + b, ?_⟩
  rw [ha, hb]
  ring

theorem consecutive_even (n : ℤ) : Even (n * (n + 1)) := by
  rcases Int.even_or_odd n with h | h
  · exact h.mul_right (n + 1)
  · have h' : Even (n + 1) := h.add_one
    exact h'.mul_left n

theorem odd_of_square_odd {n : ℤ} (h : Odd (n ^ 2)) : Odd n := by
  by_contra hn
  rw [Int.not_odd_iff_even] at hn
  obtain ⟨k, hk⟩ := hn
  have h' : Even (n ^ 2) := ⟨2 * k ^ 2, by rw [hk]; ring⟩
  exact Int.not_odd_iff_even.mpr h' h

theorem even_sum_iff {m n : ℤ} (hm : Even m) : Even (m + n) ↔ Even n := by
  constructor
  · intro h
    have := h.sub hm
    rwa [add_sub_cancel_left] at this
  · intro h
    exact hm.add h

theorem sum_and_difference {a b : ℤ} (h : Even (a + b)) : Even (a - b) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k - b, by linarith⟩

theorem square_minus_square_odd (n : ℤ) : Odd ((n + 1) ^ 2 - n ^ 2) := by
  refine ⟨n, ?_⟩
  ring

/-! ## Divisibility -/

theorem dvd_linear {a b c : ℤ} (hb : a ∣ b) (hc : a ∣ c) (x y : ℤ) : a ∣ b * x + c * y := by
  obtain ⟨m, rfl⟩ := hb
  obtain ⟨n, rfl⟩ := hc
  exact ⟨m * x + n * y, by ring⟩

theorem dvd_squares {a b : ℤ} (h : a ∣ b) : a ^ 2 ∣ b ^ 2 := by
  obtain ⟨c, rfl⟩ := h
  use c ^ 2
  ring

theorem dvd_antisymm' {a b : ℕ} (h : a ∣ b) (k : b ∣ a) : a = b := by
  exact Nat.dvd_antisymm h k

theorem six_dvd_product (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    have h : 2 ∣ (k + 1) * (k + 2) := by
      rw [← even_iff_two_dvd]
      exact Nat.even_mul_succ_self (k + 1)
    obtain ⟨j, hj⟩ := h
    refine ⟨m + j, ?_⟩
    calc (k + 1) * (k + 1 + 1) * (k + 1 + 2) = k * (k + 1) * (k + 2) + 3 * ((k + 1) * (k + 2)) := by ring
      _ = 6 * m + 3 * (2 * j) := by rw [hm, hj]
      _ = 6 * (m + j) := by ring

theorem not_dvd_succ {n : ℕ} (hn : 2 ≤ n) (a : ℕ) (h : n ∣ a) : ¬ n ∣ a + 1 := by
  intro h'
  have h₁ : n ∣ 1 := (Nat.dvd_add_right h).mp h'
  have h₂ : n ≤ 1 := Nat.le_of_dvd one_pos h₁
  omega

theorem square_mod_four (n : ℤ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left
    have : (k + k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  · right
    have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    omega

theorem congruence_add {n a b c d : ℤ} (h : n ∣ a - b) (k : n ∣ c - d) : n ∣ (a + c) - (b + d) := by
  have : (a + c) - (b + d) = (a - b) + (c - d) := by ring
  rw [this]
  exact dvd_add h k

theorem congruence_mul {n a b c d : ℤ} (h : n ∣ a - b) (k : n ∣ c - d) : n ∣ a * c - b * d := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := k
  refine ⟨x * c + b * y, ?_⟩
  calc a * c - b * d = (a - b) * c + b * (c - d) := by ring
    _ = n * x * c + b * (n * y) := by rw [hx, hy]
    _ = n * (x * c + b * y) := by ring

/-! ## Primes -/

theorem exists_prime_factor' {n : ℕ} (hn : n ≠ 1) : ∃ p, p.Prime ∧ p ∣ n := by
  exact ⟨n.minFac, Nat.minFac_prime hn, Nat.minFac_dvd n⟩

theorem infinitely_many_primes (N : ℕ) : ∃ p, N ≤ p ∧ p.Prime := by
  let p := Nat.minFac (N.factorial + 1)
  have hp : p.Prime := by
    apply Nat.minFac_prime
    have := Nat.factorial_pos N
    omega
  refine ⟨p, ?_, hp⟩
  by_contra h
  push_neg at h
  have h₁ : p ∣ N.factorial := (Nat.Prime.dvd_factorial hp).mpr h.le
  have h₂ : p ∣ N.factorial + 1 := Nat.minFac_dvd _
  have h₃ : p ∣ 1 := (Nat.dvd_add_right h₁).mp h₂
  exact hp.one_lt.ne' (Nat.dvd_one.mp h₃)

theorem prime_dvd_square {p a : ℕ} (hp : p.Prime) (h : p ∣ a ^ 2) : p ∣ a := by
  rw [pow_two] at h
  rcases hp.dvd_mul.mp h with h | h
  · exact h
  · exact h

theorem sqrt_two_not_rational : ¬ ∃ a b : ℕ, b ≠ 0 ∧ a.Coprime b ∧ a ^ 2 = 2 * b ^ 2 := by
  rintro ⟨a, b, hb, hab, h⟩
  have ha : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow ⟨b ^ 2, h⟩
  obtain ⟨c, rfl⟩ := ha
  have h' : b ^ 2 = 2 * c ^ 2 := by nlinarith
  have hb' : 2 ∣ b := Nat.prime_two.dvd_of_dvd_pow ⟨c ^ 2, h'⟩
  have h₂ : 2 ∣ Nat.gcd (2 * c) b := Nat.dvd_gcd (dvd_mul_right 2 c) hb'
  rw [hab] at h₂
  omega

theorem prime_odd {p : ℕ} (hp : p.Prime) (h : 2 < p) : Odd p := by
  rcases Nat.even_or_odd p with he | ho
  · have h₂ : 2 ∣ p := even_iff_two_dvd.mp he
    have h₃ : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h₂
    omega
  · exact ho

/-! ## Induction -/

theorem sum_of_odd (n : ℕ) : ∑ i ∈ range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, ih]
    ring

theorem sum_of_squares (n : ℕ) : 6 * ∑ i ∈ range (n + 1), i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

theorem geometric_sum (r : ℝ) (n : ℕ) : (r - 1) * ∑ i ∈ range n, r ^ i = r ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

theorem sum_powers_of_two (n : ℕ) : ∑ i ∈ range n, 2 ^ i + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    omega

theorem factorial_gt {n : ℕ} (hn : 4 ≤ n) : 2 ^ n < n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ, pow_succ]
    nlinarith

theorem three_dvd_cube_sub (n : ℕ) : 3 ∣ n ^ 3 + 2 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    use k + n ^ 2 + n + 1
    linarith [hk]

theorem sum_telescopes (a : ℕ → ℝ) (n : ℕ) : ∑ i ∈ range n, (a (i + 1) - a i) = a n - a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    ring

theorem recursion_formula {a : ℕ → ℕ} (h₀ : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n + 1) (n : ℕ) :
    a n + 1 = 2 ^ (n + 1) := by
  induction n with
  | zero => rw [h₀]; rfl
  | succ n ih =>
    calc a (n + 1) + 1 = 2 * a n + 1 + 1 := by rw [h]
      _ = 2 * (a n + 1) := by ring
      _ = 2 * 2 ^ (n + 1) := by rw [ih]
      _ = 2 ^ (n + 1 + 1) := by ring

/-! ## Quantifiers -/

theorem between_two {x y : ℝ} (h : x < y) : ∃ z, x < z ∧ z < y := by
  refine ⟨(x + y) / 2, ?_, ?_⟩
  · linarith
  · linarith

theorem no_smallest_positive : ¬ ∃ x : ℝ, 0 < x ∧ ∀ y > 0, x ≤ y := by
  rintro ⟨x, hx, h⟩
  have h₁ : 0 < x / 2 := by positivity
  have h₂ := h (x / 2) h₁
  linarith

theorem unique_solution (a b : ℝ) (ha : a ≠ 0) : ∃! x, a * x + b = 0 := by
  refine ⟨-b / a, ?_, ?_⟩
  · field_simp
    ring
  · intro y hy
    field_simp
    linarith

theorem square_eq_zero' {x : ℝ} (h : x ^ 2 = 0) : x = 0 := by
  by_contra hx
  have : 0 < x ^ 2 := by positivity
  linarith

theorem product_zero {a b : ℝ} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · left
    exact ha
  · right
    have : a⁻¹ * (a * b) = b := inv_mul_cancel_left₀ ha b
    rw [← this, h, mul_zero]

end Gallery
