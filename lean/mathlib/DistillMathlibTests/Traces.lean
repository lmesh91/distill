import DistillMathlib

/-! # What Mathlib's tactics did, and proofs by rewriting -/

/-- info: Since x < y and 2 * y < 3, x < 4 by linear arithmetic.
  Suppose that 4 ≤ x.
  Adding 2 times x < y, 2 * y < 3, and 2 times 4 ≤ x gives a contradiction. -/
#guard_msgs (info, drop warning) in
explain (opened) in
theorem below_four {x y : ℝ} (h : x < y) (k : 2 * y < 3) : x < 4 := by linarith

/-- info: Since 2 * x = 6, x = 3 by linear arithmetic.
  Suppose that x < 3.
  Adding 2 * x = 6 and 2 times x < 3 gives a contradiction.
  Suppose that 3 < x.
  Adding 2 * x = 6 and 2 times 3 < x gives a contradiction. -/
#guard_msgs (info, drop warning) in
explain (opened) in
theorem half {x : ℝ} (h : 2 * x = 6) : x = 3 := by linarith

/-- info: Therefore, 2 * x * y ≤ x ^ 2 + y ^ 2 by nonlinear arithmetic.
  Suppose that x ^ 2 + y ^ 2 < 2 * x * y.
  Adding 0 ≤ (x - y) ^ 2 and x ^ 2 + y ^ 2 < 2 * x * y gives a contradiction. -/
#guard_msgs (info, drop warning) in
explain (opened) in
theorem two_squares {x y : ℝ} : 2 * x * y ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x - y)]

/-- info: Therefore, (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 by algebra.
  We have (x + y) ^ 2 = x * y * 2 + x ^ 2 + y ^ 2 = x ^ 2 + 2 * x * y + y ^ 2. -/
#guard_msgs (info, drop warning) in
explain (opened) in
theorem square_of_sum {x y : ℝ} : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by ring

/-- info: Since 0 ≤ x and 0 < y, 0 ≤ x * y + y ^ 2 by positivity.
  By le_of_lt, Right.add_pos_of_nonneg_of_pos, mul_nonneg, and pow_pos, since 0 ≤ x and 0 < y, 0 ≤ x * y + y ^ 2. -/
#guard_msgs (info, drop warning) in
explain (opened) in
theorem sum_nonneg {x y : ℝ} (h : 0 ≤ x) (k : 0 < y) : 0 ≤ x * y + y ^ 2 := by positivity

/-- info: Therefore, (a * b)⁻¹ * a = b⁻¹ by simplification.
  We have (a * b)⁻¹ * a = b⁻¹ * a⁻¹ * a (by mul_inv_rev) = b⁻¹ * (a⁻¹ * a) (by associativity) = b⁻¹ * 1 (by inv_mul_cancel) = b⁻¹ (by mul_one). -/
#guard_msgs (info, drop warning) in
explain (opened) in
theorem by_simp {G : Type*} [Group G] (a b : G) : (a * b)⁻¹ * a = b⁻¹ := by simp [mul_assoc]

/-- info: We have (a * b)⁻¹ * a = b⁻¹ * a⁻¹ * a (by mul_inv_rev) = b⁻¹ * (a⁻¹ * a) (by associativity) = b⁻¹ * 1 (by inv_mul_cancel) = b⁻¹ (by mul_one). -/
#guard_msgs (info, drop warning) in
explain (opened) in
theorem by_rw {G : Type*} [Group G] (a b : G) : (a * b)⁻¹ * a = b⁻¹ := by
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]

/-- info: We have a * a = b * b (since a = b) ≤ c * c (by nonlinear arithmetic, since a = b, b ≤ c, and 0 ≤ a).
  Suppose that c * c < b * b.
  Adding c * c < b * b, 2 times a = b, 2 times b ≤ c, 0 ≤ (b - c) * (b - c), and 2 times 0 ≤ (b - c) * (0 - a) gives a contradiction. -/
#guard_msgs (info, drop warning) in
explain (opened) in
theorem by_calc {a b c : ℝ} (h : a = b) (k : b ≤ c) (l : 0 ≤ a) : a * a ≤ c * c := by
  calc a * a = b * b := by rw [h]
    _ ≤ c * c := by nlinarith

/-- info: By commutativity of intersection, it suffices to show that u ∩ s ⊆ t.
  We have s ∩ u ⊆ t ↔ u ∩ s ⊆ t (by commutativity of intersection).
Let x ∈ u ∩ s.
We show that x ∈ t.
  Because x ∈ u ∩ s, we have that x ∈ s by the definition of intersection.
  Since s ⊆ t and x ∈ s, x ∈ t by the definition of subset. -/
#guard_msgs (info, drop warning) in
explain (opened) in
theorem inter_within {α : Type*} {s t u : Set α} (h : s ⊆ t) : s ∩ u ⊆ t := by
  rw [Set.inter_comm]
  exact fun x hx => h hx.2

-- A tactic that no reader knows keeps its secrets out of the text.
/-- info: By clearing denominators, since x ≠ 0, it suffices to show that (1 + 1 : ℝ) = 2.
Therefore, (1 + 1 : ℝ) = 2 by numerical computation. -/
#guard_msgs (info, drop warning) in
explain (opened) in
theorem cleared {x : ℝ} (h : x ≠ 0) : x / x + 1 = 2 := by
  field_simp
  norm_num
