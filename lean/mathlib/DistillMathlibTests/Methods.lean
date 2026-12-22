import DistillMathlib

/-! # Tactics that Mathlib brings, as reasons -/

open Distill.English

/-- info: distill theorem sum pos
  Let x and y be real numbers.
  Suppose that x < y and 0 < x.
  Then 0 < x + y.
proof
  Since x < y and 0 < x, 0 < x + y by linear arithmetic. -/
#guard_msgs (info, drop warning) in
explain in
theorem sum_pos {x y : ℝ} (h : x < y) (k : 0 < x) : 0 < x + y := by linarith

/-- info: distill theorem square nonneg
  Let x be a real number.
  Then 0 ≤ (x - 1) ^ 2.
proof
  Therefore, 0 ≤ (x - 1) ^ 2 by positivity. -/
#guard_msgs (info, drop warning) in
explain in
theorem square_nonneg {x : ℝ} : 0 ≤ (x - 1) ^ 2 := by positivity

/-- info: distill theorem square of sum
  Let x and y be real numbers.
  Then (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2.
proof
  Therefore, (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 by algebra. -/
#guard_msgs (info, drop warning) in
explain in
theorem square_of_sum {x y : ℝ} : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by ring

/-- info: distill theorem two thirds
  Then (2 : ℝ) / 3 < 1.
proof
  Therefore, (2 : ℝ) / 3 < 1 by numerical computation. -/
#guard_msgs (info, drop warning) in
explain in
theorem two_thirds : (2 : ℝ) / 3 < 1 := by norm_num

/-- info: distill theorem squares increase
  Let x and y be real numbers.
  Suppose that 0 < x and x < y.
  Then x ^ 2 < y ^ 2.
proof
  Since 0 < x and x < y, x ^ 2 < y ^ 2 by nonlinear arithmetic. -/
#guard_msgs (info, drop warning) in
explain in
theorem squares_increase {x y : ℝ} (h : 0 < x) (k : x < y) : x ^ 2 < y ^ 2 := by nlinarith

/-- info: distill theorem other case
  Let p and q be propositions.
  Suppose that p ∨ q and ¬p.
  Then q.
proof
  Since p ∨ q and ¬p, q by logic. -/
#guard_msgs (info, drop warning) in
explain in
theorem other_case {p q : Prop} (h : p ∨ q) (k : ¬ p) : q := by tauto

/-- info: distill theorem add one le
  Let x and y be real numbers.
  Suppose that x ≤ y.
  Then x + 1 ≤ y + 1.
proof
  Since x ≤ y, x + 1 ≤ y + 1 by monotonicity. -/
#guard_msgs (info, drop warning) in
explain in
theorem add_one_le {x y : ℝ} (h : x ≤ y) : x + 1 ≤ y + 1 := by gcongr

/-- info: distill theorem div self real
  Let x be a real number.
  Suppose that x ≠ 0.
  Then x / x = 1.
proof
  Since x ≠ 0, x / x = 1 by clearing denominators. -/
#guard_msgs (info, drop warning) in
explain in
theorem div_self_real {x : ℝ} (h : x ≠ 0) : x / x = 1 := by field_simp
-- Not read back yet: "triangle inequality" has several meanings, and only one of them fits.

/-- info: distill theorem dist two
  Let r be a real number.
  Let inst : MetricSpace X.
  Let x, y, and z : X.
  Suppose that dist x y < r and dist y z < r.
  Then dist x z < 2 * r.
proof
  We have that dist x z ≤ dist x y + dist y z by triangle inequality.
  Since dist x y < r, dist y z < r, and dist x z ≤ dist x y + dist y z, dist x z < 2 * r by linear arithmetic. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem dist_two {X : Type*} [MetricSpace X] {x y z : X} {r : ℝ} (h : dist x y < r)
    (k : dist y z < r) : dist x z < 2 * r := by
  have t : dist x z ≤ dist x y + dist y z := dist_triangle x y z
  linarith

/-- info: distill theorem even sq
  Let n be an integer.
  Suppose that Even n.
  Then Even (n ^ 2).
proof
  This step is proved in Lean (by obtain); no English explanation is available. Goal before: Even (n ^ 2). Goal after: Even (n ^ 2).
  We show that Even (n ^ 2).
    This step is proved in Lean (by term); no English explanation is available. Goal before: n ^ 2 = 2 * k ^ 2 + 2 * k ^ 2 (closed).
    Since n ^ 2 = 2 * k ^ 2 + 2 * k ^ 2, Even (n ^ 2) by the definition of even. -/
#guard_msgs (info, drop warning) in
explain (partial) in
theorem even_sq {n : ℤ} (h : Even n) : Even (n ^ 2) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨2 * k ^ 2, by rw [hk]; ring⟩

/-- info: distill theorem inter of subset
  Let s and t : Set ℕ.
  Suppose that s ⊆ t.
  Then s ∩ t = s.
proof
  Since s ⊆ t, s ∩ t = s by automation. -/
#guard_msgs (info, drop warning) in
explain in
theorem inter_of_subset {s t : Set ℕ} (h : s ⊆ t) : s ∩ t = s := by aesop
