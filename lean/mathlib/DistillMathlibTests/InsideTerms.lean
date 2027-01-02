import DistillMathlib

/-! # Tactics inside a term, whose proof says nothing by itself -/

/-- info: distill theorem inside a term
  Let s and t be sets of real numbers.
  Then (∀ x, x ∈ s → x ∈ t) ↔ ∀ x, x ∈ s → x + 0 ∈ t.
proof
  We show both directions.
  First, we show that if for every x ∈ s, x ∈ t, then for every x ∈ s, x + 0 ∈ t.
    Suppose that for every y ∈ s, y ∈ t.
    Let x ∈ s.
    Because x ∈ s, and for every y ∈ s, y ∈ t, we have that x ∈ t.
    It suffices to show that x + 0 = x.
    By simplification, x + 0 = x.
  Next, we show that if for every x ∈ s, x + 0 ∈ t, then for every x ∈ s, x ∈ t.
    Suppose that for every y ∈ s, y + 0 ∈ t.
    Let x ∈ s.
    Because x ∈ s, and for every y ∈ s, y + 0 ∈ t, we have that x + 0 ∈ t.
    It suffices to show that x = x + 0.
    By simplification, x = x + 0. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem inside_a_term (s t : Set ℝ) : (∀ x ∈ s, x ∈ t) ↔ ∀ x ∈ s, x + 0 ∈ t :=
  Iff.intro
    (fun g x hx => by
      convert g x hx
      simp)
    (fun g x hx => by
      convert g x hx <;> simp)

-- A part of a theorem that takes a proof of its own is shown first.
/-- info: distill theorem long part
  Let a and b be real numbers.
  Let f be a function from ℝ to ℝ.
  Suppose that for every x, f x = a.
  Suppose that for every x, b ≤ f x.
  Suppose that f 0 ≤ b.
  Then a = b.
proof
  By antisymmetry, since for every x, f x = a, and for every x, b ≤ f x, it suffices to show that a ≤ b.
  Since f x = a for every x, it suffices to show that f 0 ≤ b.
  Therefore, f 0 ≤ b. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem long_part (a b : ℝ) (f : ℝ → ℝ) (h : ∀ x, f x = a) (k : ∀ x, b ≤ f x) (l : f 0 ≤ b) : a = b := by
  refine le_antisymm ?_ (by
    have m := k 1
    rw [h] at m
    exact m)
  rw [← h 0]
  exact l

-- The proof after `by` is under the binder of `suffices`, where its variables are bound.
/-- info: distill theorem under a binder
  Let a and b be real numbers.
  If |a - b| ≤ 1 / 10 then |a - b| ≤ 1 / 5.
proof
  Suppose that |a - b| ≤ 1 / 10.
  We show that if |a - b| ≤ 1 / 10 + 0 then |a - b| ≤ 1 / 5.
    Suppose that |a - b| ≤ 1 / 10 + 0.
    Because |a - b| ≤ 1 / 10 + 0 and |a - b| ≤ 1 / 10, we have that |a - b| ≤ 1 / 10.
    Since |a - b| ≤ 1 / 10, |a - b| ≤ 1 / 5 by linear arithmetic.
  It suffices to show that |a - b| ≤ 1 / 10 + 0.
  Since |a - b| ≤ 1 / 10, |a - b| ≤ 1 / 10 + 0 by simplification. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem under_a_binder (a b : ℝ) : |a - b| ≤ 1 / 10 → |a - b| ≤ 1 / 5 := by
  intro k
  suffices |a - b| ≤ 1 / 10 + 0 by
    norm_num1 at *
    linarith
  simpa using k

-- What `omega` proves here is only a part of the reason.
/-- info: distill theorem part of the reason
  Let n be a natural number.
  Let f be a function from ℕ to ℕ.
  Suppose that for every y > 0, f y = y.
  Suppose that n ≠ 0.
  Then f n = n.
proof
  Because n ≠ 0, and for every y > 0, f y = y, we have that f n = n.
  Therefore, f n = n. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem part_of_the_reason (n : ℕ) (f : ℕ → ℕ) (k : ∀ n > 0, f n = n) (h : n ≠ 0) : f n = n := by
  have := k n (by omega)
  exact this

-- The second and the third case have no block, and are said all the same.
/-- info: distill theorem cases without blocks
  Let a, b, and c be natural numbers.
  Let f be a function from ℕ to ℕ.
  Suppose that a = 1 or b = 1 or c = 1.
  Suppose that for every n, f n = 1.
  Then f (a * b * c) * 1 = 1.
proof
  Since a = 1 or b = 1 or c = 1, we consider three cases.
  In the case where a = 1:
    Since f n = 1 for every n, f (a * b * c) * 1 = 1 by simplification.
  In the case where b = 1:
    It suffices to show that f (a * b * c) = 1.
    Since f n = 1 for every n, f (a * b * c) = 1.
  In the case where c = 1:
    Because f n = 1 for every n, we have that f (a * b * c) = 1.
    Since f (a * b * c) = 1, f (a * b * c) * 1 = 1. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem cases_without_blocks (a b c : ℕ) (f : ℕ → ℕ) (h : a = 1 ∨ b = 1 ∨ c = 1) (hf : ∀ n, f n = 1) :
    f (a * b * c) * 1 = 1 := by
  rcases h with h | h | h
  · simp [hf]
  rw [mul_one]
  exact hf _
  have := hf (a * b * c)
  rw [this]

-- The type of `p` has a `match` in it, which has nothing to do with the proof.
/-- info: distill theorem match in a type
  Let α be a preordered set.
  Let p be an element of LTSeries α.
  Let x be an element of α.
  Suppose that x = RelSeries.head p.
  Then RelSeries.head p = x.
proof
  Since x = RelSeries.head p, RelSeries.head p = x. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem match_in_a_type {α : Type} [Preorder α] (p : LTSeries α) (x : α) (e : x = p.head) : p.head = x := by
  rw [e]

/-- info: distill theorem composed
  Let f be a function from ℝ to ℝ.
  Suppose that f is continuous.
  Then fun x => Real.sin (f x) * x ^ 2 + 1 is continuous.
proof
  Since f is continuous, fun x => Real.sin (f x) * x ^ 2 + 1 is continuous by the rules for composed functions. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem composed (f : ℝ → ℝ) (h : Continuous f) : Continuous fun x => Real.sin (f x) * x ^ 2 + 1 := by
  fun_prop
