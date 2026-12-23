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
