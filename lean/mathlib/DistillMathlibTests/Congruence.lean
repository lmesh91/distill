import DistillMathlib

/-! # Steps by the rules of equality, and conditions that Lean fills in -/

open Filter

-- Lean makes up the lemma for `(fun x => f x + 1) = …` on the spot.
/-- info: distill theorem congruence in a sum
  Let f and g be functions from ℝ to ℝ.
  Suppose that for every x, f x = g x.
  Let s be a finite set of real numbers.
  Then ∑ x ∈ s, (f x + 1) = ∑ x ∈ s, (g x + 1).
proof
  It suffices to show that for every x ∈ s, f x + 1 = g x + 1.
  Let x ∈ s.
  It suffices to show that f x = g x.
  Since f y = g y for every y, f x = g x. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem congruence_in_a_sum (f g : ℝ → ℝ) (h : ∀ x, f x = g x) (s : Finset ℝ) :
    ∑ x ∈ s, (f x + 1) = ∑ x ∈ s, (g x + 1) := by
  congr! 2 with x hx
  exact h x

/-- info: distill theorem congruence leaves
  Let f be a function from ℝ to ℝ.
  Let a, b, and c be real numbers.
  Suppose that b + 0 = c.
  Then f (a + b) = f (a + c).
proof
  It suffices to show that b = c.
  We have b = b + 0 = c (by assumption). -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem congruence_leaves (f : ℝ → ℝ) (a b c : ℝ) (h : b + 0 = c) : f (a + b) = f (a + c) := by
  congr 2
  rw [← h, add_zero]

/-- info: distill theorem converted
  Let f be a function from ℝ to ℝ.
  Let a and b be real numbers.
  Suppose that f a = b.
  Let c be a real number.
  Suppose that c = a.
  Then f c + f c = b + b.
proof
  Since f a + f a = b + b, f a = b, and c = a, f c + f c = b + b. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem converted (f : ℝ → ℝ) (a b : ℝ) (h : f a = b) (c : ℝ) (hc : c = a) : f c + f c = b + b := by
  convert congrArg₂ (· + ·) h h

-- The `rfl` that `rw` tries at the end is no step.
/-- info: distill theorem rewritten twice
  Let s and t be sets of real numbers.
  Suppose that ¬s ⊆ t.
  Then ¬s ⊆ t.
proof
  Because ¬s ⊆ t, we have that there exists a ∈ s such that a ∉ t by Set.not_subset.
  Since there exists a ∈ s such that a ∉ t, ¬s ⊆ t. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem rewritten_twice (s t : Set ℝ) (h : ¬s ⊆ t) : ¬s ⊆ t := by
  rw [Set.not_subset] at h ⊢
  exact h

-- That a limit superior in `EReal` is bounded is not worth a word.
/-- info: distill theorem side condition
  Let u be a function from ℕ to EReal.
  Let a be an element of EReal.
  Suppose that for every b < a, ∃ᶠ (n) in atTop, b ≤ u n.
  Then a ≤ limsup u atTop.
proof
  By Filter.le_limsup_iff', it suffices to show that for every y < a, ∃ᶠ (a) in atTop, y ≤ u a.
  Therefore, for every y < a, ∃ᶠ (a) in atTop, y ≤ u a. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem side_condition (u : ℕ → EReal) (a : EReal) (h : ∀ b < a, ∃ᶠ n in atTop, b ≤ u n) :
    a ≤ limsup u atTop := by
  rw [le_limsup_iff']
  exact h

/-- info: distill theorem eventually by a method
  Let f be a function from ℕ to ℝ.
  Suppose that ∀ᶠ (n) in atTop, 1 < f n.
  Then ∀ᶠ (n : ℕ) in atTop, 0 < f n.
proof
  We show that ∀ᶠ (n) in atTop, 0 < f n.
    We have that for every n, if 1 < f n then 0 < f n by linear arithmetic.
    Since ∀ᶠ (n) in atTop, 1 < f n, and for every n, if 1 < f n then 0 < f n, ∀ᶠ (n) in atTop, 0 < f n. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem eventually_by_a_method (f : ℕ → ℝ) (h : ∀ᶠ n in atTop, 1 < f n) : ∀ᶠ n in atTop, 0 < f n := by
  filter_upwards [h] with n h1 using by linarith

/-- info: distill theorem eventually equal
  Let f, g, and h be functions from ℕ to ℝ.
  Suppose that f =ᶠ[atTop] g.
  Suppose that g = h.
  Then f =ᶠ[atTop] h.
proof
  We have f =ᶠ[atTop] g (by assumption) = h (by assumption). -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem eventually_equal {f g h : ℕ → ℝ} (hf : f =ᶠ[atTop] g) (hg : g = h) : f =ᶠ[atTop] h :=
  calc f =ᶠ[atTop] g := by filter_upwards [hf] with n hn using hn
    _ = h := hg

-- One case is settled in the term, and the other one is left.
/-- info: distill theorem one case left
  Let α be a linearly ordered set.
  Let a, b, and c be elements of α.
  Suppose that if min a b = a then a ≤ c.
  Suppose that b ≤ c.
  Then min a b ≤ c.
proof
  We have that min a b = a or min a b = b by min_choice.
  We show that if min a b = b then min a b ≤ c.
    Suppose that min a b = b.
    We show that min a b ≤ c.
      Because min a b = b, we have that min a b ≤ b.
      Since b ≤ c and min a b ≤ b, min a b ≤ c.
  Since min a b = a or min a b = b, it suffices to show that if min a b = a then min a b ≤ c.
  Suppose that min a b = a.
  Since min a b = a, it suffices to show that a ≤ c.
  Since min a b = a, and if min a b = a then a ≤ c, a ≤ c. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem one_case_left {α : Type*} [LinearOrder α] (a b c : α) (h : a ⊓ b = a → a ≤ c) (k : b ≤ c) :
    a ⊓ b ≤ c := by
  refine (min_choice a b).elim (fun e => ?_) (fun e => e.le.trans k)
  rw [e]
  exact h e

-- `skip` does nothing, and nothing marks `Nat.bitCasesOn` as an eliminator.
/-- info: distill theorem bits
  Let n be a natural number.
  Then n % 2 = n.bodd.toNat.
proof
  Let b and m be such that n = Nat.bit b m.
  We consider two cases for b.
  In the case where b = false:
    By simplification, Nat.bit false m % 2 = (Nat.bit false m).bodd.toNat.
  In the case where b = true:
    By simplification, Nat.bit true m % 2 = (Nat.bit true m).bodd.toNat. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem bits (n : ℕ) : n % 2 = n.bodd.toNat := by
  skip
  cases n using Nat.bitCasesOn with
  | bit b m => cases b <;> simp

-- The induction hypothesis is used by a method.
/-- info: distill theorem by equations
  For every natural number n, n.bodd = (1 &&& n != 0).
proof
  Let n be a natural number.
  We proceed by induction on n.
  Base case:
    By definition, Nat.bodd 0 = (1 &&& 0 != 0).
  Base case:
    By definition, Nat.bodd 1 = (1 &&& 1 != 0).
  Inductive step:
    Suppose that the claim holds for n'.
    Since n'.bodd = (1 &&& n' != 0), (n' + 2).bodd = (1 &&& n' + 2 != 0) by simplification. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem by_equations : ∀ n, Nat.bodd n = (1 &&& n != 0)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by simpa using by_equations n

/-- info: distill theorem both negated
  Let a, b, c, and d be real numbers.
  Suppose that ¬(a ≤ b ∧ 0 < a) ↔ d < c.
  Then a ≤ b and 0 < a if and only if c ≤ d.
proof
  It suffices to show that a ≤ b → a ≤ 0 ↔ d < c.
  Since ¬(a ≤ b ∧ 0 < a) ↔ d < c, a ≤ b → a ≤ 0 ↔ d < c. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem both_negated (a b c d : ℝ) (h : ¬(a ≤ b ∧ 0 < a) ↔ d < c) : a ≤ b ∧ 0 < a ↔ c ≤ d := by
  contrapose!
  rw [← h, not_and, not_lt]

/-- info: distill theorem casts
  Let n and k be natural numbers.
  Suppose that n = 2 * k.
  Then (↑n : ℝ) = 2 * ↑k or (↑n : ℤ) = 1.
proof
  By the rules for casts, it suffices to show that n = 2 * k or n = 1.
  Since n = 2 * k, n = 2 * k or n = 1. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem casts (n k : ℕ) (h : n = 2 * k) : (n : ℝ) = 2 * k ∨ (n : ℤ) = 1 := by
  norm_cast
  exact Or.inl h
