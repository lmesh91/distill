import Tests.WaysThroughAProofLib

/-! Proofs that are right. -/

namespace Distill.Tests.WaysThroughAProof

run_cmd below header do
  accepts "otherwise" "theorem t (n : ℤ) : Even (n * n + n) := by
  If n is even, then n = 2 * k for some integer k, so n * n + n = 2 * (2 * k * k + k) is even.
  Otherwise, n is odd, so n = 2 * k + 1 for some integer k. Then n * n + n = 2 * (2 * k * k + 3 * k + 1), which is even."
  accepts "otherwise, after two cases" "theorem t (P : ℕ → Prop) (h0 : P 0) (h1 : P 1) (h2 : ∀ n, 2 ≤ n → P n) (n : ℕ) : P n := by
  If n = 0, then P n. If n = 1, then P n.
  Otherwise, n ≥ 2, so P n."
  accepts "a case that goes on for several sentences" "theorem t (n : ℤ) : Even (n * n - n) := by
  If n is even, then n = 2 * k for some integer k. Then n * n - n = 2 * (2 * k * k - k), which is even.
  If not, n = 2 * k + 1 for some integer k. Then n * n - n = 2 * (2 * k * k + k), which is even."
  accepts "strong induction" "theorem t (P : ℕ → Prop) (h0 : P 0) (h1 : P 1) (hs : ∀ n, P n → P (n + 2)) : ∀ n, P n := by
  We proceed by strong induction on n. Suppose that P m holds for all m < n.
  If n = 0, then P n holds. If n = 1, then P n holds.
  Otherwise n ≥ 2, so P (n - 2) by the inductive hypothesis. Therefore P n."
  accepts "a strong induction whose assumption is said in other words" "theorem t (hc : ∀ n : ℕ, 2 ≤ n → ¬ Prime n → ∃ a b, n = a * b ∧ 2 ≤ a ∧ a < n) : ∀ n : ℕ, n ≥ 2 → ∃ p, Prime p ∧ p ∣ n := by
  We use strong induction on n.
  Let n ≥ 2, and assume that every natural number m with 2 ≤ m and m < n has a prime divisor.
  If n is prime, then n is a prime divisor of n.
  Otherwise, n = a * b for some natural numbers a and b with 2 ≤ a and a < n.
  By the inductive hypothesis, there is a prime p such that p ∣ a. Then p ∣ n."
  accepts "an induction without headings" "theorem t (a : ℕ → ℕ) (h : a 0 = 0) (hs : ∀ n, a (n + 1) = a n + 2) : ∀ n, a n = 2 * n := by
  We use induction on n. For n = 0, the statement is true.
  Assume the claim holds for k. Then a (k + 1) = a k + 2 = 2 * k + 2 = 2 * (k + 1).
  This completes the proof."
  accepts "the parts of a definition" "theorem t (f : ℤ → ℤ) (h : ∀ x, f x = x + 3) : Bijective f := by
  Injective: Suppose f a = f b. Then a + 3 = b + 3, so a = b.
  Surjective: Let y ∈ ℤ. Then f (y - 3) = y - 3 + 3 = y."
  accepts "the parts of a definition, announced" "theorem t (f : ℤ → ℤ) (h : ∀ x, f x = 5 - x) : Bijective f := by
  To see that f is injective, suppose f a = f b. Then 5 - a = 5 - b, so a = b.
  Next we show that f is surjective. Let y ∈ ℤ. Then f (5 - y) = y.
  Therefore f is bijective."
  accepts "a function that the proof defines" "theorem t : ∃ f : ℤ → ℤ, Bijective f := by
  Define f : ℤ → ℤ by f(n) = n + 1. We show that f is bijective.
  Injectivity: Suppose f(a) = f(b). Then a + 1 = b + 1, so a = b.
  Surjectivity: Let b ∈ ℤ. Then f(b - 1) = b."
  accepts "objects without names" "distill example
  The product of an even integer and an odd integer is even.
proof
  Let a be an even integer and b an odd integer. Then a = 2 * k for some integer k.
  So a * b = 2 * (k * b), which is even."
  accepts "two objects without names" "distill example
  The product of two odd integers is odd.
proof
  Let m and n be odd integers. Then there exist integers k and l such that m = 2 * k + 1 and n = 2 * l + 1.
  It follows that m * n = 4 * k * l + 2 * k + 2 * l + 1 = 2 * (2 * k * l + k + l) + 1 is odd."

end Distill.Tests.WaysThroughAProof
