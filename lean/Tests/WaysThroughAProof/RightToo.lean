import Tests.WaysThroughAProofLib

/-! More proofs that are right. -/

namespace Distill.Tests.WaysThroughAProof

run_cmd below header do
  accepts "their and both" "distill example
  Let m and n be even integers. Then m * n and m + n are even.
proof
  Write m = 2 * a and n = 2 * b with a, b ∈ ℤ.
  Then their product is 2 * (2 * a * b), and their sum is 2 * (a + b). Hence both are even."
  accepts "their, said of the same objects again" "distill example
  Let m and n be integers. If they are both odd, then their product is odd.
proof
  Suppose m and n are odd. Then m = 2 * a + 1 and n = 2 * b + 1 for some integers a and b.
  So their product is 2 * (2 * a * b + a + b) + 1. Hence it is odd."
  accepts "the same for another object" "distill example
  Let a and b be odd integers. Then a * a - b * b is even.
proof
  Since a is odd, a * a is odd. The same holds for b.
  The difference of two odd integers is even, so a * a - b * b is even."
  accepts "a property as the reason" "theorem t (R : α → α → Prop) (hs : Symmetric R) (ht : Transitive R) (a b c : α) (h : R a b) (k : R c b) : R a c := by
  Since R c b, symmetry gives R b c. Since R a b and R b c, transitivity gives R a c."
  accepts "congruence" "distill example
  Let a, b, c, d, and n be integers. If a ≡ b (mod n) and c ≡ d (mod n), then a + c ≡ b + d (mod n).
proof
  Suppose a ≡ b (mod n) and c ≡ d (mod n). Then a - b = n * k and c - d = n * l for some integers k and l.
  Then (a + c) - (b + d) = (a - b) + (c - d) = n * k + n * l = n * (k + l).
  Therefore n divides (a + c) - (b + d), that is, a + c ≡ b + d (mod n)."
  accepts "what kind of object comes last" "distill example
  Let ε > 0 be a natural number. Then for every natural number δ, if δ > ε, then δ ≥ 2.
proof
  Let δ be a natural number. Suppose δ > ε. Then δ ≥ 2."
  accepts "a known object with its kind" "theorem t : ∀ ε : ℕ, ε > 0 → ε ≥ 1 := by
  Let ε > 0 be a natural number. Then ε ≥ 1."
  accepts "the cases of a union, one sentence each" "theorem t (A B C : Set α) (x : α) (h : x ∈ (A \\ C) ∪ (B \\ C)) : x ∈ (A ∪ B) \\ C := by
  If x ∈ A \\ C, then x ∈ A and x ∉ C, so x ∈ (A ∪ B) \\ C.
  If x ∈ B \\ C, then x ∈ B and x ∉ C, so x ∈ (A ∪ B) \\ C."
  accepts "a function with two properties" "theorem t : ∃ f : ℤ → ℤ, Function.Surjective f ∧ f 0 = 4 := by
  Define f : ℤ → ℤ by f(x) = x + 4. Then f 0 = 4.
  We show that f is surjective. Let y ∈ ℤ. Then f(y - 4) = y."
  accepts "a case that ends with an equation" "theorem t (g : ℕ → ℕ) (h0 : g 0 = 3) (h1 : ∀ n, n ≠ 0 → g n > 5) (n : ℕ) : g n ≥ 3 := by
  If n = 0, then g n = 3. Otherwise, g n > 5."
  accepts "objects a and b" "theorem t (f : ℤ → ℤ) (h : ∀ x, f x = 4 - x) : Function.Injective f := by
  Let a, b ∈ ℤ and suppose f(a) = f(b). Then 4 - a = 4 - b. Hence a = b."

end Distill.Tests.WaysThroughAProof
