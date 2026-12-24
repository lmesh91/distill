import Tests.WaysThroughAProofLib

/-! Proofs with a mistake, which has to be reported on a line of the proof. -/

namespace Distill.Tests.WaysThroughAProof

run_cmd below header do
  rejects "an equation that is not enough" "theorem t (g : ℕ → ℕ) (h0 : g 0 = 2) (h1 : ∀ n, n ≠ 0 → g n > 5) (n : ℕ) : g n ≥ 3 := by
  If n = 0, then g n = 2. Otherwise, g n > 5." "This case is not finished"
  rejects "a property that was not shown" "theorem t : ∃ f : ℤ → ℤ, Function.Surjective f ∧ f 0 = 4 := by
  Define f : ℤ → ℤ by f(x) = x + 4.
  We show that f is surjective. Let y ∈ ℤ. Then f(y - 4) = y." "f 0 = 4"
  rejects "one case of a union" "theorem t (A B C : Set α) (x : α) (h : x ∈ (A \\ C) ∪ (B \\ C)) : x ∈ (A ∪ B) \\ C := by
  If x ∈ A \\ C, then x ∈ A and x ∉ C, so x ∈ (A ∪ B) \\ C." "not finish"
  rejects "nothing before otherwise" "theorem t (P Q : Prop) (h : P) : Q := by
  Otherwise, Q." "not clear what the other case is"
  rejects "the other case is false" "theorem t (n : ℤ) : Even n := by
  If n is even, then n is even. Otherwise, n is even." "cannot see that this follows"
  rejects "the first case is not finished" "theorem t (n : ℤ) : Even (n * n + n) := by
  If n is even, then n = 2 * k for some integer k.
  Otherwise, n = 2 * k + 1 for some integer k. Then n * n + n = 2 * (2 * k * k + 3 * k + 1), which is even." "This case is not finished"
  rejects "only one case goes on" "theorem t (n : ℤ) : Even (n * n - n) := by
  If n is even, then n = 2 * k for some integer k. Then n * n - n = 2 * (2 * k * k - k), which is even." "not finish"
  rejects "a strong induction without a start" "theorem t (P : ℕ → Prop) (hs : ∀ n, P n → P (n + 1)) : ∀ n, P n := by
  We proceed by strong induction on n. By the inductive hypothesis, P n." "cannot see that this follows"
  rejects "a strong induction that supposes what it shows" "theorem t (P : ℕ → Prop) (hs : ∀ n, P n → P (n + 1)) : ∀ n, P n := by
  We proceed by strong induction on n. Assume that P m holds for all m ≤ n. Then P n." "it is not given that"
  rejects "a strong induction on an integer" "theorem t (P : ℤ → Prop) (hs : ∀ n, P n) : ∀ n, P n := by
  We proceed by strong induction on n." "natural number"
  rejects "the base case is false" "theorem t (a : ℕ → ℕ) (h : a 0 = 1) (hs : ∀ n, a (n + 1) = a n + 2) : ∀ n, a n = 2 * n := by
  We use induction on n. Then a 0 = 1.
  Assume the claim holds for k. Then a (k + 1) = a k + 2 = 2 * k + 2 = 2 * (k + 1)." "This case is not finished"
  rejects "a part of the definition is missing" "theorem t (f : ℤ → ℤ) (h : ∀ x, f x = 2 * x) : Bijective f := by
  Injective: Suppose f a = f b. Then 2 * a = 2 * b, so a = b." "left to show that 'f' is surjective"
  rejects "a function that does not work" "theorem t : ∃ f : ℤ → ℤ, Bijective f := by
  Define f : ℤ → ℤ by f(x) = x * x.
  We show that f is bijective. Injective: Suppose f(a) = f(b). Then a * a = b * b, so a = b." "cannot see that this follows"
  rejects "a function that uses itself" "theorem t : ∃ f : ℤ → ℤ, Bijective f := by
  Define f : ℤ → ℤ by f(x) = f(x) + 1." "uses f to define it"
  rejects "nobody is meant by their" "distill example
  Then their sum is even.
proof
  Then 1 = 1." "not clear which two objects"
  rejects "three objects and their" "distill example
  Let a, b, and c be integers. Then their sum is even.
proof
  Then 1 = 1." "not clear which two objects"
  rejects "the same for something else" "theorem t (a b c : ℤ) (h : Odd a) : Odd (c * c) := by
  Since a is odd, a * a is odd. The same holds for c." "cannot see that this follows"
  rejects "the same with two objects" "theorem t (a b c : ℤ) (h : Odd a) (k : Odd b) : Odd (c * c) := by
  Then a + b is even. The same holds for c." "takes the place of"
  rejects "the parity of a product" "theorem t (a b : ℤ) (h : Odd a) (k : Odd b) : Even (a * b) := by
  Since a and b are odd, a * b is even." "cannot see that this follows"
  rejects "a property that is not known" "theorem t (R : α → α → Prop) (ht : Transitive R) (a b : α) (h : R a b) : R b a := by
  Since R a b, symmetry gives R b a." "symmetry"
  rejects "a composition in either order" "theorem t (f g : ℤ → ℤ) (h : Function.Injective f) (k : Function.Injective g) : Function.Injective (g ∘ f) := by
  Then the composition of f and g is injective." "can mean"

end Distill.Tests.WaysThroughAProof
