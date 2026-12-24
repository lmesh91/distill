import Tests.CodeViewLib

/-!
# More ways to go through a proof

Strong induction, "otherwise", the parts that a definition has, functions that a proof defines, statements about objects
without names, and "their", "both", "it" and "the same". Each of the first proofs has to check without a warning, and
its Lean has to check by itself. Each of the others has a mistake that has to be reported on a line of the proof.
-/

namespace Distill.Tests.WaysThroughAProof

open Lean Elab Command Distill

private def header := "open Distill Distill.Set Distill.English
notation \"ℤ\" => Int
notation \"ℕ\" => Nat
set_option linter.unusedVariables false
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p
def Congruent (n a b : Int) : Prop := n ∣ a - b
notation:50 a \" ≡ \" b \" (mod \" n \")\" => Congruent n a b
def Even (n : Int) : Prop := ∃ k, n = 2 * k
def Odd (n : Int) : Prop := ∃ k, n = 2 * k + 1
def Reflexive (R : α → α → Prop) : Prop := ∀ x, R x x
def Symmetric (R : α → α → Prop) : Prop := ∀ x y, R x y → R y x
def Transitive (R : α → α → Prop) : Prop := ∀ x y z, R x y → R y z → R x z
def Bijective (f : α → β) : Prop := Function.Injective f ∧ Function.Surjective f
distill adjective Even \"even\"
distill adjective Odd \"odd\"
attribute [distill_name congruent] Congruent
distill adjective Prime \"prime\"
distill noun Prime \"prime[ number]\"
distill noun Function.Injective \"injection\"
distill noun Bijective \"bijection\"
distill adjective Reflexive \"reflexive\"
distill adjective Symmetric \"symmetric\"
distill adjective Transitive \"transitive\"
distill adjective Bijective \"bijective\"
"

private def rejects (name proof why : String) : CommandElabM Unit := do
  let state := { Command.mkState (← getEnv) {} {} with infoState := { enabled := true } }
  let s ← liftIO <| IO.processCommands (Parser.mkInputContext (header ++ proof) "ways.lean") {} state
  let first := (header.splitOn "\n").length + 1
  let found ← liftIO <| s.commandState.messages.toList.filterMapM fun m => do
    if m.severity == .information || m.pos.line < first then return none
    return some (← m.toString)
  unless found.any fun m => (m.splitOn why).length > 1 do throwError "[{name}] should say '{why}': {found}"

private def accepts (name proof : String) : CommandElabM Unit := do
  let state := { Command.mkState (← getEnv) {} {} with infoState := { enabled := true } }
  let s ← liftIO <| IO.processCommands (Parser.mkInputContext (header ++ proof) "ways.lean") {} state
  let found ← liftIO <| s.commandState.messages.toList.filter (·.severity != .information) |>.mapM (·.toString)
  unless found.isEmpty do throwError "[{name}] {found}"
  if let some problem ← codeViewProblem? header (proof.replace "distill example" "distill theorem example of this") then
    throwError "[{name}] its Lean does not check: {problem}"

run_cmd do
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

run_cmd do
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
