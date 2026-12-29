import Tests.HowMany

/-!
Homework of a first course on proofs, with sentences as students write them: sets and products of sets, functions and images, relations, inductions
and numbers. Every sentence has to be read as it is, and every proof has to be accepted.
-/

namespace Distill.Tests.OrdinaryHomework

open Distill Distill.Set Distill.English
open HowMany (understood)

distill theorem homework 0
  Let A, B and C be sets. If A ⊆ B and B ⊆ C, then A ⊆ C.
proof
  Suppose A ⊆ B and B ⊆ C. Let x ∈ A be arbitrary. Since A ⊆ B, x ∈ B. Since B ⊆ C, x ∈ C. Thus A ⊆ C.

distill theorem homework 1
  Let A and B be sets. Then A \ (A \ B) = A ∩ B.
proof
  We prove both inclusions.
  First, let x ∈ A \ (A \ B). Then x ∈ A and x ∉ A \ B. Since x ∈ A, we must have x ∈ B. Therefore x ∈ A ∩ B.
  Conversely, let x ∈ A ∩ B. Then x ∈ A and x ∈ B, so x ∉ A \ B. Therefore x ∈ A \ (A \ B).

distill theorem homework 2
  Let A and B be sets. If A ∩ B = A, then A ⊆ B.
proof
  Suppose A ∩ B = A and let x ∈ A. Then x ∈ A ∩ B, and hence x ∈ B.

distill theorem homework 4
  Let A and B be sets. The power set of A ∩ B is equal to the intersection of the power set of A and the power set of B.
proof
  Proof omitted.

distill theorem homework 6
  Let f : ℤ → ℤ be the function defined by f(n) = 2n + 1. Then f is injective.
proof
  Let a, b ∈ ℤ and suppose f(a) = f(b). Then 2a + 1 = 2b + 1, so 2a = 2b, so a = b.

distill theorem homework 7
  Let f : ℤ → ℤ be the function defined by f(n) = 2n + 1. Then f is not surjective.
proof
  We show that 0 is not in the image of f. Suppose that f(n) = 0 for some integer n. Then 2n + 1 = 0, which is impossible.

distill theorem homework 8
  If f : A → B and g : B → C are injective, then g ∘ f is injective.
proof
  Suppose f and g are injective. Let x, y ∈ A such that g(f(x)) = g(f(y)). Since g is injective, f(x) = f(y). Since f is injective, x = y.

distill theorem homework 9
  Let f : A → B be a function and let X and Y be subsets of A. If X ⊆ Y, then the image of X under f is a subset of the image of Y under f.
proof
  Suppose X ⊆ Y. Let y be an element of the image of X under f. Then y = f(x) for some x ∈ X. Since X ⊆ Y, x ∈ Y. Hence y is an element of the image of Y under f.

distill theorem homework 11
  Let R be the relation on ℤ given by x R y if x - y is divisible by 3. Then R is transitive.
proof
  Suppose x R y and y R z. Then x - y = 3a and y - z = 3b for some integers a and b.
  So x - z = 3a + 3b = 3(a + b). Hence x R z.

distill theorem homework 12
  For every natural number n, 0 + 1 + n = n + 1.
proof
  We use induction on n. When n = 0, 0 + 1 + 0 = 1 = 0 + 1.
  Assume 0 + 1 + k = k + 1. Then 0 + 1 + (k + 1) = (0 + 1 + k) + 1 = (k + 1) + 1.

distill theorem homework 13
  Let n be a natural number. If n ≥ 4, then 2^n ≥ n^2.
proof
  Proof omitted.

distill theorem homework 14
  For every natural number n, 4 divides 5^n - 1.
proof
  Proof by induction on n.
  Base case: For n = 0, 5^0 - 1 = 0, which is divisible by 4.
  Inductive step: Suppose 4 divides 5^k - 1. Then 5^k - 1 = 4m for some m.
  Then 5^(k+1) - 1 = 5 * 5^k - 1 = 5(4m + 1) - 1 = 4(5m + 1). So 4 divides 5^(k+1) - 1.

distill theorem homework 15
  Let n be an integer. If 3 divides n^2, then 3 divides n.
proof
  We prove the contrapositive. Suppose 3 does not divide n. Then n = 3k + 1 or n = 3k + 2 for some integer k.
  If n = 3k + 1, then n^2 = 3(3k^2 + 2k) + 1. If n = 3k + 2, then n^2 = 3(3k^2 + 4k + 1) + 1.
  In either case, 3 does not divide n^2.

distill theorem homework 16
  The sum of two odd integers is even.
proof
  Let m and n be odd integers. Then m = 2a + 1 and n = 2b + 1 for some a, b ∈ ℤ. So m + n = 2(a + b + 1), which is even.

distill theorem homework 17
  For all integers a and b, if a + b is odd, then a ≠ b.
proof
  Assume a = b. Then a + b = 2a, so a + b is even.

distill theorem homework 18
  Let f : ℤ → ℤ be the function defined by f(n) = 2n + 1. Then f is not surjective.
proof
  It suffices to show that 0 is not in the image of f. Suppose that f(n) = 0 for some integer n. Then 2n + 1 = 0, which is impossible.

distill theorem homework 19
  Let f : ℤ → ℤ be the function defined by f(n) = 2n + 1. Then f is not surjective.
proof
  Suppose, for contradiction, that f is surjective. Then there is an integer n such that f(n) = 0. Then 2n + 1 = 0. This is a contradiction.

distill theorem homework 20
  Define a relation R on ℤ by a R b if and only if a - b is even. Then R is an equivalence relation.
proof
  We show that R is reflexive. Let a ∈ ℤ. Then a - a = 0 = 2 * 0. So a - a is even. Hence a R a.
  We show that R is symmetric. Suppose a R b. Then a - b = 2k for some integer k. So b - a = 2(-k). Hence b R a.
  We show that R is transitive. Suppose a R b and b R c. Then a - b = 2k and b - c = 2l for some integers k and l.
  So a - c = 2(k + l). Hence a R c.

distill theorem homework 21
  Let A, B and C be sets. If A ⊆ B, then A × C ⊆ B × C.
proof
  Suppose A ⊆ B. Let (x, y) ∈ A × C. Then x ∈ A and y ∈ C. So x ∈ B. Hence (x, y) ∈ B × C.

distill theorem homework 22
  Let A, B and C be sets. Then A × (B ∩ C) = (A × B) ∩ (A × C).
proof
  We show both inclusions.
  Let (x, y) ∈ A × (B ∩ C). Then x ∈ A and y ∈ B ∩ C. So y ∈ B and y ∈ C. Then (x, y) ∈ A × B and (x, y) ∈ A × C. Hence (x, y) ∈ (A × B) ∩ (A × C).
  Let (x, y) ∈ (A × B) ∩ (A × C). Then (x, y) ∈ A × B and (x, y) ∈ A × C. So x ∈ A, y ∈ B and y ∈ C. Hence (x, y) ∈ A × (B ∩ C).

distill theorem homework 23
  Let A and B be sets. The Cartesian product of A and B is empty if and only if A is empty or B is empty.
proof
  Proof omitted.

distill theorem homework 24
  Let A and B be sets. If (x, y) ∈ A × B, then x ∈ A.
proof
  Suppose (x, y) ∈ A × B. Then x ∈ A.

distill theorem homework 25
  Let f : ℤ × ℤ → ℤ × ℤ. Then f = f.
proof
  This is clear.

distill theorem homework 26
  Let f : A → B be an injective function and let X and Y be subsets of A. Then f(X ∩ Y) = f(X) ∩ f(Y).
proof
  We show both inclusions.
  Let b ∈ f(X ∩ Y). Then b = f(a) for some a ∈ X ∩ Y. Then a ∈ X and a ∈ Y. So b ∈ f(X) and b ∈ f(Y). Hence b ∈ f(X) ∩ f(Y).
  Let b ∈ f(X) ∩ f(Y). Then b ∈ f(X) and b ∈ f(Y). So b = f(x) for some x ∈ X and b = f(y) for some y ∈ Y.
  Since f is injective and f(x) = f(y), x = y. So x ∈ X ∩ Y. Hence b ∈ f(X ∩ Y).

distill theorem homework 27
  Let A and B be sets. Then 𝒫(A ∩ B) = 𝒫(A) ∩ 𝒫(B).
proof
  We show both inclusions.
  Let X ∈ 𝒫(A ∩ B). Then X ⊆ A ∩ B. So X ⊆ A and X ⊆ B. Hence X ∈ 𝒫(A) and X ∈ 𝒫(B). So X ∈ 𝒫(A) ∩ 𝒫(B).
  Let X ∈ 𝒫(A) ∩ 𝒫(B). Then X ⊆ A and X ⊆ B. So X ⊆ A ∩ B. Hence X ∈ 𝒫(A ∩ B).

-- "We show that …" can be about something that is enough, and not about anything else.
theorem one_of_two (P Q : Prop) (h : P) : Q ∨ P := by
  We show that P.
  This is clear.

/-- error: That '1 = 1' is not what is left to show: 'Q' or 'P'. To show it on the way there, put its steps under this sentence, with two more spaces before each (Tab) -/
#guard_msgs in
theorem no_use (P Q : Prop) (h : P) : Q ∨ P := by
  We show that 1 = 1.

-- "Let … and … be …": what each object is. With "an integer", only the last one is meant.
-- `×` binds as on paper: more tightly than `∩`, `⊆` and "and".
run_cmd do
  for (said, wanted) in [
      ("Let m ∈ ℤ and n be an even integer. Then m is even.", "∀ (m n : Int), Even n → Even m"),
      ("Let m ∈ ℤ, n be an even integer. Then m is even.", "∀ (m n : Int), Even n → Even m"),
      ("Let m ∈ ℤ and let n be an even integer. Then m is even.", "∀ (m n : Int), Even n → Even m"),
      ("Let f : ℤ → ℤ and g be a surjective function from ℤ to ℤ. Then f is surjective.",
        "∀ (f g : Int → Int), Function.Surjective g → Function.Surjective f"),
      ("Let f : ℤ → ℤ and g : ℤ → ℤ be a surjective function. Then f is surjective.",
        "∀ (f g : Int → Int), Function.Surjective g → Function.Surjective f"),
      ("Let f : ℤ → ℤ and let x and y be integers. Then f(x) = f(y).", "∀ (f : Int → Int) (x y : Int), f x = f y"),
      ("Let m ∈ ℤ and n ∈ ℤ be even integers. Then m is even.", "∀ (m : Int), Even m → ∀ (n : Int), Even n → Even m"),
      ("Let f : ℤ → ℤ and g : ℤ → ℤ be functions. Then f = g.", "∀ (f g : Int → Int), f = g"),
      ("Let f : ℤ → ℤ and g be surjective. Then f is surjective.",
        "error: Only some of these objects say what they are, so this could be about all or about one. Say it for each, as in 'Let x ∈ ℤ and let y be …'"),
      ("Let B ⊆ ℤ be a nonempty set. Then B ≠ ∅.", "∀ (B : Set Int), (∃ x, x ∈ B) → B ≠ ∅"),
      ("Let A ⊆ ℤ and let B ⊆ ℤ be a nonempty set. Then A is nonempty.", "∀ (A B : Set Int), (∃ x, x ∈ B) → ∃ x, x ∈ A"),
      ("Let n ∈ ℕ be an integer. Then n > 0.",
        "error: this does not fit together: one object cannot be a natural number and be called 'integer'"),
      ("Let A ⊆ ℤ be a set of integers. Then A = ∅.", "∀ (A : Set Int), A = ∅"),
      ("Let B ⊆ ℕ be a set of integers. Then B = ∅.",
        "error: this does not fit together: one object cannot be a set of natural numbers and be called 'set of integers'"),
      ("Let m and n ∈ ℤ be an even integer. Then m is even.",
        "error: This is about one object, and 'm and n ∈ ℤ' has 2. Say it for all of them, as in 'be integers', or for each"),
      ("Let A ⊆ ℤ and let B ⊆ A be a nonempty set. Then A is nonempty.",
        "∀ (A B : Set Int), (∃ x, x ∈ B) → B ⊆ A → ∃ x, x ∈ A"),
      ("Let A be a set and let B ⊆ A be a nonempty set. Then A is nonempty.",
        "∀ {α : Type u_1} {A B : Set α}, (∃ x, x ∈ B) → B ⊆ A → ∃ x, x ∈ A"),
      ("Let A be a set of integers. For every set B ⊆ A, B ∩ A = B.", "∀ (A B : Set Int), B ⊆ A → B ∩ A = B"),
      -- Nothing says of what "∅" is the empty set, so this is about sets of anything.
      ("For every set B ⊆ ∅, B = ∅.", "∀ {α : Type u_1} (B : Set α), B ⊆ ∅ → B = ∅"),
      ("B = ∅ for every set B ⊆ ∅.", "∀ {α : Type u_1} (B : Set α), B ⊆ ∅ → B = ∅"),
      ("Let A be a set of integers. For all sets B, C ⊆ A, B ∩ C ⊆ A.", "∀ (A B C : Set Int), B ⊆ A → C ⊆ A → B ∩ C ⊆ A"),
      ("For all sets A and B ⊆ A, A ∩ B = B.", "∀ {α : Type u_1} (A B : Set α), B ⊆ A → A ∩ B = B"),
      -- "Q if P" says the same as "if P, then Q".
      ("A ⊆ B if A is a subset of a set B.", "∀ {α : Type u_1} (B A : Set α), A ⊆ B → A ⊆ B"),
      ("x ∈ B whenever x ∈ A and A is a subset of a set B.", "∀ {α : Type u_1} (B A : Set α), A ⊆ B → ∀ (x : α), x ∈ A → x ∈ B"),
      ("Then 2 × 3 = 6.", "error: '×' is for sets here. Write '2 * 3' for the product of two numbers"),
      ("Let A and B be sets. Then A × B = A × zork.", "error: nothing above says what 'zork' is"),
      ("Let A, B and C be sets. Then A × B ∪ A × C = A × (B ∪ C).",
        "∀ {α : Type u_1} {A B C : Set α}, Product A B ∪ Product A C = Product A (B ∪ C)"),
      ("Let A, B and C be sets. If A × B ⊆ B × C ⊆ C × C, then A ⊆ C.",
        "∀ {α : Type u_1} {A B C : Set α}, Product A B ⊆ Product B C ∧ Product B C ⊆ Product C C → A ⊆ C"),
      ("Let A and B be sets. If A × B = B × A ∧ A ≠ ∅, then A = B.",
        "∀ {α : Type u_1} {A B : Set α}, Product A B = Product B A ∧ A ≠ ∅ → A = B"),
      ("Let A and B be sets. Then ¬ A × B = ∅.", "∀ {α : Type u_1} {A B : Set α}, ¬Product A B = ∅"),
      ("Let A be a set of integers. Then A × ∅ = ∅.", "∀ (A : Set Int), Product A ∅ = ∅"),
      ("Let A be a set. Then ∅ × A = ∅.", "∀ {α : Type u_1} {A : Set α}, Product ∅ A = ∅"),
      ("Then {1, 2} × {3} = {(1, 3), (2, 3)}.", "Product {1, 2} {3} = {(1, 3), (2, 3)}"),
      ("Let n be an integer. If n = 2 × k for some integer k, then n is even.",
        "error: '×' is for sets here. Write '2 * k' for the product of two numbers"),
      ("Let A and B be sets. Then 𝒫(A × B) = 𝒫(A) × 𝒫(B).",
        "error: '𝒫(A × B)' is a set of sets of elements of α × α and '𝒫(A) × 𝒫(B)' is a set of elements of Set α × Set α, so '𝒫(A × B) = 𝒫(A) × 𝒫(B)' does not make sense")
    ] do
    let found ← understood said
    unless found == wanted do Lean.logError m!"“{said}” is\n{found}\nand not\n{wanted}"

-- An author's own notation with `×` counts, and in Lean `×` is Lean's.
example : Int × Int := (1, 2)

-- In "Q if P, which is …", what comes before "which" is in `P`, and nobody claims that.
/-- error: it is not clear what this is about. Say it as a sentence of its own -/
#guard_msgs (error) in
distill theorem which after a condition
  Let m and n be integers. If n = m - 1 and m = 5, then n = 4.
proof
  Suppose that n = m - 1 and m = 5.
  We have n = 4 if m = 5, which is even.
  Hence n = 4.

end Distill.Tests.OrdinaryHomework
