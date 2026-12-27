import Tests.CodeViewLib
import Tests.HowMany

/-!
Sets that a first course describes in words, images and preimages in symbols, complements, and values that get a name.
-/

namespace Distill.Tests.SetsOfThings

open Distill Distill.Set Distill.English
open HowMany (understood)
open Lean Elab Command

run_cmd
  for (said, wanted) in [
      ("Let A be a set of even integers. Then A ⊆ {n ∈ ℤ | n is even}.",
        "∀ {A : Set Int}, A ⊆ {x | Even x} → A ⊆ {n | Even n}"),
      ("Let A be the set of even integers and let B be the set of odd integers. Then A ∩ B = ∅.",
        "∀ {A : Set Int}, A = {x | Even x} → ∀ {B : Set Int}, B = {x | Odd x} → A ∩ B = ∅"),
      ("Let P be a set of prime numbers. If p ∈ P, then p > 1.",
        "∀ {P : Set Nat}, P ⊆ {x | Prime x} → ∀ (p : Nat), p ∈ P → p > 1"),
      ("Let A and B be sets of positive integers. Then every element of A ∩ B is positive.",
        "∀ {A B : Set Int}, A ⊆ {x | 0 < x} → B ⊆ {x | 0 < x} → ∀ (x : Int), x ∈ A ∩ B → 0 < x"),
      ("Let A be the set of all integers n such that n is even. Then 2 ∈ A.",
        "∀ {A : Set Int}, A = {n | Even n} → 2 ∈ A"),
      ("Let A be the set of odd positive integers. Then 3 ∈ A.",
        "∀ {A : Set Int}, A = {x | Odd x ∧ 0 < x} → 3 ∈ A"),
      ("The set of even integers is a subset of the set of integers n such that 2 ∣ n.",
        "{x | Even x} ⊆ {n | 2 ∣ n}"),
      ("Every set of even integers is a subset of the set of even integers.",
        "∀ (x : Set Int), x ⊆ {y | Even y} → x ⊆ {y | Even y}"),
      ("Let A be a set of integers. Then A = A.",
        "∀ (A : Set Int), A = A"),
      -- What comes after "such that" can be about objects without a name.
      ("Let A be a set of integers such that every element of A is even. Then A = A.",
        "∀ (A : Set Int), (∀ (x : Int), x ∈ A → Even x) → A = A"),
      ("Let A and B be sets of integers such that no element of A is in B. Then A = A.",
        "∀ (A B : Set Int), (¬∃ x, x ∈ A ∧ x ∈ B) → A = A"),
      ("Let n be an integer such that there is an even divisor of n. Then n = n.",
        "∀ (n : Int), (∃ x, x ∣ n ∧ Even x) → n = n"),
      -- Images and preimages
      ("Let f : A → B be a function and let X and Y be subsets of B. Then f⁻¹(X ∩ Y) = f⁻¹(X) ∩ f⁻¹(Y).",
        "∀ {A : Type u_1} {B : Type u_2} (f : A → B) (X Y : Set B), Preimage f (X ∩ Y) = Preimage f X ∩ Preimage f Y"),
      ("Let f : A → B be a function and let X be a subset of A. Then X ⊆ f⁻¹(f(X)).",
        "∀ {A : Type u_1} {B : Type u_2} (f : A → B) (X : Set A), X ⊆ Preimage f (Image f X)"),
      ("Let f : A → B and g : B → C be functions and let Z be a subset of C. Then (g ∘ f)⁻¹(Z) = f⁻¹(g⁻¹(Z)).",
        "∀ {A : Type u_1} {B : Type u_2} {C : Type u_3} (f : A → B) (g : B → C) (Z : Set C),   Preimage (g ∘ f) Z = Preimage f (Preimage g Z)"),
      ("Let f : A → B and g : B → C be functions and let X be a subset of A. Then (g ∘ f)(X) = g(f(X)).",
        "∀ {A : Type u_1} {B : Type u_2} {C : Type u_3} (f : A → B) (g : B → C) (X : Set A),   Image (g ∘ f) X = Image g (Image f X)"),
      ("Let f : ℤ → ℤ be a function. Then f⁻¹(∅) = ∅.",
        "∀ (f : Int → Int), Preimage f ∅ = ∅"),
      ("Let f : ℤ → ℤ be a function. Then f⁻¹({0}) = {x ∈ ℤ | f(x) = 0}.",
        "∀ (f : Int → Int), Preimage f {0} = {x | f x = 0}"),
      ("Let f : ℤ → ℤ be a function. Then f({0}) = {f(0)}.",
        "∀ (f : Int → Int), Image f {0} = {f 0}"),
      ("Let f : ℤ → ℤ be a function. Then f⁻¹(3) = ∅.",
        "error: 'f⁻¹(…)' is for a set of values of 'f', and '3' is none"),
      -- `{0}` can be an element here, and then this is a value.
      ("Let f be a function from sets of integers to sets of integers. Then f(∅) = ∅.",
        "∀ (f : Set Int → Set Int), f ∅ = ∅"),
      ("Let f be a function from sets of integers to sets of integers and let A be a set of integers. Then f(A) = A.",
        "∀ (f : Set Int → Set Int) (A : Set Int), f A = A"),
      ("Let a and b be rational numbers. Then a⁻¹(a + b) = a⁻¹ * (a + b).",
        "∀ (a b : Rat), a⁻¹ * (a + b) = a⁻¹ * (a + b)"),
      ("Let A and B be sets. Then (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ.",
        "∀ {α : Type u_1} {A B : Set α}, (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ"),
      ("Let A be a set. Then the complement of the complement of A is A.",
        "∀ {α : Type u_1} {A : Set α}, Aᶜᶜ = A"),
      ("Let A, B and C be sets. Then A ∖ (B ∪ C) = (A \\ B) ∩ (A ∖ C).",
        "∀ {α : Type u_1} {A B C : Set α}, A \\ (B ∪ C) = A \\ B ∩ (A \\ C)"),
      ("Let A, B and C be sets. Then A ∖ B ∖ C ⊆ A ∩ B ∖ C.",
        "error: it cannot be read"),
      ("Let A, B and C be sets. Then A \\ B \\ C ⊆ A ∩ B \\ C.",
        "error: it cannot be read"),
      -- A value that gets a name
      ("Let n be an integer. Let m be n^2. Then m ≥ 0.",
        "∀ (n : Int) {m : Int}, m = n ^ 2 → m ≥ 0"),
      ("Let n be an integer and let m be 2n + 1. Then m is odd.",
        "∀ (n : Int) {m : Int}, m = 2 * n + 1 → Odd m"),
      ("Let n be an integer. Let m be the square of n. Then m ≥ 0.",
        "∀ (n : Int) {m : Int}, m = n * n → m ≥ 0"),
      ("Let f : A → B be a function. Let X be the range of f. Then X ⊆ X.",
        "∀ {A : Sort u_1} {B : Type u_2} (f : A → B) {X : Set B}, X = Range f → X ⊆ X"),
      ("Let n be an integer. Let n be n + 1. Then n > 0.",
        "error: this uses n to say what n is"),
      ("Let f : ℤ → ℤ be the function f(n) = 2n. Then f is injective.",
        "∀ (f : Int → Int), (∀ (n : Int), f n = 2 * n) → Function.Injective f"),
      -- "itself", and sets of anything
      ("Let n be an integer. Then n divides itself.",
        "∀ (n : Int), n ∣ n"),
      ("Every set is a subset of itself.",
        "∀ {α : Type u_1} (x : Set α), x ⊆ x"),
      ("Every set is a subset of the empty set.",
        "∀ {α : Type u_1} (x : Set α), x ⊆ ∅"),
      ("Every nonempty set of integers is nonempty.",
        "∀ (x : Set Int), (∃ x_1, x_1 ∈ x) → ∃ x_1, x_1 ∈ x"),
      ("Let x be an integer. Then every integer divides itself.",
        "∀ (x y : Int), y ∣ y"),
      ("Let m and n be integers. If m and n have the same parity, then m + n is even.",
        "∀ (m n : Int), (Even m ↔ Even n) → Even (m + n)")
    ] do
    let found ← understood said
    unless found == wanted do Lean.logError m!"“{said}” is\n{found}\nand not\n{wanted}"

/-! Proofs with these signs. In the second and the third, the first sentence is the goal in other words already, and the author does not see that. -/

distill theorem preimage_inter
  Let f : A → B be a function and let X and Y be subsets of B. Then f⁻¹(X ∩ Y) = f⁻¹(X) ∩ f⁻¹(Y).
proof
  We show both inclusions.
  Let x ∈ f⁻¹(X ∩ Y). Then f(x) ∈ X ∩ Y. So f(x) ∈ X and f(x) ∈ Y. Hence x ∈ f⁻¹(X) and x ∈ f⁻¹(Y). So x ∈ f⁻¹(X) ∩ f⁻¹(Y).
  Let x ∈ f⁻¹(X) ∩ f⁻¹(Y). Then f(x) ∈ X and f(x) ∈ Y. Hence f(x) ∈ X ∩ Y. So x ∈ f⁻¹(X ∩ Y).
distill theorem demorgan
  Let A and B be sets. Then (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ.
proof
  Let x ∈ (A ∪ B)ᶜ. Then x ∉ A ∪ B. So x ∉ A and x ∉ B. Hence x ∈ Aᶜ ∩ Bᶜ.
  Conversely, let x ∈ Aᶜ ∩ Bᶜ. Then x ∉ A and x ∉ B. So x ∉ A ∪ B. Hence x ∈ (A ∪ B)ᶜ.
distill theorem diff
  Let A and B be sets. Then A ∖ B = A ∩ Bᶜ.
proof
  Let x ∈ A ∖ B. Then x ∈ A and x ∉ B. So x ∈ Bᶜ. Hence x ∈ A ∩ Bᶜ.
  Conversely, let x ∈ A ∩ Bᶜ. Then x ∈ A and x ∉ B. So x ∈ A ∖ B.
distill theorem back
  Let f : A → B be a function and let Y be a subset of B. Then f(f⁻¹(Y)) ⊆ Y.
proof
  Let y ∈ f(f⁻¹(Y)). Then y = f(x) for some x ∈ f⁻¹(Y). Since x ∈ f⁻¹(Y), f(x) ∈ Y. So y ∈ Y.

/-- error: Distill cannot see that this follows from what is known so far. Say which facts it follows from with 'since', or add a step before it -/
#guard_msgs (error) in
distill theorem false after the end
  Let A, B and C be sets. Then A \ B ⊆ A ∩ Bᶜ.
proof
  Let x ∈ A \ B. Then x ∈ A and x ∉ B. So x ∈ C. Hence x ∈ A ∩ Bᶜ.

/-- error: Distill cannot see that this follows from what is known so far. Say which facts it follows from with 'since', or add a step before it -/
#guard_msgs (error) in
distill theorem false after the first half
  Let A, B and C be sets. Then A \ B = A ∩ Bᶜ.
proof
  Let x ∈ A \ B. Then x ∈ A and x ∉ B. So x ∈ B.
  Conversely, let x ∈ A ∩ Bᶜ. Then x ∈ A and x ∉ B. So x ∈ A \ B.

-- What is said after the end can be used by what is said next.
distill theorem two steps after the end
  Let A and B be sets. Then A \ B ⊆ A ∩ Bᶜ.
proof
  Let x ∈ A \ B. Then x ∈ A and x ∉ B. So x ∈ Bᶜ. So x ∈ A ∪ B. Hence x ∈ A ∩ Bᶜ.

/-! And their Lean checks, also with a sentence after the end. -/

private def header := "open Distill Distill.Set Distill.English
set_option linter.unusedVariables false
"
run_cmd below header do
  for source in [
      "distill theorem t
  Let A and B be sets. Then A ∖ B = A ∩ Bᶜ.
proof
  Let x ∈ A ∖ B. Then x ∈ A and x ∉ B. So x ∈ Bᶜ. Hence x ∈ A ∩ Bᶜ.
  Conversely, let x ∈ A ∩ Bᶜ. Then x ∈ A and x ∉ B. So x ∈ A ∖ B.",
      "distill theorem t
  Let f : A → B be a function and let Y be a subset of B. Then f(f⁻¹(Y)) ⊆ Y.
proof
  Let y ∈ f(f⁻¹(Y)). Then y = f(x) for some x ∈ f⁻¹(Y). Since x ∈ f⁻¹(Y), f(x) ∈ Y. So y ∈ Y.",
      "distill theorem t
  Let A be a set of even integers and let n ∈ A. Then n is even.
proof
  Since A is a subset of the set of even integers, n is even.",
      "distill theorem t
  Let n be an integer. Then n^2 = n * n.
proof
  Let m be n^2. Then m = n * n. So n^2 = n * n."] do
    if let some problem ← codeViewProblem? (← read) source then throwError problem

end Distill.Tests.SetsOfThings
