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
        "∀ (x : Set Int), (∃ y, y ∈ x) → ∃ y, y ∈ x"),
      ("Let x be an integer. Then every integer divides itself.",
        "∀ (x y : Int), y ∣ y"),
      ("Let m and n be integers. If m and n have the same parity, then m + n is even.",
        "∀ (m n : Int), (Even m ↔ Even n) → Even (m + n)"),
      -- What a review found
      ("Let P be the set of primes. Then 2 ∈ P.",
        "∀ {P : Set Nat}, P = {x | Prime x} → 2 ∈ P"),
      ("Let P be the set of all primes. Then 2 ∈ P.",
        "∀ {P : Set Nat}, P = {x | Prime x} → 2 ∈ P"),
      ("Let P be the set of prime numbers. Then 2 ∈ P.",
        "∀ {P : Set Nat}, P = {x | Prime x} → 2 ∈ P"),
      ("Let P be the set of even numbers. Then 2 ∈ P.",
        "∀ {P : Set Int}, P = {x | Even x} → 2 ∈ P"),
      ("Let P be the set of odd primes. Then 2 ∉ P.",
        "∀ {P : Set Nat}, P = {x | Prime x ∧ Odd ↑x} → ¬2 ∈ P"),
      ("For every integer x, the set of integers greater than x is nonempty.",
        "∀ (x : Int), ∃ y, y ∈ {y | y > x}"),
      ("Let x be an integer and let A be a set of integers. Then A is nonempty.",
        "∀ (x : Int) (A : Set Int), ∃ y, y ∈ A"),
      ("Let prime and even be integers. Then the sum of prime and even is even.",
        "∀ (prime even : Int), Even (prime + even)"),
      ("Let prime and even be integers. Then the square of prime is even.",
        "∀ (prime even : Int), Even (prime * prime)"),
      ("Let itself be an integer and n be an integer. Then n divides itself.",
        "error: 'itself' is a word and no name. Use a letter"),
      ("Let A be a set of sets of sets of sets of sets of sets of sets of sets of sets of sets of sets of integers. Then A = A.",
        "∀ (A : Set (Set (Set (Set (Set (Set (Set (Set (Set (Set (Set Int))))))))))), A = A"),
      ("Let A be a set of nonempty sets of integers. Then A = A.",
        "∀ {A : Set (Set Int)}, A ⊆ {x | ∃ y, y ∈ x} → A = A"),
      ("Let X be a set of integers and let A be a set of nonempty subsets of X. Then A = A.",
        "∀ (X : Set Int) {A : Set (Set Int)}, A ⊆ {x | x ⊆ X ∧ ∃ y, y ∈ x} → A = A"),
      ("Let X be a set and let A be a subset of X. Then A ∪ Aᶜ = X.",
        "asked: 'Aᶜ' is everything that is not in 'A', and not only what is in 'X'. Write 'X \\ A' for that"),
      ("If A ⊆ B, then Bᶜ ⊆ Aᶜ.",
        "∀ (α : Type u_1) (A B : Set α), A ⊆ B → Bᶜ ⊆ Aᶜ"),
      ("Let n be an integer and let m be n. Then m = n.",
        "error: 'n' is an object, and no kind of object. If it gets another name here, write 'x = n'")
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

-- "Case 2" and "Conversely" end the part before, with everything that was said in it.
/-- error: nothing above says what 'c' is -/
#guard_msgs (error) in
distill theorem ha2
  Let A and B be sets of integers. Suppose that A = {0} or A = {1}. Then A \ B ⊆ {n ∈ ℤ | n ∈ A and n ∉ B}.
proof
  Let x ∈ A \ B.
  Case 1: A = {0}. Then x = 0. Let c = x. Then x ∈ A and x ∉ B.
  Case 2: A = {1}. Then c = 0 and x = 0. Then x ∈ A and x ∉ B.

/-- error: nothing above says what 'k' is -/
#guard_msgs (error) in
distill theorem fa1
  {n ∈ ℤ | n is even and n > 3} = {n ∈ ℤ | n > 3 and n is even}.
proof
  Let x ∈ {n ∈ ℤ | n is even and n > 3}. Then x is even and x > 3. Then x = 2k for some integer k. So x > 3 and x is even.
  Conversely, let x ∈ {n ∈ ℤ | n > 3 and n is even}. Then x > 3 and x is even. Then x + 7 = 2k + 7. So x is even and x > 3.

-- What comes after the end of Case 1 is about Case 1.
distill theorem ha3
  Let A and B be sets of integers. Suppose that A = {0} or A = {1}. Then A \ B ⊆ {n ∈ ℤ | n ∈ A and n ∉ B}.
proof
  Let x ∈ A \ B.
  Case 1: A = {0}. Then x = 0. Then x ∈ A and x ∉ B. So A = {0}. Hence x = 0.
  Case 2: A = {1}. Then x = 1. Then x ∈ A and x ∉ B.

distill theorem bc1
  Let A, B and C be sets. Then A \ B ⊆ A ∩ Bᶜ.
proof
  Let x ∈ A \ B. Then x ∈ A and x ∉ B. Since x ∉ B, x ∈ Bᶜ. Hence x ∈ A ∩ Bᶜ.

-- What supposes something, and what is about all cases, is about more than the last part.
/-- error: Distill cannot see that this follows from what is known so far. Say which facts it follows from with 'since', or add a step before it -/
#guard_msgs (error) in
distill theorem r1
  Let A and B be sets of integers. Then A \ B ⊆ {n ∈ ℤ | n ∈ A and n ∉ B}.
proof
  Let x ∈ A \ B.
  Case 1: x > 0. Then x ≥ 1. So x ∈ A and x ∉ B.
  If x ≤ 0, then x ≥ 1. So x ∈ A and x ∉ B.

/-- error: Distill cannot see that this follows from what is known so far. Say which facts it follows from with 'since', or add a step before it -/
#guard_msgs (error) in
distill theorem r2
  Let A and B be sets of integers. Suppose that A = {0} or A = {1}. Then A \ B ⊆ {n ∈ ℤ | n ∈ A and n ∉ B}.
proof
  Let x ∈ A \ B.
  If A = {0}, then x = 0. So x ∈ A and x ∉ B. If A = {1}, then x = 0. So x ∈ A and x ∉ B.

/-- error: the proof is complete before this sentence -/
#guard_msgs (error) in
distill theorem r3
  Let A and B be sets of integers. Then A \ B ⊆ {n ∈ ℤ | n ∈ A and n ∉ B}.
proof
  Let x ∈ A \ B.
  Case 1: x > 0. Then x ∈ A and x ∉ B.
  Case 2: x ≤ 0. Then x ∈ A and x ∉ B.
  So, in both cases, x < 1.

/-- error: the proof is complete before this sentence -/
#guard_msgs (error) in
distill theorem r4
  Let A and B be sets of integers. Then A \ B ⊆ {n ∈ ℤ | n ∈ A and n ∉ B}.
proof
  Let x ∈ A \ B.
  Case 1: x > 0. Then x ∈ A and x ∉ B.
  Case 2: x ≤ 0. Then x ∈ A and x ∉ B.
  Therefore, x < 1.

-- And so is what the whole proof is for.
distill theorem r5
  Let A and B be sets of integers. Then A \ B = {x ∈ ℤ | x ∈ A and x ∉ B}.
proof
  Let x ∈ A \ B. Then x ∈ A and x ∉ B.
  For all x ∈ {x ∈ ℤ | x ∈ A and x ∉ B}, x ∈ A \ B. Hence A \ B = {x ∈ ℤ | x ∈ A and x ∉ B}.

distill theorem r6
  Let A and B be sets of integers. Then A \ B = {x ∈ ℤ | x ∈ A and x ∉ B}.
proof
  Let x ∈ A \ B. Then x ∈ A and x ∉ B. Hence A \ B = {x ∈ ℤ | x ∈ A and x ∉ B}.

-- A name can be given after the end.
distill theorem r7
  Let A and B be sets of integers. Then A \ B ⊆ {n ∈ ℤ | n ∈ A and n ∉ B}.
proof
  Let x ∈ A \ B. Then x ∈ A and x ∉ B. Let c = 2x. Then c = x + x. Hence x ∈ A.

-- What is said after the end can be used by what is said next.
distill theorem two steps after the end
  Let A and B be sets. Then A \ B ⊆ A ∩ Bᶜ.
proof
  Let x ∈ A \ B. Then x ∈ A and x ∉ B. So x ∈ Bᶜ. So x ∈ A ∪ B. Hence x ∈ A ∩ Bᶜ.

-- Every one of these says something wrong in a part that is complete, or about all parts at once.
/--
error: Distill cannot see that this follows from what is known so far. Say which facts it follows from with 'since', or add a step before it
-/
#guard_msgs (error) in
distill theorem an implication with another arrow
  Let A and B be sets of integers. Then A \ B ⊆ {n ∈ ℤ | n ∈ A and n ∉ B}.
proof
  Let x ∈ A \ B.
  Case 1: x > 0. Then x ≥ 1. So x ∈ A and x ∉ B.
  We have x ≤ 0 -> x ≥ 1. So x ∈ A and x ∉ B.

/--
error: the proof is complete before this sentence
-/
#guard_msgs (error) in
distill theorem the end after Otherwise
  Let A and B be sets of integers. Then A \ B ⊆ {n ∈ ℤ | n ∈ A and n ∉ B}.
proof
  Let x ∈ A \ B.
  If x > 0, then x ∈ A and x ∉ B. Otherwise x < 1. So x ∈ A and x ∉ B.
  Hence x < 1.

/--
error: the proof is complete before this sentence
-/
#guard_msgs (error) in
distill theorem the end after indented cases
  Let A and B be sets of integers. Then A \ B ⊆ {n ∈ ℤ | n ∈ A and n ∉ B}.
proof
  Let x ∈ A \ B.
  Case 1: x > 0.
    Then x ∈ A and x ∉ B.
  Case 2: x ≤ 0.
    Then x ∈ A and x ∉ B.
  Therefore, x ≤ 0.

/--
error: the proof is complete before this, and 'A = {1}' does not follow from it in one step
-/
#guard_msgs (error) in
distill theorem a supposition as the end
  Let A and B be sets of integers. Suppose that A = {0} or A = {1}. Then A \ B ⊆ {n ∈ ℤ | n ∈ A and n ∉ B}.
proof
  Let x ∈ A \ B.
  Case 1: A = {0}. Then x ∈ A and x ∉ B.
  Case 2: A = {1}. Then x ∈ A and x ∉ B.
  Therefore, A = {1}.

/--
error: Distill cannot see that this follows from what is known so far. Say which facts it follows from with 'since', or add a step before it
-/
#guard_msgs (error) in
distill theorem always
  Let A and B be sets of integers. Then A \ B ⊆ {n ∈ ℤ | n ∈ A and n ∉ B}.
proof
  Let x ∈ A \ B.
  Case 1: x > 0. Then x ∈ A and x ∉ B. We always have x > 0.
  Case 2: x ≤ 0. Then x ∈ A and x ∉ B.

/--
error: Distill cannot see that this follows from what is known so far. Say which facts it follows from with 'since', or add a step before it
-/
#guard_msgs (error) in
distill theorem the other if
  Let A and B be sets of integers. Suppose that A = {0} or A = {1}. Then A \ B ⊆ {n ∈ ℤ | n ∈ A and n ∉ B}.
proof
  Let x ∈ A \ B.
  If A = {0}, then x = 0. So x ∈ A and x ∉ B. If A = {1}, then x = 0. So x ∈ A and x ∉ B.

/--
error: Distill cannot see that this follows from what is known so far. Say which facts it follows from with 'since', or add a step before it
-/
#guard_msgs (error) in
distill theorem a wrong if
  Let A and B be sets. Then A \ B ⊆ A ∩ Bᶜ.
proof
  Let x ∈ A \ B. Then x ∈ A and x ∉ B. If x ∈ A, then x ∈ B.

/--
error: Distill cannot see that this follows from what is known so far. Say which facts it follows from with 'since', or add a step before it
-/
#guard_msgs (error) in
distill theorem a wrong claim
  Let A and B be sets. Then A \ B ⊆ A ∩ Bᶜ.
proof
  Let x ∈ A \ B. Then x ∈ A and x ∉ B. Then x ∈ B. Hence x ∈ A.

/--
error: it is not given that 'x ∈ B', so with this the proof is only about a special case. What is known is that 'x ∈ A \ B', and that 'x ∈ A' and 'x ∉ B'. To look at one case after another, write "Case 1: 'x ∈ B'."
---
error: Distill cannot see that this follows from what is known so far. Say which facts it follows from with 'since', or add a step before it
-/
#guard_msgs (error) in
distill theorem a wrong supposition
  Let A and B be sets. Then A \ B ⊆ A ∩ Bᶜ.
proof
  Let x ∈ A \ B. Then x ∈ A and x ∉ B. Suppose that x ∈ B. Then 1 = 2.

-- In a proof with one part, everything that follows is about it.
distill theorem by the definition after the end
  Let A and B be sets. Then A \ B ⊆ A ∩ Bᶜ.
proof
  Let x ∈ A \ B. Then x ∈ A and x ∉ B. By the definition of complement, x ∈ Bᶜ. Hence x ∈ A ∩ Bᶜ.

distill theorem by definition after the end
  Let A and B be sets. Then A \ B ⊆ A ∩ Bᶜ.
proof
  Let x ∈ A \ B. Then x ∈ A and x ∉ B. By definition, x ∈ Bᶜ. Hence x ∈ A ∩ Bᶜ.

distill theorem ifs after the end
  Let A and B be sets of integers. Then A \ B ⊆ {n ∈ ℤ | n ∈ A and n ∉ B}.
proof
  Let x ∈ A \ B. If x > 0, then x ≥ 1. So x ∈ A and x ∉ B. If x ≤ 0, then x < 1. So x ∈ A and x ∉ B.

distill theorem an equivalence after the end
  Let A and B be sets. Then A \ B ⊆ A ∩ Bᶜ.
proof
  Let x ∈ A \ B. Then x ∈ A and x ∉ B. Now x ∉ B if and only if x ∈ Bᶜ. So x ∈ A ∩ Bᶜ.

distill theorem an or after the end
  Let A and B be sets. Then A \ B ⊆ A ∩ Bᶜ.
proof
  Let x ∈ A \ B. Then x ∈ A and x ∉ B. So x ∈ Bᶜ or x ∈ B. But x ∉ B. So x ∈ A ∩ Bᶜ.

distill theorem every y after the end
  Let A and B be sets. Then A \ B ⊆ A ∩ Bᶜ.
proof
  Let x ∈ A \ B. Then x ∈ A and x ∉ B. For every y ∈ B, y ≠ x. So x ∈ A ∩ Bᶜ.

distill theorem lines after the end
  Let A and B be sets. Then A \ B ⊆ A ∩ Bᶜ.
proof
  Let x ∈ A \ B. Then x ∈ A and x ∉ B.
  So x ∈ Bᶜ.
  Hence x ∈ A ∩ Bᶜ.

distill theorem lines after both ends
  Let A and B be sets. Then A \ B = A ∩ Bᶜ.
proof
  Let x ∈ A \ B. Then x ∈ A and x ∉ B.
  So x ∈ Bᶜ.
  Hence x ∈ A ∩ Bᶜ.
  Conversely, let x ∈ A ∩ Bᶜ. Then x ∈ A and x ∉ B.
  So x ∈ A \ B.


-- Whether a proof has parts is read from the proof, so it does not matter how they were made or closed.
/--
error: the proof is complete before this sentence
-/
#guard_msgs (error) in
distill theorem the end after a case that is clear
  Let A and B be sets of integers. Then A \ B ⊆ {n ∈ ℤ | n ∈ A and n ∉ B}.
proof
  Let x ∈ A \ B.
  Case 1: x > 0. This is clear.
  Case 2: x ≤ 0. Then x ∈ A and x ∉ B.
  Hence x < 1.

/--
error: the proof is complete before this, and 'n ≤ 2' does not follow from it in one step
-/
#guard_msgs (error) in
distill theorem the refuted assumption
  Let n be an integer. Suppose that n > 3. Then n > 2.
proof
  Suppose for contradiction that n ≤ 2. Then n < 3. This is a contradiction.
  So n ≤ 2.

/--
error: the proof is complete before this, and 'n < 3' does not follow from it in one step
-/
#guard_msgs (error) in
distill theorem what followed from the refuted assumption
  Let n be an integer. Suppose that n > 3. Then n > 2.
proof
  Suppose for contradiction that n ≤ 2. Then n < 3, a contradiction. Thus n < 3.

/--
error: the proof is complete before this sentence
-/
#guard_msgs (error) in
distill theorem one more after the whole claim
  Let A and B be sets of integers. Then A \ B ⊆ {n ∈ ℤ | n ∈ A and n ∉ B}.
proof
  Let x ∈ A \ B.
  Case 1: x > 0. Then x ∈ A and x ∉ B.
  Case 2: x ≤ 0. Then x ∈ A and x ∉ B. Hence A \ B ⊆ {n ∈ ℤ | n ∈ A and n ∉ B}. So x < 1.

/--
error: the proof is complete before this sentence
-/
#guard_msgs (error) in
distill theorem the loss of generality
  Let A and B be sets of integers. Then A \ B ⊆ {n ∈ ℤ | n ∈ A and n ∉ B}.
proof
  Let x ∈ A \ B. Without loss of generality, suppose that x > 0. Then x ∈ A and x ∉ B.
  Hence x > 0.

/--
error: the proof is complete before this sentence
-/
#guard_msgs (error) in
distill theorem the end after a split in Lean
  Let A and B be sets of integers. Then A \ B ⊆ {n ∈ ℤ | n ∈ A and n ∉ B}.
proof
  Let x ∈ A \ B.
  by_cases h : x > 0
  · Then x ∈ A and x ∉ B.
  Then x ∈ A and x ∉ B.
  Hence x < 1.

distill theorem the goal after a contradiction
  Let n be an integer. Suppose that n > 3. Then n > 2.
proof
  Suppose for contradiction that n ≤ 2. Then n < 3. This is a contradiction.
  Hence n > 2.

distill theorem names and ifs after the end
  Let A and B be sets of even integers. Then A ∩ B ⊆ {n ∈ ℤ | n ∈ B and n ∈ A}.
proof
  Let x ∈ A ∩ B. Then x ∈ {n ∈ ℤ | n is even}. So x = 2k for some integer k. Then x ∈ B and x ∈ A.
  So x ∈ B.
  If x > 3, then x > 2. Hence x ∈ {n ∈ ℤ | n ∈ B and n ∈ A}.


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
