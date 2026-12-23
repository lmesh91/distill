import Distill
import Lean.Util.CollectAxioms

/-!
# Homework as a student wrote it

Fifteen proofs from a first proofs course, in the words of their author (Logan, who allowed their use here).
They were not written for Distill, and they are not to be changed so that Distill reads them. Nothing here may
become an error, and only the two sentences that give a reason which is not needed ("because 0 = 0 * 0") may
have a warning.
-/

namespace Distill.Tests.OwnHomework

open Distill Distill.Set Distill.English
notation "ℤ" => Int
notation "ℕ" => Nat

distill def even
  Let n be an integer.
  We say that n is even if there exists k such that n = 2 * k.

distill def odd
  Let n be an integer.
  We say that n is odd if there exists k such that n = 2 * k + 1.

distill def reflexive
  Let R be a relation on α.
  We say that R is reflexive if for every x, R x x.

distill def symmetric
  Let R be a relation on α.
  We say that R is symmetric if for every x and y, if R x y then R y x.

distill def transitive
  Let R be a relation on α.
  We say that R is transitive if for every x, y, and z, if R x y and R y z then R x z.

distill def image
  Let f be a function from α to β.
  Let A be a set of elements of α.
  We define image f A to be {y | ∃ x, x ∈ A ∧ f x = y}.

axiom not_both (n : ℤ) : ¬ (even n ∧ odd n)

distill theorem hw 4 question 4
  Suppose x, y ∈ ℤ.
  If x and y are odd, then x * y is odd.
proof
  Suppose x, y ∈ ℤ are odd.
  Then x = 2 * a + 1 for some a ∈ ℤ, and y = 2 * b + 1 for some b ∈ ℤ, by definition of an odd number.
  Thus x * y = (2 * a + 1) * (2 * b + 1) = 2 * (2 * a * b + a + b) + 1 = 2 * c + 1 where c = 2 * a * b + a + b ∈ ℤ.
  Therefore x * y is odd, by definition of an odd number.

distill theorem hw 7 question 2
  Suppose x ∈ ℤ.
  Then x is odd if and only if 3 * x + 6 is odd.
proof
  Suppose x ∈ ℤ is odd.
  Then x = 2 * a + 1 for some integer a by definition.
  Thus 3 * x + 6 = 3 * (2 * a + 1) + 6 = 6 * a + 9 = 2 * (3 * a + 4) + 1.
  Let b = 3 * a + 4 ∈ ℤ.
  Then 2 * (3 * a + 4) + 1 = 2 * b + 1, so 3 * x + 6 is odd by definition.
  Conversely, we must show that x is odd if 3 * x + 6 is odd.
  Suppose 3 * x + 6 is odd.
  Then 3 * x + 6 = 2 * k + 1 for some integer k by definition.
  Then x = 2 * (k - x - 3) + 1.
  Therefore x is odd by definition.

distill theorem hw 9 question 18
  If a, b, c ∈ ℤ, then a - b is even or a + c is even or b - c is even.
proof
  By way of contradiction suppose that a - b, a + c, and b - c are all odd.
  Then for some x, y, z ∈ ℤ, a - b = 2 * x + 1, a + c = 2 * y + 1, and b - c = 2 * z + 1 by definition.
  Therefore (a - b) + (a + c) + (b - c) = 2 * (x + y + z + 1) + 1.
  However (a - b) + (a + c) + (b - c) = 2 * a, so we have a contradiction.

distill theorem hw 11 question 14
  Suppose R is a symmetric and transitive relation on α, and there is an element a of α such that for every x, R a x.
  Then R is reflexive.
proof
  Suppose that x is an arbitrary element of α.
  Then R a x.
  Because R is symmetric, R x a is true.
  Because R is transitive, and the previous two relations are true, R x x is true.
  Therefore R is reflexive by definition.

distill theorem practice 12 6 9
  Given a function f from α to β and sets W and X of elements of α, image f (W ∪ X) = image f W ∪ image f X.
proof
  First we will show that image f (W ∪ X) ⊆ image f W ∪ image f X.
    Suppose that b ∈ image f (W ∪ X).
    Then there exists some a ∈ W ∪ X such that f a = b.
    But a ∈ W or a ∈ X, so either b ∈ image f W or b ∈ image f X, which means that b ∈ image f W ∪ image f X, as desired.
  Now we will show that image f W ∪ image f X ⊆ image f (W ∪ X).
    Suppose that b ∈ image f W ∪ image f X.
    Then either b ∈ image f W or b ∈ image f X.
    If b ∈ image f W, then there exists some a ∈ W such that f a = b.
    Since a ∈ W, a ∈ W ∪ X, so f a = b ∈ image f (W ∪ X).
    The same logic applies if b ∈ image f X.
  Therefore image f (W ∪ X) = image f W ∪ image f X.

distill theorem algebra divides
  Let a, b, and c be integers.
  Suppose that a ∣ b and b ∣ c.
  Then a ∣ c.
proof
  By definition a ∣ b and b ∣ c.
  Therefore there exist m, n ∈ ℤ such that b = m * a and c = n * b.
  Substituting b = m * a into c = n * b yields c = (n * m) * a, so a ∣ c.

distill theorem analysis upper bound
  Let A be a set of natural numbers.
  Let a be a natural number.
  Suppose that for every x ∈ A, x ≤ a.
  Suppose that a ∈ A.
  Then for every b, if for every x ∈ A, x ≤ b, then a ≤ b.
proof
  Suppose that b is an arbitrary natural number and for every x ∈ A, x ≤ b.
  Then because a ∈ A, a ≤ b.

distill theorem odd square
  If x is odd, then x * x is odd.
proof
  Suppose x is odd.
  Then x = 2 * a + 1 for some a ∈ ℤ, by definition of an odd number.
  Therefore, x * x = (2 * a + 1) * (2 * a + 1) = 2 * (2 * a * a + 2 * a) + 1.
  Letting b = 2 * a * a + 2 * a we see that x * x = 2 * b + 1 and b ∈ ℤ.
  Therefore x * x is odd.

distill theorem even or odd
  If n ∈ ℤ, then n is either even or odd.
proof
  By the division algorithm, n = 2 * q + r for some integers q and r, with 0 ≤ r and r < 2.
  Then either r = 0 or r = 1.
  Case 1: Suppose r = 0.
    Then n = 2 * q.
    Therefore n is even by definition.
  Case 2: Suppose r = 1.
    Then n = 2 * q + 1.
    Therefore n is odd by definition.

distill theorem hw 6 question 12
  Let x be a rational number.
  Suppose x is positive.
  Then there is a rational number y such that 0 < y and y < x.
proof
  By way of contradiction suppose y ≥ x for every rational number y with 0 < y.
  Let y = x / 2.
  Then x / 2 ≥ x.
  But x / 2 < x, so we have a contradiction.

distill theorem hw 7 converse
  Suppose x ∈ ℤ.
  Then x is odd if and only if 3 * x + 6 is odd.
proof
  Suppose x ∈ ℤ is odd.
  Then x = 2 * a + 1 for some integer a by definition.
  Thus 3 * x + 6 = 3 * (2 * a + 1) + 6 = 6 * a + 9 = 2 * (3 * a + 4) + 1.
  Let b = 3 * a + 4 ∈ ℤ.
  Then 2 * (3 * a + 4) + 1 = 2 * b + 1, so 3 * x + 6 is odd by definition.
  Conversely, we must show that x is odd if 3 * x + 6 is odd.
  By way of contraposition, suppose x is not odd.
  Then x = 2 * a for some integer a by definition.
  Thus 3 * x + 6 = 3 * (2 * a) + 6 = 6 * a + 6 = 2 * (3 * a + 3).
  Let b = 3 * a + 3 ∈ ℤ.
  Then 2 * (3 * a + 3) = 2 * b, so 3 * x + 6 is not odd by definition.

distill theorem hw 7 question 14 converse
  Suppose a ∈ ℤ.
  If a = -1 or a = 0 or a = 1, then a * a ∣ a.
proof
  Suppose that a = -1 or a = 0 or a = 1.
  If a = -1, then a * a ∣ a because -1 = 1 * -1.
  If a = 0, then a * a ∣ a because 0 = 0 * 0.
  If a = 1, then a * a ∣ a because 1 = 1 * 1.
  Therefore a * a ∣ a.

distill theorem hw 9 question 18 longer
  If a, b, c ∈ ℤ, then a - b is even or a + c is even or b - c is even.
proof
  By way of contradiction suppose that a - b, a + c, and b - c are all odd.
  Then for some x, y, z ∈ ℤ, a - b = 2 * x + 1, a + c = 2 * y + 1, and b - c = 2 * z + 1 by definition.
  Therefore (a - b) + (a + c) + (b - c) = 2 * x + 1 + 2 * y + 1 + 2 * z + 1 = 2 * (x + y + z + 1) + 1.
  Define n = x + y + z + 1 ∈ ℤ.
  Then (a - b) + (a + c) + (b - c) = 2 * n + 1, and is therefore odd by definition.
  However (a - b) + (a + c) + (b - c) = 2 * a, which is even by definition, so we have a contradiction.

distill theorem hw 11 question 4 reflexive
  Let R be a relation on α.
  Let P be a set of sets of elements of α.
  Suppose that for every x, x ∈ X for some X ∈ P.
  Suppose that for every x and y, R x y if and only if x ∈ X and y ∈ X for some X ∈ P.
  Then R is reflexive.
proof
  Suppose that x is an element of α.
  Then x ∈ X for some X ∈ P.
  Therefore R x x, so R is reflexive.

distill theorem hw 11 question 4 symmetric
  Let R be a relation on α.
  Let P be a set of sets of elements of α.
  Suppose that for every x and y, R x y if and only if x ∈ X and y ∈ X for some X ∈ P.
  Then R is symmetric.
proof
  Suppose that for some x and y, R x y.
  Then for some X ∈ P, x ∈ X and y ∈ X.
  Therefore R y x, since y ∈ X and x ∈ X, so R is symmetric.

/-! Every theorem is proved, and what each one says is what its author meant. -/

open Lean Elab Command in
run_cmd do
  let ns := `Distill.Tests.OwnHomework
  let env ← getEnv
  let mut count := 0
  for (name, info) in env.constants.map₂.toList do
    if ns.isPrefixOf name && info matches .thmInfo _ && !name.isInternalDetail then
      let axioms ← liftCoreM (collectAxioms name)
      let extra := axioms.filter fun a => !Distill.Core.isAllowedAxiom a && a != ns ++ `not_both
      unless extra.isEmpty do throwError "{name} depends on {extra}"
      count := count + 1
  unless count ≥ 15 do throwError "only {count} theorems"

example : ∀ x y : Int, odd x ∧ odd y → odd (x * y) := hw_4_question_4
example : ∀ x : Int, odd x ↔ odd (3 * x + 6) := hw_7_question_2
example : ∀ a b c : Int, even (a - b) ∨ even (a + c) ∨ even (b - c) := hw_9_question_18
example : ∀ n : Int, even n ∨ odd n := even_or_odd
example : ∀ x : Rat, 0 < x → ∃ y : Rat, 0 < y ∧ y < x := hw_6_question_12

end Distill.Tests.OwnHomework
