import Distill

/-!
# What an author did not say

Lean can always find some theorem in a statement. If it had to choose, or to put sentences into another order, the
author has to know, because it can be another theorem than the one that was meant.
-/

open Distill Distill.English

/-! ## Which numbers

Each object is judged by itself: what is said of others does not matter. -/

/-- warning: Nothing says what kind of number x is, so Distill takes natural numbers. Say it, as in "Let x be an integer." -/
#guard_msgs in
distill theorem number alone
  Then x ≥ 0.
proof
  By arithmetic, x ≥ 0.

/-- warning: Nothing says what kind of number x is, so Distill takes natural numbers. Say it, as in "Let x be an integer." -/
#guard_msgs in
distill theorem number beside another one
  Let n be a natural number.
  Then x ≥ 0.
proof
  By arithmetic, x ≥ 0.

/-- warning: Nothing says what kind of number x is, so Distill takes natural numbers. Say it, as in "Let x be an integer." -/
#guard_msgs in
distill theorem number beside a natural word
  Then x + 0 = x and "natural ℕ Nat" = "natural ℕ Nat".
proof
  exact ⟨Nat.add_zero x, rfl⟩

-- `y > k` says that `y` is a natural number, too, and nothing says it of `x` and `z`.
/-- warning: Nothing says what kind of number x and z are, so Distill takes natural numbers. Say it, as in "Let x and z be integers." -/
#guard_msgs in
distill theorem numbers beside one that is said
  Let k be a natural number.
  Suppose that x > z and y > k.
  Suppose that z > 5.
  Then y > 0.
proof
  By arithmetic, y > 0.

/--
warning: Nothing says what kind of number n is, so Distill takes natural numbers. Say it, as in "for every integer n"
---
warning: Nothing says what kind of number n is, so Distill takes natural numbers. Say it, as in "for every integer n"
-/
#guard_msgs in
distill theorem number inside
  Let m be an integer.
  Then for every n, n ≥ 0.
proof
  By arithmetic, for every n, n ≥ 0.

/-- warning: Nothing says what kind of numbers A and B are about, so Distill takes natural numbers. Say it, as in "Let A be a set of integers." -/
#guard_msgs in
distill theorem sets of numbers
  Let k be a natural number.
  Suppose that 3 ∈ A.
  Then 3 ∈ A ∪ B.
proof
  By the definition of union, 3 ∈ A ∪ B.

/-- warning: Nothing says what kind of number y is, so Distill takes natural numbers. Say it, as in "Let y be an integer." -/
#guard_msgs in
distill example
  Let n be a natural number.
  Then y + 1 > 0.
proof
  By arithmetic, y + 1 > 0.

/-! What is said, or follows from what is said, needs no question. -/

#guard_msgs in
distill theorem number that is said
  Let x be a natural number.
  Then x ≥ 0.
proof
  By arithmetic, x ≥ 0.

#guard_msgs in
distill theorem number that a function determines
  Let f be a function from Nat to Nat.
  Suppose that f x = 3.
  Then f x > 2.
proof
  By arithmetic, f x > 2.

#guard_msgs in
distill theorem numbers that another one determines
  Let n be an integer.
  Suppose that x = n + 1 and y = x + 1.
  Then y = n + 2.
proof
  By arithmetic, y = n + 2.

-- `ℤ` is the integers without anybody saying so, and what a library has is not made up.
#guard_msgs in
distill theorem integers without a word
  Let f be a function from ℤ to ℤ.
  Let n ∈ ℤ.
  Then f(n) = f(n).
proof
  Therefore, f(n) = f(n).

example (f : Int → Int) (n : Int) : f n = f n := integers_without_a_word f n

/-- error: 'ℝ' has no meaning in this file. These numbers are not in Lean itself, and need a library such as Mathlib -/
#guard_msgs in
distill theorem symbol without a meaning
  Let f be a function from ℝ to ℝ.
  Then f = f.
proof
  Therefore, f = f.

/-! ## Assumptions after the conclusion -/

/-- error: This comes after the conclusion, so it is not clear whether the theorem assumes it. Put it before the conclusion if it does -/
#guard_msgs in
distill theorem assumption after the conclusion
  Let x be an integer.
  Then x is positive.
  Suppose that x is positive.
proof
  Therefore, x is positive.

/-- error: This comes after the conclusion, so it is not clear whether the theorem assumes it. Put it before the conclusion if it does -/
#guard_msgs in
distill theorem false and then assumed
  Then False.
  Suppose that False.
proof
  Therefore, False.

/-- error: This comes after the conclusion, so it is not clear whether the theorem assumes it. Put it before the conclusion if it does -/
#guard_msgs in
distill theorem object after the conclusion
  Then x * x = x * x.
  Let x be an integer.
proof
  Therefore, x * x = x * x.

#guard_msgs in
distill theorem assumption before the conclusion
  Let x be an integer.
  Suppose that x is positive.
  Then x is positive.
proof
  Therefore, x is positive.

/-! ## Claims, and names that sentences share

"If P, then Q" is about claims, and not about the elements of a type `P`. What two sentences name is the same
object, and "if n is even, …" by itself is about every `n`. -/

distill theorem chain of claims
  If P implies Q and Q implies R, then P implies R.
proof
  Proof omitted.

example : ∀ P Q R : Prop, (P → Q) ∧ (Q → R) → P → R := chain_of_claims

distill theorem contrapositive of claims
  Suppose that ¬Q implies ¬P. Then P implies Q.
proof
  Proof omitted.

example : ∀ P Q : Prop, (¬Q → ¬P) → P → Q := fun _ _ => contrapositive_of_claims

distill theorem claims in symbols
  Suppose P → Q and Q → R.
  Then P → R.
proof
  Proof omitted.

example : ∀ P Q R : Prop, (P → Q) → (Q → R) → P → R := fun _ _ _ => claims_in_symbols

distill theorem about every object
  Let A and B be sets.
  Suppose that if x ∈ A, then x ∈ B.
  Then A ⊆ B.
proof
  Proof omitted.

example : ∀ {α : Type} (A B : Distill.Set α), (∀ x, x ∈ A → x ∈ B) → A ⊆ B := @about_every_object

/-! ## Every kind of number that Lean can choose, wherever it is used -/

-- The warning is at the sentence that is about `x`.
/--
@ +3:2...13
warning: Nothing says what kind of number x is, so Distill takes natural numbers. Say it, as in "Let x be an integer."
-/
#guard_msgs (positions := true, drop info, warning) in
distill theorem number in a later sentence
  Let n be a natural number.
  Then x ≥ 0.
proof
  By arithmetic, x ≥ 0.

-- `&&&` does not exist for every kind of number, so a second reading of this fails.
/-- warning: Nothing says what kind of number x is, so Distill takes natural numbers. Say it, as in "Let x be an integer." -/
#guard_msgs in
distill theorem number with an operation of its own
  Then x &&& 0 = 0.
proof
  simp

/-- warning: Nothing says what kind of number m is, so Distill takes natural numbers. Say it, as in "for every integer m" -/
#guard_msgs in
distill theorem every number with an operation of its own
  For every m, m &&& 0 = 0.
proof
  simp

#guard_msgs in
distill theorem said number with an operation of its own
  For every natural number m, m &&& 0 = 0 and 5 &&& 3 = 1.
proof
  simp

/-- warning: Nothing says what kind of number x is, so Distill takes integers. Say it, as in "Let x be an integer." -/
#guard_msgs in
distill theorem number with a sign
  Then -x = -x.
proof
  rfl

/-- warning: Nothing says what kind of number x is, so Distill takes floating-point numbers. Say it, as in "Let x be a rational number." -/
#guard_msgs in
distill theorem number with a decimal
  Suppose that x = 0.5.
  Then x = 0.5.
proof
  Therefore, x = 0.5.

/-- warning: Nothing says what kind of number x is, so Distill takes natural numbers. Say it, as in "Let x be an integer." -/
#guard_msgs in
distill example
  Then x ≥ 0.
proof
  By arithmetic, x ≥ 0.

-- What is said is not asked again, whatever else is in the sentence.
#guard_msgs (warning, drop info) in
set_option linter.unusedVariables false in
distill theorem said for two
  For all integers a and b, if a^2 = b^2 and a = b and 5 &&& 3 = 1 then b = a.
proof
  Let a and b be integers.
  Suppose that a^2 = b^2 and a = b and 5 &&& 3 = 1.
  Then b = a.

/-! ## Arithmetic that rounds

Lean takes `1 - 2` for a natural number, which is 0. That is asked about wherever a sentence says it. -/

/--
warning: 1 - 2 is 0 here: nothing says which numbers are meant, so Distill takes natural numbers, and none of them is negative. For the integer, write (1 : Int) - 2.
---
warning: 1 - 2 is 0 here: nothing says which numbers are meant, so Distill takes natural numbers, and none of them is negative. For the integer, write (1 : Int) - 2.
-/
#guard_msgs in
distill theorem difference that rounds
  1 - 2 = 0.
proof
  Clearly, 1 - 2 = 0.

/--
warning: 1 / 2 is 0 here: nothing says which numbers are meant, so Distill takes whole numbers and rounds down. For the fraction, write (1 : Rat) / 2.
---
warning: 1 / 2 is 0 here: nothing says which numbers are meant, so Distill takes whole numbers and rounds down. For the fraction, write (1 : Rat) / 2.
-/
#guard_msgs in
distill theorem quotient that rounds
  1 / 2 = 0.
proof
  By arithmetic, 1 / 2 = 0.

-- The integers are about `n`, and not about `1 - 2`.
/-- warning: 1 - 2 is 0 here: nothing says which numbers are meant, so Distill takes natural numbers, and none of them is negative. For the integer, write (1 : Int) - 2. -/
#guard_msgs in
distill theorem difference beside an integer
  Let n be an integer.
  Then n = n and 1 - 2 = 0.
proof
  exact ⟨rfl, rfl⟩

-- What is said, or the same for all numbers, or the usual result needs no question.
#guard_msgs in
distill theorem arithmetic that is said
  Let x be a rational number.
  Then x = x and (1 : Nat) - 2 = 0 and 6 / 2 = 3 and 5 - 2 = 3 and (1 : Int) - 2 = -1 and (1 : Rat) / 2 = 1 / 2.
proof
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

#guard_msgs in
distill theorem fraction
  Let x be a rational number.
  Suppose that x = 1 / 2.
  Then 2 * x = 1.
proof
  By arithmetic, 2 * x = 1.

-- Lean says what it says. Its translation has to say which numbers these are.
#guard_msgs in
theorem roundsInLean : 1 - 2 = 0 := rfl

run_cmd Lean.Elab.Command.liftTermElabM do
  let said ← Distill.Core.ppClaim (← Lean.getConstInfo ``roundsInLean).type
  unless (said.splitOn "Nat").length > 1 do throwError "{said} says nothing about the numbers"
