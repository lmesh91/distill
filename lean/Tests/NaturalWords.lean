import Distill.Course

/-!
# Sentences that people write without knowing Distill

A tester who knew nothing of Distill wrote proofs of Putnam 2024 A1. These are the kinds of sentences in them that could not be read, each in a small proof.
-/

namespace Distill.Tests.NaturalWords

open Distill Distill.English

/-! ## Values that work -/

distill theorem values that work
  Let n be a positive integer. If n = 1, then there exist positive integers a, b, and c satisfying 2a^n+3b^n=4c^n.
proof
  Suppose first that n = 1. Then a = 1, b = 2, c = 2 works.

distill theorem values with a calculation
  Let n be a positive integer. If n = 1, then there exist positive integers a, b, and c satisfying 2a^n+3b^n=4c^n.
proof
  Suppose n = 1. Then a = 1, b = 2, and c = 2 works, since 2 * 1 + 3 * 2 = 8 = 4 * 2.

distill theorem a triple
  Let n be a positive integer. If n = 1, then there exist positive integers a, b, and c satisfying 2a^n+3b^n=4c^n.
proof
  If n = 1, then (a, b, c) = (1, 2, 2) is a solution.

/-- warning: This step needs a proof -/
#guard_msgs (substring := true) in
distill theorem a triple that is none
  Let n be a positive integer. If n = 1, then there exist positive integers a, b, and c satisfying 2a^n+3b^n=4c^n.
proof
  If n = 1, then (a, b, c) = (1, 2, 3) is a solution.

/-! ## Cases without the word "case" -/

distill theorem first and now
  Let n be an integer. Then n^2 + n is even.
proof
  Suppose first that n is even. Then n^2 is even, so n^2 + n is even.
  Suppose now that n is odd. Then n^2 is odd, so n^2 + n is even.

distill theorem supposed twice
  Let n be an integer. Then n^2 + n is even.
proof
  Suppose that n is even. Then n^2 is even, so n^2 + n is even.
  Suppose that n is odd. Then n^2 is odd, so n^2 + n is even.

-- Only one case is no proof, and the sentence that looks at it alone is told so.
/-- error: it is not given that 'n' is even, so with this the proof is only about a special case -/
#guard_msgs (substring := true) in
distill theorem only one case
  Let n be an integer. Then n^2 + n is even.
proof
  Suppose that n is even. Then n^2 is even, so n^2 + n is even.

distill theorem if with something to do
  Let a be an integer. If a is even, then 4 divides a^2.
proof
  If a is even, write a = 2k. Then a^2 = 4k^2. So 4 divides a^2.

/-! ## Remainders -/

distill theorem modulo at the beginning
  Let a and b be integers. Suppose that a^2 + b^2 = 3c^2 for some integer c. Then a^2 + b^2 is divisible by 3.
proof
  Modulo 3 we get a^2 + b^2 = 0. So a^2 + b^2 is divisible by 3.

distill theorem squares
  Let a, b, and c be integers. Suppose that a^2 + b^2 = 3c^2. Then a and b are divisible by 3 or 1 = 2.
proof
  Modulo 3 we get a^2 + b^2 ≡ 0 (mod 3). Since squares are 0 or 1 modulo 3, both a^2 and b^2 are divisible by 3.
  So 3 divides a and 3 divides b by divisibility of powers. Hence a and b are divisible by 3 or 1 = 2.

distill theorem no square is 3 modulo 4
  Let x be an integer. Then x^2 is not congruent to 3 modulo 4.
proof
  Suppose for contradiction that x^2 is congruent to 3 modulo 4. This is impossible, since squares are 0 or 1 modulo 4.

/-- error: it has not been shown that -/
#guard_msgs (substring := true) in
distill theorem squares are not
  Let x be an integer. Then x^2 is not congruent to 1 modulo 4.
proof
  Suppose for contradiction that x^2 is congruent to 1 modulo 4. This is impossible, since squares are 0 or 2 modulo 4.

distill theorem is one modulo eight
  Let n be an integer. If n is odd, then n^2 is 1 modulo 8.
proof
  Suppose that n is odd. Then n^2 is 1 modulo 8 by looking at all remainders.

example : ∀ n : Int, Odd n → Congruent 8 (n ^ 2) 1 := @is_one_modulo_eight

/-! ## Symmetry -/

distill theorem by symmetry
  Let a and b be integers. Then a^2 + b^2 ≥ 2ab.
proof
  By symmetry, we may assume that a ≤ b. Then b = a + k for some integer k ≥ 0. So a^2 + b^2 = 2ab + k^2. Hence a^2 + b^2 ≥ 2ab.

distill theorem one of them
  Let a and b be integers. If ab is odd, then a + b is even.
proof
  We prove the contrapositive. Suppose that a + b is odd. Without loss of generality, suppose a is even.
  Then a = 2k for some integer k, so ab = 2(kb). So ab is not odd.

/-- warning: This step needs a proof that 'a ≤ b' -/
#guard_msgs (substring := true) in
distill theorem no symmetry
  Let a and b be integers. Then a ≤ b.
proof
  By symmetry, we may assume that a ≤ b. Then a ≤ b.

/-! ## Naturals, and letters that the reduction uses itself -/

distill theorem root of two
  Let a and b be positive natural numbers. Then a^2 ≠ 2b^2.
proof
  Suppose for contradiction that a^2 = 2b^2. Dividing a and b by their greatest common divisor, we may assume that gcd(a, b) = 1.
  Then a^2 is even, so a is even. So 4 divides a^2, and b^2 is even. Hence b is even. This contradicts gcd(a, b) = 1.

distill theorem with a d
  Let a and d be positive integers. Then a^3 ≠ 2d^3.
proof
  Suppose for contradiction that a^3 = 2d^3. We may assume that gcd(a, d) = 1.
  Then a^3 is even, so a is even. So 8 divides a^3, and d^3 is even. Hence d is even. This contradicts gcd(a, d) = 1.

/-! ## What the reviewers found -/

-- The names say which value is meant, and not the order.
/-- warning: This step needs a proof -/
#guard_msgs (substring := true) in
distill theorem the other way round
  There exist integers a and b such that a + b = 3 and a > b.
proof
  (b, a) = (2, 1) is a solution.

distill theorem by their names
  There exist integers a and b such that a + b = 3 and a > b.
proof
  (b, a) = (1, 2) is a solution.

/-- error: it is not given that 'x ∈ A', so with this the proof is only about a special case -/
#guard_msgs (substring := true) in
distill theorem half of the cases
  Let A, B, and C be sets. Suppose A ⊆ C and B ⊆ C. Then A ∪ B ⊆ C.
proof
  Let x ∈ A ∪ B. Suppose x ∈ A. Then x ∈ C since A ⊆ C. Hence x ∈ C.

/-- error: it is not given that 'x ∈ A', so with this the proof is only about a special case -/
#guard_msgs (substring := true) in
distill theorem half of the cases and something else
  Let A, B, and C be sets. Suppose A ⊆ C and B ⊆ C. Then A ∪ B ⊆ C.
proof
  Let x ∈ A ∪ B. Suppose x ∈ A. Then x ∈ C since A ⊆ C. We have 1 = 1. Hence x ∈ C.

distill theorem both cases
  Let A, B, and C be sets. Suppose A ⊆ C and B ⊆ C. Then A ∪ B ⊆ C.
proof
  Let x ∈ A ∪ B. Suppose x ∈ A. Then x ∈ C since A ⊆ C. Suppose x ∈ B. Then x ∈ C since B ⊆ C.

distill theorem both given
  Let n be an integer. Suppose n = 1 or n = 2. Then n < 3.
proof
  Suppose n = 1. Then n < 3. Suppose n = 2. Then n < 3.

/-- error: it is not given that 'x ∈ A', so with this the proof is only about a special case -/
#guard_msgs (substring := true) in
distill theorem half of the cases and what is to be shown
  Let A, B, and C be sets. Suppose A ⊆ C and B ⊆ C. Then A ∪ B ⊆ C.
proof
  Let x ∈ A ∪ B. Suppose x ∈ A. Then x ∈ C since A ⊆ C. We show that x ∈ C. Then x ∈ C.

distill theorem the other one now
  Let n be an integer. Suppose n = 1 or n = 2. Then n < 3.
proof
  Suppose n = 1. Then n < 3. Now n = 2, so n < 3.

distill theorem the other set now
  Let A, B, and C be sets. Suppose A ⊆ C and B ⊆ C. Then A ∪ B ⊆ C.
proof
  Let x ∈ A ∪ B. Suppose x ∈ A. Then x ∈ C since A ⊆ C. Now x ∈ B, so x ∈ C since B ⊆ C.

-- After a contradiction, what is left is a conclusion.
distill theorem by elimination
  Let n be an integer. Suppose that n is even or n = 5, and that n is odd. Then n = 5.
proof
  Suppose that n is even. This contradicts that n is odd. So n = 5.

distill theorem a natural number for a natural number
  Let a and b be positive natural numbers. Then a^2 ≠ 2b^2.
proof
  Suppose for contradiction that a^2 = 2b^2. We may assume that gcd(a, b) = 1. Then a^2 is even, so a is even. Let k be a natural number with a = 2k.
  Then 4k^2 = 2b^2, so b^2 = 2k^2. So b^2 is even, and b is even. This contradicts gcd(a, b) = 1.

/-- error: this is what is to be shown, so Distill asks why it follows -/
#guard_msgs (substring := true) in
distill theorem with another name
  Let b be an integer. Suppose that b^2 is even. Then b is even.
proof
  Let c = b. Then c is even. So b is even.

-- What shows a part together with another fact does not end it: the author still says it.
distill theorem subset and intersection
  Let A and B be sets. Then A ⊆ B if and only if A ∩ B = A.
proof
  First, suppose that A ⊆ B. We show that A ∩ B = A.
  Clearly A ∩ B ⊆ A. If x ∈ A, then x ∈ B, so x ∈ A ∩ B. Hence A ⊆ A ∩ B.
  Conversely, suppose that A ∩ B = A. Let x ∈ A. Then x ∈ A ∩ B, so x ∈ B.

-- A natural number can divide an integer, but that does not say that `a` is one and `b` the other.
/-- error: nothing above says what 'a' is -/
#guard_msgs (substring := true) in
distill theorem of which kind
  Suppose a divides b. Then a divides 2 * b.
proof
  Then a divides 2 * b.

namespace Own
-- "Square" is a name that an author can want.
structure Square where
  side : Int
distill noun Square "square"
distill theorem of a figure
  Let s be a square. Then s.side = s.side.
proof
  Then s.side = s.side.
end Own

/-! ## What stands beside a dot, and letters that are words -/

distill theorem a dot beside a prime
  Let a' and β be integers. Then a' · β = β · a'.
proof
  Then a' · β = β · a' by arithmetic.

distill theorem a letter that is no article
  Let m and n be even integers. Then m + n is even.
proof
  Write m = 2a and n = 2b with a, b ∈ ℤ. Then m + n = 2(a + b) is even.

end Distill.Tests.NaturalWords
