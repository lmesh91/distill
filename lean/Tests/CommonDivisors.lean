import Distill.Course

/-!
# Common divisors, reductions, and what divides a power
-/

namespace Distill.Tests.CommonDivisors

open Distill Distill.English

/-! ## Reading -/

distill theorem of three
  Let a, b, and c be integers. Suppose that gcd(a, b, c) = 1. Then a, b, and c are coprime.
proof
  Then a, b, and c are coprime.
example : ∀ a b c : Int, Int.gcd (Int.gcd a b) c = 1 → Int.gcd (Int.gcd a b) c = 1 := @of_three

distill theorem in words
  Let a, b, and c be natural numbers. Then the greatest common divisor of a, b, and c is gcd(a, b, c).
proof
  Then the greatest common divisor of a, b, and c is gcd(a, b, c).
example : ∀ a b c : Nat, Nat.gcd (Nat.gcd a b) c = Nat.gcd (Nat.gcd a b) c := @in_words

distill theorem of two
  Let a be a natural number and b be an integer. Suppose a and b are coprime. Then gcd(a, b) = 1.
proof
  Then gcd(a, b) = 1.
example : ∀ (a : Nat) (b : Int), Int.gcd a b = 1 → Int.gcd a b = 1 := @of_two

distill theorem a list of sets
  Let A, B, and C be sets. Then the union of A, B, and C is A ∪ B ∪ C.
proof
  Then the union of A, B, and C is A ∪ B ∪ C.

/-- error: -/
#guard_msgs (substring := true) in
distill theorem no list
  Let a, b, and c be integers. Then the difference of a, b, and c is 1.
proof
  Proof omitted.

distill theorem mixed kinds
  Let n be a natural number and a be an integer. Suppose n divides a. Then n ∣ a.
proof
  Then n ∣ a.
example : ∀ (n : Nat) (a : Int), (n : Int) ∣ a → (n : Int) ∣ a := @mixed_kinds

/-! ## Reductions -/

distill theorem may assume
  Let a and b be positive integers. Then a^2 ≠ 2b^2.
proof
  Suppose for contradiction that a^2 = 2b^2.
  We may assume that gcd(a, b) = 1.
  Then a^2 is even, so a is even. Let k be an integer such that a = 2k.
  Then 4k^2 = 2b^2, so b^2 = 2k^2. So b^2 is even, and b is even.
  This contradicts gcd(a, b) = 1.

distill theorem in other words
  Let a, b, and c be positive integers. Suppose that a^2 + b^2 = 3c^2. Then 1 = 2.
proof
  Without loss of generality, let gcd(a, b, c) = 1.
  Then 3 divides a and 3 divides b. So 9 divides 3c^2. So 3 divides c^2, and 3 divides c.
  This contradicts gcd(a, b, c) = 1.

-- The equation is not one that can be divided, so the author is asked.
/--
warning: This step needs a proof that '1 = 2', given that for all integers 'y', 'z', and 'w', if '0 < y', '0 < z', '0 < w', 'y ^ 2 + z = w ^ 2', and 'y', 'z', and 'w' are coprime, then '1 = 2' and that 'a', 'b', and 'c' are not coprime. Show this in indented steps under the sentence.
---
error: Distill cannot see that this follows from what is known so far. Say which facts it follows from with 'since', or add a step before it
-/
#guard_msgs in
distill theorem asks
  Let a, b, and c be positive integers. Suppose that a^2 + b = c^2. Then 1 = 2.
proof
  We may assume that gcd(a, b, c) = 1.
  Then 1 = 2.

-- And the author can show it.
distill theorem shown by the author
  Let a and b be integers. Suppose that a = b or b = a. Then a * b = b * b.
proof
  We may assume that a ≤ b.
    Then a = b.
    Hence a * b = b * b.
  Then a = b. Hence a * b = b * b.

/-! ## Powers -/

/-! On the way to something, these are known. What is to be shown is not: "n^2 is even, so n is even" would be the whole of many exercises. Then the author names
the reason. -/

distill theorem on the way
  Let b be an integer and n be a natural number. Suppose that b^n is even and n ≥ 3. Then 2b^n is divisible by 16.
proof
  Then b is even. Then 8 divides b^n. So 2b^n is divisible by 16.

/-- error: this is what is to be shown, so Distill asks why it follows. A sentence can give the reason, as in 'by divisibility of powers' -/
#guard_msgs in
distill theorem all there is to show
  Let b be an integer. Suppose that b^2 is even. Then b is even.
proof
  Then b is even.

distill theorem with the reason
  Let b be an integer. Suppose that b^2 is even. Then b is even.
proof
  Then b is even by Euclid's lemma.

/-- In fact, it is false for b = 2 and n = 2 -/
#guard_msgs (substring := true) in
distill theorem no multiple of eight
  Let b be an integer and n be a natural number. Suppose that b is even and n ≥ 2. Then b^n is divisible by 8.
proof
  Then b^n is divisible by 8.

/-- error: it does not follow by Euclid's lemma -/
#guard_msgs (substring := true) in
distill theorem four is not prime
  Let b be an integer. Suppose that 4 divides b^2. Then 4 divides b.
proof
  Then 4 divides b by Euclid's lemma.

distill theorem remainders of squares
  Let a be an integer. Then a^2 ≡ 0 (mod 3) or a^2 ≡ 1 (mod 3).
proof
  By looking at all remainders, a^2 ≡ 0 (mod 3) or a^2 ≡ 1 (mod 3).

distill theorem squares modulo three
  Let a, b, and c be integers. Suppose 2a^2+3b^2=4c^2. Then a + c is divisible by 3.
proof
  Then 3 divides a and 3 divides c. So 3 divides a + c.

/-! ## A number with some property -/

distill theorem let k be
  Let a be an integer. Suppose that a is even. Then a + 2 is even.
proof
  Let k be an integer such that a = 2k.
  Then a + 2 = 2(k + 1). Therefore a + 2 is even.

-- `a` can be negative, and then there is none.
/-- warning: This step needs a proof that there exists a natural number 'k' such that 'a = 2 * k' -/
#guard_msgs (substring := true) in
distill theorem let k be another kind
  Let a be an integer. Suppose that a is even. Then a + 2 is even.
proof
  Let k be a natural number such that a = 2k.

/-! ## An integer as exponent -/

/--
warning: This proof is omitted.
---
warning: 'a ^ n' is 1 here if 'n' is negative, since these are whole numbers. Say before it that 'n ≥ 0'.
-/
#guard_msgs in
distill theorem can be negative
  Let n and a be integers. Then a^n = a^n.
proof
  Proof omitted.

distill theorem not negative
  Let a be an integer. Then for every positive integer k, a^k = a^k.
proof
  Let k be a positive integer. Then a^k = a^k.

-- Fractions have a power for each integer.
distill theorem of a fraction
  Let x be a rational number and k be an integer. Suppose x ≠ 0. Then x^k = x^k.
proof
  Then x^k = x^k.
example : ∀ (x : Rat) (k : Int), x ≠ 0 → x ^ k = x ^ k := @of_a_fraction

/-! ## A method for numbers mentions every fact that is known

So what the proof mentions does not say what the step needs. -/

/-- warning: This gives as a reason that 'b' is even, but that is not needed to see that '4 ∣ a ^ 2'. -/
#guard_msgs in
distill theorem the other number
  Let a and b be integers. Suppose a is even and b is even. Then 4 divides a^2 + 4.
proof
  Since b is even, 4 divides a^2. So 4 divides a^2 + 4.

/--
warning: This gives as a reason that 'b' is even, but that is not needed to see that 'a ^ 2' is even.
---
warning: This gives as a reason that 'a' is even, but that is not needed to see that 'b ^ 2' is even.
-/
#guard_msgs in
distill theorem crossed
  Let a and b be integers. Suppose a is even and b is even. Then a^2 + b^2 + 2 is even.
proof
  Then a^2 is even since b is even. Then b^2 is even since a is even. So a^2 + b^2 + 2 is even.

#guard_msgs in
distill theorem the right number
  Let a and b be integers. Suppose a is even and b is even. Then 4 divides a^2 + 4.
proof
  Since a is even, 4 divides a^2. So 4 divides a^2 + 4.

-- "4 divides a" says more, and would be enough by itself. That does not make the reason wrong.
#guard_msgs in
distill theorem one of two that would do
  Let a be an integer. Suppose 4 divides a. Then 4 divides a^2.
proof
  Then a is even. Since a is even, 4 divides a^2.

/-- warning: This gives as a reason that 'b' is even, but that is not needed to see that '4 ∣ a ^ 2'. -/
#guard_msgs in
distill theorem among other facts
  Let a, b, c, and d be integers. Suppose a is even and b is even and c is odd and d is odd. Then a^2 + 4 is divisible by 4.
proof
  Since b is even, 4 divides a^2. So a^2 + 4 is divisible by 4.

-- `omega` has a number for each of "c^2 is odd" and "d + n is even", and uses neither.
/-- warning: This gives as a reason that 'd + n' is even, but that is not needed to see that '4 ∣ a ^ 2'. -/
#guard_msgs in
distill theorem a number in a list
  Let a, b, c, d, and n be integers. Suppose a + b is even and b is even and c^2 is odd and d + n is even. Then a^2 + 4 is divisible by 4.
proof
  Since d + n is even, 4 divides a^2. So a^2 + 4 is divisible by 4.

/-- warning: This gives as a reason that 'b' is even, but that is not needed to see that '8 ∣ a ^ 3'. -/
#guard_msgs in
distill theorem a power of the other
  Let a, b, and c be integers. Suppose a is even and b is even and c^2 is even. Then a^3 + 8 is divisible by 8.
proof
  Since b is even, 8 divides a^3. So a^3 + 8 is divisible by 8.

-- The theorem says it in one piece, and Lean knows it in two.
#guard_msgs in
distill theorem both at once
  Let a, b, c, and n be integers. Suppose n > 1 and a is even and b is even and a^n + b^n = c^n. Then c^n + 4 is divisible by 4.
proof
  Since a and b are even, 4 divides c^n. So c^n + 4 is divisible by 4.
#guard_msgs in
distill theorem both at the end
  Let a, b, c, and n be integers. Suppose n > 1 and a and b are even and a^n + b^n = c^n. Then c^n + 4 is divisible by 4.
proof
  Then 4 divides c^n, since a and b are even. So c^n + 4 is divisible by 4.

-- The same where arithmetic is enough
#guard_msgs in
distill theorem a sum of squares
  Let a, b, and c be integers. Suppose c = a^2 + b^2 and a is even and b is even. Then c + 4 is divisible by 4.
proof
  Since a and b are even, 4 divides c. So c + 4 is divisible by 4.
#guard_msgs in
distill theorem a square and a number
  Let a, b, and c be integers. Suppose c = a^2 + b and a is even and b is even. Then c + 2 is even.
proof
  Since a and b are even, c is even. So c + 2 is even.

/-- warning: This gives as a reason that 'a' and 'd' are even, but that is not needed to see that '4 ∣ c ^ n'. -/
#guard_msgs in
distill theorem half of it is wrong
  Let a, b, c, d, and n be integers. Suppose n > 1 and a is even and b is even and d is even and a^n + b^n = c^n. Then c^n + 4 is divisible by 4.
proof
  Since a and d are even, 4 divides c^n. So c^n + 4 is divisible by 4.

end Distill.Tests.CommonDivisors
