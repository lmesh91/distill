import Distill.Course

/-!
# Putnam 2024 A1, as somebody writes it

For which positive integers n are there positive integers a, b and c with 2a^n + 3b^n = 4c^n? The statement and each of these proofs were written for a reader,
and not for Distill. What has to work for that: an integer as an exponent, "there exist … if and only if …", a value that satisfies conditions nobody mentions,
"we may assume that gcd(a, b, c) = 1", what divides a power, and squares modulo 3.
-/

namespace Distill.Tests.Putnam2024A1

open Distill Distill.English

distill theorem by the greatest common divisor
  Let n be a positive integer. Then there exists positive integers a, b, and c satisfying 2a^n+3b^n=4c^n if and only if n=1.
proof
  Suppose n=1. Let a=1, b=2, and c=2. Then 2a^n+3b^n=4c^n.
  Conversely, suppose there exist positive integers a, b, and c satisfying 2a^n+3b^n=4c^n.
  Suppose for contradiction that n ≥ 2.
  We may assume that gcd(a, b, c) = 1.
  Case 1: n = 2. Then 2a^2+3b^2=4c^2. So 3 divides a and 3 divides c. Then 9 divides 3b^2, so 3 divides b^2, and 3 divides b. This contradicts gcd(a, b, c) = 1.
  Case 2: n ≥ 3. Then b^n is even, so b is even. Then a^n is even, so a is even. Then c^n is even, so c is even. This contradicts gcd(a, b, c) = 1.

-- "n = 1" is not said of the a, b and c.
example : ∀ n : Int, 0 < n → ((∃ a b c : Int, 0 < a ∧ 0 < b ∧ 0 < c ∧ 2 * a ^ n.toNat + 3 * b ^ n.toNat = 4 * c ^ n.toNat) ↔ n = 1) :=
  @by_the_greatest_common_divisor

/-! ## As somebody wrote it who knows nothing of Distill, word for word -/

distill theorem by a tester
  Let n be a positive integer. Then there exist positive integers a, b, and c satisfying 2a^n + 3b^n = 4c^n if and only if n = 1.
proof
  Suppose first that n = 1. Then a = 1, b = 2, c = 2 works, since 2 * 1 + 3 * 2 = 8 = 4 * 2.

  Conversely, suppose that there exist positive integers a, b, and c with 2a^n + 3b^n = 4c^n, and suppose for contradiction that n is not 1. Then n >= 2. Dividing a, b, and c by their greatest common divisor, we may assume that gcd(a, b, c) = 1.

  Since 3b^n = 4c^n - 2a^n is even, b is even. Hence b^n is divisible by 4, because n >= 2. So 2a^n = 4c^n - 3b^n is divisible by 4, and therefore a^n is even. Thus a is even.

  If n >= 3, then a^n and b^n are both divisible by 8, so 4c^n = 2a^n + 3b^n is divisible by 8. Hence c^n is even, and so c is even. This contradicts gcd(a, b, c) = 1.

  If n = 2, write a = 2x and b = 2y. Then 8x^2 + 12y^2 = 4c^2, so c^2 = 2x^2 + 3y^2. Since a and b are even and gcd(a, b, c) = 1, c is odd. Hence y is odd. Then c^2 and y^2 are both congruent to 1 modulo 8, so 2x^2 = c^2 - 3y^2 is congruent to 6 modulo 8. Hence x^2 is congruent to 3 modulo 4, which is impossible. So n = 1.

/-! ## By infinite descent, as a second tester wrote it, word for word -/

distill theorem by descent
  Let n be a positive integer. Then there exist positive integers a, b, and c satisfying 2a^n + 3b^n = 4c^n if and only if n = 1.
proof
  If n = 1, then a = 1, b = 2, c = 2 works, since 2·1 + 3·2 = 8 = 4·2.

  Now let n ≥ 2 and suppose, for contradiction, that there are positive integers a, b, c with 2a^n + 3b^n = 4c^n. Among all such triples choose one with a + b + c minimal.

  Case 1: n = 2. Then 2a^2 + 3b^2 = 4c^2. Reducing modulo 3 gives 2a^2 ≡ c^2 (mod 3). The squares modulo 3 are 0 and 1, so if a were not divisible by 3 we would have c^2 ≡ 2 (mod 3), which is impossible. Hence 3 divides a, and therefore 3 divides c^2, so 3 divides c. Now 3b^2 = 4c^2 - 2a^2 is divisible by 9, so 3 divides b^2 and hence 3 divides b. But then (a/3, b/3, c/3) is a solution in positive integers with a smaller sum, contradicting minimality.

  Case 2: n ≥ 3. Since 3b^n = 4c^n - 2a^n is even, b is even. Write b = 2y. Then 2a^n = 4c^n - 3·2^n·y^n is divisible by 4, so a^n is even and a is even. Write a = 2x. Then 4c^n = 2^(n+1) x^n + 3·2^n y^n. Since n ≥ 3, the right-hand side is divisible by 8, so c^n is even and c is even. Write c = 2z. Dividing the equation by 2^n gives 2x^n + 3y^n = 4z^n, so (x, y, z) is a solution with x + y + z < a + b + c, which contradicts the minimality of a + b + c.

  Hence there is no solution when n ≥ 2, and the theorem is proved. ∎

example : ∀ n : Int, 0 < n → ((∃ a b c : Int, 0 < a ∧ 0 < b ∧ 0 < c ∧ 2 * a ^ n.toNat + 3 * b ^ n.toNat = 4 * c ^ n.toNat) ↔ n = 1) := @by_descent

/-- info: 'Distill.Tests.Putnam2024A1.by_descent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms by_descent

/-! ## The same proof with no other thread

Lean works like this on a file where a sentence is half typed. What it then checks by itself was counted as part of a search, and "both congruent to 1 modulo 8" was refused. -/

set_option Elab.async false in
distill theorem by a tester on one thread
  Let n be a positive integer. Then there exist positive integers a, b, and c satisfying 2a^n + 3b^n = 4c^n if and only if n = 1.
proof
  Suppose first that n = 1. Then a = 1, b = 2, c = 2 works, since 2 * 1 + 3 * 2 = 8 = 4 * 2.

  Conversely, suppose that there exist positive integers a, b, and c with 2a^n + 3b^n = 4c^n, and suppose for contradiction that n is not 1. Then n >= 2. Dividing a, b, and c by their greatest common divisor, we may assume that gcd(a, b, c) = 1.

  Since 3b^n = 4c^n - 2a^n is even, b is even. Hence b^n is divisible by 4, because n >= 2. So 2a^n = 4c^n - 3b^n is divisible by 4, and therefore a^n is even. Thus a is even.

  If n >= 3, then a^n and b^n are both divisible by 8, so 4c^n = 2a^n + 3b^n is divisible by 8. Hence c^n is even, and so c is even. This contradicts gcd(a, b, c) = 1.

  If n = 2, write a = 2x and b = 2y. Then 8x^2 + 12y^2 = 4c^2, so c^2 = 2x^2 + 3y^2. Since a and b are even and gcd(a, b, c) = 1, c is odd. Hence y is odd. Then c^2 and y^2 are both congruent to 1 modulo 8, so 2x^2 = c^2 - 3y^2 is congruent to 6 modulo 8. Hence x^2 is congruent to 3 modulo 4, which is impossible. So n = 1.

/-! ## The four ways to say that a = 1, b = 2 and c = 2 is a solution -/

distill theorem short
  Let n be a positive integer. If n = 1, then there exist positive integers a, b, and c satisfying 2a^n+3b^n=4c^n.
proof
  Suppose n=1. Let a=1, b=2, and c=2. Then 2a^n+3b^n=4c^n.

distill theorem one inequality at a time
  Let n be a positive integer. If n = 1, then there exist positive integers a, b, and c satisfying 2a^n+3b^n=4c^n.
proof
  Suppose that n=1. Let a=1, b=2, and c=2. Then 0<a, 0<b, 0<c, and 2a^n+3b^n=4c^n by arithmetic.

distill theorem positive together
  Let n be a positive integer. If n = 1, then there exist positive integers a, b, and c satisfying 2a^n+3b^n=4c^n.
proof
  Suppose that n=1. Let a=1, b=2, and c=2. Then a, b, and c are positive and 2a^n+3b^n=4c^n by arithmetic.

distill theorem with a conclusion
  Let n be a positive integer. If n = 1, then there exist positive integers a, b, and c satisfying 2a^n+3b^n=4c^n.
proof
  Suppose that n=1. Let a=1, b=2, and c=2. Then a, b, and c are positive and 2a^n+3b^n=4c^n by arithmetic. Hence there exists positive integers a, b, and c satisfying 2a^n+3b^n=4c^n.

/-- error: Distill cannot see that this follows from what is known so far. In fact, it is false -/
#guard_msgs (substring := true) in
distill theorem not a solution
  Let n be a positive integer. If n = 1, then there exist positive integers a, b, and c satisfying 2a^n+3b^n=4c^n.
proof
  Suppose n=1. Let a=1, b=2, and c=3. Then 2a^n+3b^n=4c^n.

-- What is left out has to hold: here `a` is not positive.
/-- warning: This proof is not finished -/
#guard_msgs (substring := true) in
distill theorem not positive
  Let n be a positive integer. If n = 1, then there exist positive integers a, b, and c satisfying 2a^n+3b^n=4c^n.
proof
  Suppose n=1. Let a=-1, b=2, and c=1. Then 2a^n+3b^n=4c^n.

end Distill.Tests.Putnam2024A1
