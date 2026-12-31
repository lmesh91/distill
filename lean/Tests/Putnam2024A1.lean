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
