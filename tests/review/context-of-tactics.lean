import Distill.Course
open Distill Distill.English

distill lemma square of an odd number
  If n is odd, then n^2 is odd.
proof
  Suppose that n is odd.
  Then by the definition of odd, there exists an integer k such that n = 2k + 1.
  Therefore n^2 = (2k+1)^2 = 4k^2+4k+1 = 2(2k^2+2k)+1 by arithmetic.
  Hence by the definition of odd, n^2 is odd.

distill def Pythagorean triple
  Let a, b, and c be integers.
  We say that a, b, and c form a Pythagorean triple if a^2 + b^2 = c^2.

distill theorem sum of squares
  Let a and b be integers. Suppose that a and b are even. Then a^2 + b^2 is even.
proof
  Then a^2 is even and b^2 is even.
  So a^2 = 2j and b^2 = 2k for some integers j and k.
  Therefore a^2 + b^2 = 2j + 2k = 2(j + k).
  Hence a^2 + b^2 is even.

distill theorem a triple
  Let a, b, and c be integers. Suppose that a^2 + b^2 = c^2 and a^2 is odd. Then c^2 - b^2 is odd.
proof
  Then a, b, and c form a Pythagorean triple.
  We have c^2 - b^2 = a^2.
  Hence c^2 - b^2 is odd.
