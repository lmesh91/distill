import Distill.Course
set_option distill.stepSize "small"
open Distill Distill.English

distill theorem Lemma 1
  For every integer n, if n is odd then n^2 is odd.
proof
  Suppose that n is odd.
  Then by the definition of odd, there exists an integer k such that n=2k+1.
  Therefore n^2=(2k+1)^2=4k^2+4k+1=2(2k^2+2k)+1, so n^2 is odd by definition.

distill lemma Lemma 2
  If n^2 is odd, then n is odd.
proof
  We will use the contrapositive.
  Suppose that n is not odd.
  Then n is even, and so there exists an integer k such that n = 2k.
  Therefore n^2=(2k)^2=4k^2=2(2k^2) by arithmetic, so n^2 is even by definition.
  Hence n^2 is not odd.

distill lemma Corollary 1
  If n is even, then n^2 is even.
proof
  We use the contrapositive.
  Suppose that n^2 is not even. Then n^2 is odd.
  By Lemma 2, n is odd. Hence n is not even.

distill lemma Corollary 2
  If n^2 is even, then n is even.
proof
  We use the contrapositive.
  Suppose that n is not even. Then n is odd.
  By Lemma 1, n^2 is odd. Hence n^2 is not even.

distill def congruence
  Let n and r be integers, and b be a positive integer.
  We say that n is congruent to r modulo b if there exists an integer k such that n=bk+r.

distill lemma Lemma 3
  For every integer n, n^2 is congruent to 0 modulo 4 or n^2 is congruent to 1 modulo 4.
proof
  We know that n is even or n is odd.
  Case 1: n is even.
    Then by definition n=2k for some integer k.
    Therefore n^2=(2k)^2=4k^2=4k^2+0, so n^2 is congruent to 0 modulo 4 by definition.
  Case 2: n is odd.
    Then by definition n=2k+1 for some integer k.
    Therefore n^2=(2k+1)^2=4k^2+4k+1=4(k^2+k)+1, so n^2 is congruent to 1 modulo 4 by definition.

distill lemma Corollary 3
  If n is odd, then n^2 is congruent to 1 modulo 4.
proof
  Suppose that n is odd.
  Then there exists an integer k such that n=2k+1.
  Then n^2=(2k+1)^2=4(k^2+k)+1, so n^2 is congruent to 1 modulo 4 by definition.

distill def Pythagorean triple
  Let a, b, and c be positive integers.
  We say that a, b, and c form a Pythagorean triple if a^2+b^2=c^2.

distill lemma Lemma 4
  Let a, b, and c be positive integers. Suppose that a, b, and c form a Pythagorean triple.
  Then a and b are not both odd.
proof
  Suppose for contradiction that a is odd and b is odd.
  By Corollary 3, a^2 is congruent to 1 modulo 4 and b^2 is congruent to 1 modulo 4.
  Therefore there exist integers j and k such that a^2=4j+1 and b^2=4k+1.
  We have a^2+b^2=c^2 by the definition of Pythagorean triple.
  Then c^2=a^2+b^2=4j+1+4k+1=4(j+k)+2.
  So c^2 is congruent to 2 modulo 4 by the definition of congruence.
  By Lemma 3, c^2 is congruent to 0 modulo 4 or c^2 is congruent to 1 modulo 4.
  This is a contradiction.

distill lemma Lemma 5
  Let m and n be odd integers. Then mn is odd.
proof
  By the definition of odd, there exist integers i and j such that m=2i+1 and n=2j+1.
  Then mn=(2i+1)(2j+1)=4ij+2i+2j+1=2(2ij+i+j)+1, so mn is odd by the definition of odd.
