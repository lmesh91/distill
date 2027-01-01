import Distill.Course
set_option distill.stepSize "small"
open Distill Distill.English

/- # UMS Proof Writing Workshop -/

distill lemma Lemma 1
  If n is odd, then n^2 is odd.
proof
  Suppose that n is odd.
  Then by the definition of odd, there exists an integer k such that n = 2k + 1.
  Therefore n^2 = (2k+1)^2 = 4k^2+4k+1 = 2(2k^2+2k)+1 by arithmetic.
  Hence by the definition of odd, n^2 is odd.
  
distill lemma Lemma 2
  If n^2 is odd, then n is odd.
proof
  We will use the contrapositive.
  Suppose that n is not odd.
  Then n is even, and so there exists an integer k such that n = 2k.
  Therefore n^2=(2k)^2=4k^2=2(2k^2) by arithmetic.
  Hence n^2 is even by the definition of even.
  Therefore n^2 is not odd.
  
distill lemma Corollary to Lemma 2
  If n is even, then n^2 is even.
proof
 We will use the contrapositive. Suppose that n^2 is not even.
 Then n^2 is odd. Therefore, by Lemma 2, n is odd.
 Hence n is not even.

distill lemma Corollary to Lemma 1
  If n^2 is even, then n is even.
proof
  Suppose that n is not even. Then n is odd.
  By Lemma 1, this implies n^2 is odd. So n^2 is not even.
  
distill lemma Lemma 3
  For every integer n, n^2 ≡ 0 (mod 4) or n^2 ≡ 1 (mod 4).
proof
  We know that n is either even or odd.
  Case 1: n is even.
    By definition n=2k for some k. Therefore n^2=4(k^2), so n^2≡ 0(mod 4).
  Case 2: n is odd.
    By definition n=2k+1 for some k. Therefore n^2=4(k^2+k)+1, so n^2≡ 1 (mod 4).
  
distill lemma Corollary to Lemma 3
  If n is odd, then n^2≡ 1 (mod 4).
proof
  Suppose that n is odd.
  By Lemma 3, either n^2 ≡ 0 (mod 4) or n^2 ≡ 1 (mod 4).
  Case 1: n^2 ≡ 0 (mod 4).
      By definition, n^2=4k for some integer k.
      Hence n^2=2(2k), so n^2 is even.
      By Lemma 1, n^2 is odd since n is odd. This is a contradiction.
  Case 2: n^2 ≡ 1 (mod 4).
    Trivially n^2 ≡ 1 (mod 4).

distill def Pythagorean triple
  Let x, y, and z be integers.
  We say that x, y, and z form a Pythagorean triple if x^2+y^2=z^2.
  
distill lemma Lemma 4
  Suppose that a, b, and c form a Pythagorean triple.
  Then it is not true that a and b are odd.
proof
  Suppose that a and b are odd.
  By the Corollary to Lemma 3, this implies that a^2 ≡ 1 (mod 4) and b^2 ≡ 1 (mod 4).
  Therefore by definition there exists integers j and k such that a^2=4j+1 and b^2=4k+1.
  By the definition of a Pythagorean triple, a^2 + b^2 = c^2.
  Hence c^2=a^2+b^2=4j+1+4k+1=4(j+k)+2 by arithmetic, so c^2 ≡ 2 (mod 4) by definition.
  By Lemma 3, c^2 ≡ 0 (mod 4) or c^2 ≡ 1 (mod 4). This is a contradiction.

distill def primitive Pythagorean triple
  Let x, y, and z be integers.
  We say that x, y, and z form a primitive Pythagorean triple if x, y, and z form a Pythagorean triple and there exists no integer w such that w>1 and w|x and w|y and w|z.
  
distill theorem Theorem of Primitive Pythagorean Triples
  Suppose that a, b, and c form a primitive Pythagorean triple.
  Then (a is odd and b is even) or (a is even and b is odd), and c is odd.
proof
  First we show that (a is odd and b is even) or (a is even and b is odd).
    It suffices to show that it is not true that a and b are odd or a and b are even.
    Case 1: a and b are odd.
      By Lemma 4, it is not true that a and b are odd, since a, b, and c form a Pythagorean triple. This is a contradiction.
    Case 2: a and b are even.
        By the Corollary to Lemma 2, a^2 and b^2 are both even.
        Hence there exist integers j and k such that a^2=2j and b^2=2k by the definition of even.
        By the definition of a primitive Pythagorean triple, a^2 + b^2 = c^2.
        Therefore c^2=a^2+b^2=2j+2k=2(j+k), so c^2 is even by definition.
        By the Corollary to Lemma 1, c is even.
        Since a, b, and c are even, we have that 2|a, 2|b, and 2|c.
        Therefore it is not true that a, b, and c form a primitive Pythagorean triple, since there exists an integer d>1 such that d|a, d|b, and d|c. 
        Since a, b, and c form a primitive Pythagorean triple and a, b, and c do not form a primitive Pythagorean triple, we have a contradiction.
      Hence it is not true that a and b are odd or a and b are even.
  We now show that c is odd.
    Remark: We use "without loss of generality" here, and explicitly show that it holds for both cases.
    We claim that for any integers x, y, and z, if x, y, and z form a primitive Pythagorean triple, x is even, and y is odd, z is odd.
      Let x, y, and z be integers and suppose that x, y, and z form a primitive Pythagorean triple, x is even, and y is odd.
      By the Corollary to Lemma 2, x^2 is even since x is even.
      By Lemma 1, y^2 is odd since y is odd.
      By definition, x^2=2j and y^2=2k+1 for some integers j and k.
      By the definition of a primitive Pythagorean triple, x^2 + y^2 = z^2.
      Hence z^2=x^2+y^2=2j+2k+1=2(j+k)+1, so z^2 is odd by definition.
      Therefore by Lemma 2, z is odd.
    We claim that if a is even and b is odd, then c is odd.
        Suppose that a is even and b is odd.
        We know that a, b, and c form a primitive Pythagorean triple.
        Hence c is odd because for any integers x, y, and z, if x, y, and z form a primitive Pythagorean triple, x is even, and y is odd, z is odd.
      We claim that if a is odd and b is even, then c is odd.
        Suppose that a is odd and b is even.
        Then b, a, and c form a primitive Pythagorean triple since a, b, and c form a primitive Pythagorean triple.
        Hence c is odd because for any integers x, y, and z, if x, y, and z form a primitive Pythagorean triple, x is even, and y is odd, z is odd.
