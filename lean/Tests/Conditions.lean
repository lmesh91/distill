import Distill.Course

/-!
# Definitions that hold only for some objects, and words about several objects

"Let b be a positive integer. We say that n is congruent to r modulo b if …": the words need no `b > 0` each time, but whoever uses them has to have
said it. The words can be about three objects, and a theorem can be cited by the title that its author gave it.
-/

namespace Distill.Tests.Conditions

open Distill Distill.English

distill def congruence
  Let n and r be integers, and b be a positive integer.
  We say that n is congruent to r modulo b if there exists an integer k such that n=bk+r.

/-- info: Distill.Tests.Conditions.congruence (n r b : Int) (h1 : 0 < b := by grind) : Prop -/
#guard_msgs in #check congruence

-- The proof that 4 is positive is left out where Lean finds it.
/-- info: fun n => congruence (n ^ 2) 1 4 : Int → Prop -/
#guard_msgs in #check fun n : Int => congruence (n ^ 2) 1 4

distill lemma Lemma 1
  Let n be an integer. Let b be a positive integer. Then n is congruent to n modulo b.
proof
  We have n = b * 0 + n. So n is congruent to n modulo b by definition.

/-! `Distill.Course` has congruences, too, for any modulus. They are not what the author of `congruence` means. -/

/--
error: 'congruent' is only defined if 0 < b, and nothing before this says so
---
error: 'congruent' is only defined if 0 < b, and nothing before this says so
-/
#guard_msgs in
distill lemma not said
  Let n and b be integers. Then n is congruent to n modulo b.
proof
  By Lemma 1, n is congruent to n modulo b.

-- By its title, and once for each part
distill lemma Lemma 2
  Let m and n be integers. Then m is congruent to m modulo 4 and n is congruent to n modulo 4.
proof
  By Lemma 1, m is congruent to m modulo 4 and n is congruent to n modulo 4.

distill def Pythagorean triple
  Let a, b, and c be positive integers.
  We say that a, b, and c form a Pythagorean triple if a^2+b^2=c^2.

distill theorem the smallest
  3, 4 and 5 form a Pythagorean triple.
proof
  We have 3^2 + 4^2 = 5^2 by computation. So 3, 4 and 5 form a Pythagorean triple by definition.

-- One reason for all equations of a chain, and what is known is the whole chain
distill theorem a chain
  Let n and k be integers. Suppose that n = 2k + 1. Then n^2 = 2(2k^2 + 2k) + 1.
proof
  Hence n^2=(2k+1)^2=4k^2+4k+1=2(2k^2+2k)+1 by arithmetic.

end Distill.Tests.Conditions
