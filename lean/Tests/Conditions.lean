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
error: 'congruent' is only defined if 0 < b. Say so in a sentence before this one
---
error: 'congruent' is only defined if 0 < b. Say so in a sentence before this one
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

-- Of anything, and also if the condition is not said last
distill def primish
  Let p be an integer with p > 1.
  We say that p is primish if p ≠ 4.

distill theorem of a sum
  Let p be an integer. Suppose that p > 4. Then p + 1 is primish.
proof
  Then p + 1 is primish by definition.

distill def gap
  Let m and n be integers such that m < n. Let x be an integer.
  We say that x is inside m and n if m < x and x < n.
/-- info: fun x => gap 1 3 x : Int → Prop -/
#guard_msgs in #check fun x => gap 1 3 x

-- What Lean fills in is only left out if it is a proof.
@[distill_phrase "{n} is shifted by {k}"]
def shifted (n : Int) (k : Int := by exact 1) : Prop := n = k
/-- info: shifted 3 7 : Prop -/
#guard_msgs in #check shifted 3 7

/-! `Distill.Course` has "n and r are congruent modulo b" and `n ≡ r (mod b)`, and this document has a word of its own. It says which of the two is meant
in every way to say it, and a reader who sees both would not know. -/

/-- warning: this document defines 'congruent to … modulo …', and this is 'congruent -/
#guard_msgs (warning, substring := true, drop error) in
distill theorem two forms
  1 and 5 are congruent modulo 4.
proof
  By routine steps, 1 and 5 are congruent modulo 4.

/-- warning: this document defines 'congruent to … modulo …', and this is 'congruent -/
#guard_msgs (warning, substring := true, drop error) in
distill theorem a sign
  1 ≡ 5 (mod 4).
proof
  By routine steps, 1 ≡ 5 (mod 4).

-- The proof of the condition is nothing that a reader has to understand.
#guard_msgs in
distill theorem minus one
  Let p be an integer. Suppose that p > 4. Then p is congruent to 1 modulo p - 1.
proof
  We have p = (p - 1) * 1 + 1. So p is congruent to 1 modulo p - 1 by definition.

-- "Positive" is a word for `0 < n` in the library. Only the word has two meanings then, and not the sign.
distill def positive
  Let n be an integer. We say that n is positive if n > 0.
#guard_msgs in
distill theorem no word
  Let m and n be integers. Suppose that m < n. Then m + 1 ≤ n.
proof
  Then m + 1 ≤ n by arithmetic.

distill def alike
  Let m and n be integers. We say that m is equivalent to n if m - n is even.
#guard_msgs in
distill theorem a sign that everybody knows
  Let n be an integer. Then n = 1 if and only if n + 1 = 2.
proof
  By arithmetic, n = 1 if and only if n + 1 = 2.

distill def squares
  Let n be an integer. We define the square of n to be n * n.
distill def containing
  Let A be a set of integers and x be an integer. We say that A contains x if x ∈ A.
#guard_msgs in
distill theorem more signs
  Let A and B be sets of integers. Suppose that A ⊆ B. Suppose that 2 * 3 ∈ A. Then 2 * 3 ∈ B.
proof
  Since 2 * 3 ∈ A and A ⊆ B, 2 * 3 ∈ B.

distill def multiple
  Let m and n be integers. We say that n is divisible by m if there exists an integer k such that n = m * k.
#guard_msgs in
distill theorem of six
  6 is divisible by 3.
proof
  We have 6 = 3 * 2. So 6 is divisible by 3 by definition.

-- "Have the same parity" is about the library's "even".
distill def even
  Let n be an integer. We say that n is even if n = 4.
/-- warning: this document defines 'even', and this is 'even -/
#guard_msgs (warning, substring := true, drop error) in
distill theorem not by parity
  2 and 6 have the same parity.
proof
  By routine steps, 2 and 6 have the same parity.

-- One reason for all equations of a chain, and what is known is the whole chain
distill theorem a chain
  Let n and k be integers. Suppose that n = 2k + 1. Then n^2 = 2(2k^2 + 2k) + 1.
proof
  Hence n^2=(2k+1)^2=4k^2+4k+1=2(2k^2+2k)+1 by arithmetic.

end Distill.Tests.Conditions
