import Distill.Course
import Tests.CodeViewLib

/-!
# The smallest solution

"Choose a solution with a + b + c minimal. Then (x, y, z) is a smaller one, which contradicts the minimality of a + b + c." What is accepted is what somebody
writes who does not know Distill. What is refused is what makes such an argument wrong: nothing is known to exist, what is to be as small as possible can be negative, what is
found is not smaller, or is no solution.
-/

namespace Distill.Tests.SmallestSolution

open Distill Distill.English

/-! ## Ways to say it -/

distill theorem descent for a cube
  There are no positive integers a and b with a^3 = 2b^3.
proof
  Suppose, for contradiction, that there are positive integers a and b with a^3 = 2b^3. Among all such pairs choose one with a + b minimal.
  Then a^3 is even, so a is even. Write a = 2x. Then 8x^3 = 2b^3, so b^3 = 4x^3 is even. Hence b is even. Write b = 2y. Then x^3 = 2y^3.
  So (x, y) is a solution with x + y < a + b, which contradicts the minimality of a + b.

example : ¬∃ a b : Int, 0 < a ∧ 0 < b ∧ a ^ 3 = 2 * b ^ 3 := by simpa using descent_for_a_cube

distill theorem as small as possible
  There are no positive integers a and b with a^3 = 2b^3.
proof
  Suppose, for contradiction, that there are positive integers a and b with a^3 = 2b^3. Choose such a solution with a + b as small as possible.
  Then a^3 is even, so a is even. Write a = 2x. Then 8x^3 = 2b^3, so b^3 = 4x^3 is even. Hence b is even. Write b = 2y. Then x^3 = 2y^3.
  But then (x, y) is a solution in positive integers with a smaller sum, contradicting minimality.

distill theorem let it be
  There are no positive integers a and b with a^3 = 2b^3.
proof
  Suppose, for contradiction, that there are positive integers a and b with a^3 = 2b^3. Let (a, b) be a solution with a + b minimal.
  Then a^3 is even, so a is even. Write a = 2x. Then 8x^3 = 2b^3, so b^3 = 4x^3 is even. Hence b is even. Write b = 2y. Then x^3 = 2y^3.
  Hence (x, y) is a smaller solution. This contradicts the choice of a and b.

-- Only `b` is measured, and `a` belongs to the solution all the same.
distill theorem only one of them
  There are no positive integers a and b with a^3 = 2b^3.
proof
  Suppose, for contradiction, that there are positive integers a and b with a^3 = 2b^3. Choose a solution (a, b) with b minimal.
  Then a^3 is even, so a is even. Write a = 2x. Then 8x^3 = 2b^3, so b^3 = 4x^3 is even. Hence b is even. Write b = 2y. Then x^3 = 2y^3.
  So (x, y) is a solution with y < b, contradicting the minimality of b.

distill theorem smallest counterexample
  Let n be an integer with n ≥ 0. Then n^2 + n is even.
proof
  Take a counterexample with n smallest.
  If n = 0, then n^2 + n = 0 is even, which is a contradiction. So n ≥ 1. Write n = m + 1. Then n^2 + n = m^2 + m + 2(m + 1).
  Hence m^2 + m is not even. So m is a counterexample with m < n, which contradicts the minimality of n.

distill theorem let it be the smallest counterexample
  Let n be an integer with n ≥ 0. Then n^2 + n is even.
proof
  Let n be the smallest counterexample.
  If n = 0, then n^2 + n = 0 is even, which is a contradiction. So n ≥ 1. Write n = m + 1. Then n^2 + n = m^2 + m + 2(m + 1).
  Hence m^2 + m is not even. So m is a counterexample with m < n, which contradicts the minimality of n.

distill theorem take the smallest counterexample
  Let n be an integer with n ≥ 0. Then n^2 + n is even.
proof
  Take the smallest counterexample n.
  If n = 0, then n^2 + n = 0 is even, which is a contradiction. So n ≥ 1. Write n = m + 1. Then n^2 + n = m^2 + m + 2(m + 1).
  Hence m^2 + m is not even. So m is a counterexample with m < n, which contradicts the minimality of n.

-- "We may assume" is the same reduction.
distill theorem assumed to be minimal
  There are no positive integers a and b with a^3 = 2b^3.
proof
  Suppose, for contradiction, that there are positive integers a and b with a^3 = 2b^3. We may assume that a + b is minimal.
  Then a^3 is even, so a is even. Write a = 2x. Then 8x^3 = 2b^3, so b^3 = 4x^3 is even. Hence b is even. Write b = 2y. Then x^3 = 2y^3.
  Hence (x, y) is a solution with x + y < a + b, which contradicts the minimality of a + b.

-- The author says what comes first in a solution.
distill theorem in the order of the author
  There are no positive integers a and b with a^3 = 2b^3.
proof
  Suppose, for contradiction, that there are positive integers a and b with a^3 = 2b^3. Let (b, a) be a solution with a + b minimal.
  Then a^3 is even, so a is even. Write a = 2x. Then 8x^3 = 2b^3, so b^3 = 4x^3 is even. Hence b is even. Write b = 2y. Then x^3 = 2y^3.
  Hence (y, x) is a solution with x + y < a + b, which contradicts the minimality of a + b.

distill theorem supposing a solution
  There are no positive integers a and b with a^3 = 2b^3.
proof
  Suppose, for contradiction, that there is a solution. Choose a solution with a + b minimal.
  Then a^3 is even, so a is even. Write a = 2x. Then 8x^3 = 2b^3, so b^3 = 4x^3 is even. Hence b is even. Write b = 2y. Then x^3 = 2y^3.
  Hence (x, y) is a solution with x + y < a + b, which contradicts the minimality of a + b.

/-! ## Refused -/

-- Among all integers, there may be none.
/-- warning: This step needs a proof that -/
#guard_msgs (substring := true) in
distill theorem no smallest counterexample
  Let n be an integer. Then n^2 + n is even.
proof
  Let n be the smallest counterexample.

/-- error: nothing above says what 'm' is -/
#guard_msgs (substring := true) in
distill theorem another letter
  Let n be an integer with n ≥ 0. Then n^2 + n is even.
proof
  Let m be the smallest counterexample.

/-- error: Distill cannot see that this follows -/
#guard_msgs (substring := true) in
distill theorem in the other order
  There are no positive integers a and b with a^3 = 2b^3.
proof
  Suppose, for contradiction, that there are positive integers a and b with a^3 = 2b^3. Let (b, a) be a solution with a + b minimal.
  Then a^3 is even, so a is even. Write a = 2x. Then 8x^3 = 2b^3, so b^3 = 4x^3 is even. Hence b is even. Write b = 2y. Then x^3 = 2y^3.
  Hence (x, y) is a solution with x + y < a + b.

-- The theorem is false, and so is the step that looks like all the others.
/-- error: Distill cannot see that this follows -/
#guard_msgs (substring := true) in
distill theorem a false theorem
  There are no positive integers a and b with a^2 = 4b^2.
proof
  Suppose, for contradiction, that there are positive integers a and b with a^2 = 4b^2. Among all such pairs choose one with a + b minimal.
  Then a^2 is even, so a is even. Write a = 2x. Then x^2 = b^2.
  So (x, b) is a solution with x + b < a + b, which contradicts the minimality of a + b.

/-- error: This sentence cannot be read -/
#guard_msgs (substring := true) in
distill theorem the largest one
  There are no positive integers a and b with a^2 = 4b^2.
proof
  Suppose, for contradiction, that there are positive integers a and b with a^2 = 4b^2. Among all such pairs choose one with a + b maximal.

/-- error: nothing before this says what a counterexample is -/
#guard_msgs (substring := true) in
distill theorem no counterexample
  Let n be a positive integer. Then n ≥ 1.
proof
  Then 5 is a counterexample.

/-- error: nothing before this says what a solution is -/
#guard_msgs (substring := true) in
distill theorem nothing is known
  Let a and b be integers. Then a + b = b + a.
proof
  Choose a solution with a + b minimal.

/-- error: what is to be shown is about these numbers -/
#guard_msgs (substring := true) in
distill theorem about the numbers themselves
  Let a and b be positive integers with a + b = 7. Then a ≤ 6.
proof
  Choose a solution (a, b) with a + b minimal.

-- a - b has no smallest value.
/-- warning: This step needs a proof that -/
#guard_msgs (substring := true) in
distill theorem can be negative
  There are no positive integers a and b with a^3 = 2b^3.
proof
  Suppose, for contradiction, that there are positive integers a and b with a^3 = 2b^3. Among all such pairs choose one with a - b minimal.

-- The same numbers are no smaller solution.
/-- warning: This step needs two facts that contradict each other -/
#guard_msgs (substring := true) in
distill theorem not smaller
  There are no positive integers a and b with a^3 = 2b^3.
proof
  Suppose, for contradiction, that there are positive integers a and b with a^3 = 2b^3. Among all such pairs choose one with a + b minimal.
  Then (a, b) is a solution, which contradicts the minimality of a + b.

/-- error: Distill cannot see that 'a + b < a + b' follows -/
#guard_msgs (substring := true) in
distill theorem no smaller sum
  There are no positive integers a and b with a^3 = 2b^3.
proof
  Suppose, for contradiction, that there are positive integers a and b with a^3 = 2b^3. Among all such pairs choose one with a + b minimal.
  Then (a, b) is a solution in positive integers with a smaller sum.

-- Nothing says that 2 divides `b`, so `b / 2` may not be an integer.
/-- error: Distill cannot see that this follows -/
#guard_msgs (substring := true) in
distill theorem not known to be whole
  There are no positive integers a and b with a^2 = 3b^2.
proof
  Suppose, for contradiction, that there are positive integers a and b with a^2 = 3b^2. Among all such pairs choose one with a + b minimal.
  Then (a/2, b/2) is a solution in positive integers with a smaller sum.

-- Zero is not positive: without that, 0 = 2 · 0 would be a solution.
/-- error: Distill cannot see that this follows -/
#guard_msgs (substring := true) in
distill theorem not positive
  There are no positive integers a and b with a^3 = 2b^3.
proof
  Suppose, for contradiction, that there are positive integers a and b with a^3 = 2b^3. Among all such pairs choose one with a + b minimal.
  Then (0, 0) is a solution with 0 + 0 < a + b.

/-- error: a solution consists of 2 numbers here, and this is 3 -/
#guard_msgs (substring := true) in
distill theorem too many numbers
  There are no positive integers a and b with a^3 = 2b^3.
proof
  Suppose, for contradiction, that there are positive integers a and b with a^3 = 2b^3. Among all such pairs choose one with a + b minimal.
  Then (a, b, 1) is a solution.

/-- error: it is not clear which 3 numbers these are -/
#guard_msgs (substring := true) in
distill theorem no triple
  There are no positive integers a and b with a^3 = 2b^3.
proof
  Suppose, for contradiction, that there are positive integers a and b with a^3 = 2b^3. Among all such triples choose one with a + b minimal.

/-- error: what is as small as possible here is a + b -/
#guard_msgs (substring := true) in
distill theorem another minimality
  There are no positive integers a and b with a^3 = 2b^3.
proof
  Suppose, for contradiction, that there are positive integers a and b with a^3 = 2b^3. Among all such pairs choose one with a + b minimal.
  This contradicts the minimality of a.

/-- error: nothing before this was chosen to be as small as possible -/
#guard_msgs (substring := true) in
distill theorem no choice
  There are no positive integers a and b with a^3 = 2b^3.
proof
  Suppose, for contradiction, that there are positive integers a and b with a^3 = 2b^3. This contradicts minimality.

-- x^2 + y^2 = 2z^2 has solutions, and the argument has to fail for it.
distill theorem has solutions
  There exist positive integers a, b, and c with a^2 + b^2 = 2c^2.
proof
  Take a = 1, b = 1, and c = 1. Then a^2 + b^2 = 2c^2.

/-! ## What is said of solutions at the end -/

distill theorem sums
  Let n be an integer. Then there exist positive integers a and b with a + b = n if and only if n ≥ 2.
proof
  If n ≥ 2, then a = 1, b = n - 1 works.
  Conversely, suppose that there are positive integers a and b with a + b = n. Then n ≥ 2.
  Hence there is no solution when n = 1, and the theorem is proved.

/-- error: the proof is complete before this -/
#guard_msgs (substring := true) in
distill theorem sums with a wrong end
  Let n be an integer. Then there exist positive integers a and b with a + b = n if and only if n ≥ 2.
proof
  If n ≥ 2, then a = 1, b = n - 1 works.
  Conversely, suppose that there are positive integers a and b with a + b = n. Then n ≥ 2.
  Hence there is no solution in positive integers for n ≤ 2.

/-! ## What a reader would be told that is not true -/

-- The statement is about positive integers, and (1, 0) is a solution in integers.
/-- error: -/
#guard_msgs (substring := true) in
distill theorem no solution in other numbers
  There are no positive integers a and b with a + b = 1.
proof
  Suppose there are positive integers a and b with a + b = 1. Then a + b ≥ 2. This is a contradiction.
  Hence there is no solution in integers.

/-- error: a solution here consists of positive integers, and nothing is known of other numbers -/
#guard_msgs (substring := true) in
distill theorem no solution in nonnegative integers
  There are no positive integers a and b with a + b = 1.
proof
  We show that there is no solution in nonnegative integers.

distill theorem no solution in these numbers
  There are no positive integers a and b with a + b = 1.
proof
  Suppose there are positive integers a and b with a + b = 1. Then a + b ≥ 2. This is a contradiction.
  Hence there is no solution in positive integers.

-- No square is 2 modulo 3.
/-- error: this says that each of the values occurs, and Distill finds none for which 'x ≡ 2 (mod 3)' -/
#guard_msgs (substring := true, whitespace := lax) in
distill theorem a value that does not occur
  Let a be an integer. Then a + 0 = a.
proof
  The squares modulo 3 are 0, 1, and 2. Then a + 0 = a.

distill theorem values that occur
  Let a be an integer. Then a + 0 = a.
proof
  The squares modulo 8 are 0, 1, and 4. The squares modulo 3 can only be 0, 1, or 2. Then a + 0 = a.

-- `b - a` is 0 for every `b ≤ a`, so nearly everything would be a smallest solution.
/-- error: 'b - a' is 0 here if 'a' is greater than 'b', since no natural number is negative -/
#guard_msgs (substring := true) in
distill theorem a difference of natural numbers
  There are no natural numbers a and b with a^2 = 2b^2 + 3.
proof
  Suppose, for contradiction, that there are natural numbers a and b with a^2 = 2b^2 + 3. Choose a solution (a, b) with b - a minimal.

/-! ## A smaller solution is a contradiction, whether or not somebody says with what -/

distill theorem a plain contradiction
  There are no positive integers a and b with a^3 = 2b^3.
proof
  Suppose, for contradiction, that there are positive integers a and b with a^3 = 2b^3. Choose a solution (a, b) with a + b minimal.
  Then a^3 is even, so a is even. Write a = 2x. Then 8x^3 = 2b^3, so b^3 = 4x^3 is even. Hence b is even. Write b = 2y. Then x^3 = 2y^3.
  Then (x, y) is a smaller solution. This is a contradiction.

distill theorem a third of each
  There are no positive integers a, b, and c with 2a^2 + 3b^2 = 4c^2.
proof
  Suppose, for contradiction, that there are positive integers a, b, c with 2a^2 + 3b^2 = 4c^2. Among all such triples choose one with a + b + c minimal.
  Reducing modulo 3 gives 2a^2 ≡ c^2 (mod 3). The squares modulo 3 are 0 and 1, so if a were not divisible by 3 we would have c^2 ≡ 2 (mod 3), which is impossible.
  Hence 3 divides a, and therefore 3 divides c^2, so 3 divides c. Now 3b^2 = 4c^2 - 2a^2 is divisible by 9, so 3 divides b^2 and hence 3 divides b.
  Then (a/3, b/3, c/3) is a smaller solution, a contradiction.

-- (a, b) is a solution, and not a smaller one.
/-- warning: This step needs two facts that contradict each other -/
#guard_msgs (substring := true) in
distill theorem no contradiction
  There are no positive integers a and b with a^3 = 2b^3.
proof
  Suppose, for contradiction, that there are positive integers a and b with a^3 = 2b^3. Choose a solution (a, b) with a + b minimal.
  Then (a, b) is a solution. This is a contradiction.

-- After a choice inside of a step, the first one is still there.
distill theorem one choice inside of another
  There are no positive integers a and b with a^3 = 2b^3.
proof
  Suppose, for contradiction, that there are positive integers a and b with a^3 = 2b^3. Choose a solution (a, b) with a + b minimal.
  We first show that there are no positive integers u and v with u + v = 1.
    Suppose, for contradiction, that there are positive integers u and v with u + v = 1. Among all such pairs choose one with u + v minimal. Then u + v ≥ 2. This is a contradiction.
  Then a^3 is even, so a is even. Write a = 2x. Then 8x^3 = 2b^3, so b^3 = 4x^3 is even. Hence b is even. Write b = 2y. Then x^3 = 2y^3.
  So (x, y) is a solution with x + y < a + b, which contradicts the minimality of a + b.

/-! ## Which numbers, and which solutions -/

/-- error: it is not clear whether -/
#guard_msgs (substring := true) in
distill theorem other numbers nonzero
  There are no nonzero integers a and b with a + b = 0 and a = b.
proof
  Suppose there are nonzero integers a and b with a + b = 0 and a = b. Then a = 0. This is a contradiction.
  Hence there is no solution in integers.

/-- error: it is not clear whether -/
#guard_msgs (substring := true) in
distill theorem other numbers odd
  There are no odd integers a and b with a + b = 1.
proof
  Suppose there are odd integers a and b with a + b = 1. Then a + b is even. This is a contradiction.
  Hence there is no solution in integers.

/-- error: it is not clear whether -/
#guard_msgs (substring := true) in
distill theorem other numbers nonzero natural numbers
  There are no nonzero natural numbers a and b with a = 2b and b = 2a.
proof
  Suppose there are nonzero natural numbers a and b with a = 2b and b = 2a. Then a = 0. This is a contradiction.
  Hence there is no solution in natural numbers.

/-- error: it is not clear whether -/
#guard_msgs (substring := true) in
distill theorem other numbers at least one
  There are no integers a and b with a ≥ 1 and b ≥ 1 and a + b = 1.
proof
  Suppose there are integers a and b with a ≥ 1 and b ≥ 1 and a + b = 1. This is a contradiction.
  Hence there is no solution in integers.

/-- error: a solution here consists of positive integers, and nothing is known of other numbers -/
#guard_msgs (substring := true) in
distill theorem positive integers only
  There are no positive integers a and b with a^3 = 2b^3 and a = b.
proof
  Suppose there are positive integers a and b with a^3 = 2b^3 and a = b. Then a^3 = b^3. This is a contradiction.
  Hence there is no solution in integers.

distill theorem in the numbers that it says
  There are no positive integers a and b with a + b = 1.
proof
  Suppose there are positive integers a and b with a + b = 1. This is a contradiction.
  Hence there is no solution in positive integers.

/-- error: it is not clear which solutions these are -/
#guard_msgs (substring := true) in
distill theorem another existence statement
  Let a and b be positive integers with a + b = 7. Then there are no positive integers u and v with u + v = 1.
proof
  Choose a solution (a, b) with a minimal. Suppose, for contradiction, that there are positive integers u and v with u + v = 1.
  Then (3, 4) is a solution.

/-- error: -/
#guard_msgs (substring := true) in
distill theorem only is not can only
  Let a be an integer. Then a = a.
proof
  The squares modulo 3 are only 0, 1, and 2. Then a = a.

distill theorem one of these
  Let a be an integer. Then a = a.
proof
  The squares modulo 3 are 0, 1, or 2. The squares modulo 3 can only be 0, 1, and 2. The squares modulo 3 are only 0 and 1. Then a = a.

/-- error: a solution here consists of integers that are not negative, and nothing is known of other numbers -/
#guard_msgs (substring := true) in
distill theorem not only those that are not negative
  There are no integers a and b with a ≥ 0 and b ≥ 0 and a + b = -1.
proof
  Suppose there are integers a and b with a ≥ 0 and b ≥ 0 and a + b = -1. This is a contradiction.
  Hence there is no solution in integers.

/-- error: Distill cannot see that -/
#guard_msgs (substring := true) in
distill theorem zero is not positive
  There are integers a and b with a + b = 0 and a = b.
proof
  Then (0, 0) is a solution in positive integers.

/-- error: it is not clear which solutions these are -/
#guard_msgs (substring := true) in
distill theorem two kinds of solutions
  Let a and b be positive integers with a + b = 2. There are positive integers c and d with c + d = 2 if and only if there are positive integers c and d with c + d = 2 and c = d.
proof
  Suppose there are positive integers c and d with c + d = 2. Then there is a solution.

/-- error: it is not clear whether 'n' is a part of the solution -/
#guard_msgs (substring := true) in
distill theorem a number beside the solution
  Let n, a, and b be positive integers with n * a = b. Then n * a = b + 1.
proof
  Choose a solution with a + b minimal.

/-- error: it is not clear which 3 numbers these are -/
#guard_msgs (substring := true) in
distill theorem a triple of two numbers
  There are no positive integers a and b with a^3 = 2b^3.
proof
  Suppose, for contradiction, that there are positive integers a and b with a^3 = 2b^3. Among all such triples choose one with a + b minimal.

/-- error: it is not clear whether this is about the equation that is to be shown or about the last one -/
#guard_msgs (substring := true) in
distill theorem which right-hand side
  Let a, b, c, and d be integers with a = 2b. Then c = 2d.
proof
  Then a + 2 = 2b + 2. The right-hand side is even.

/-- error: 'd' stands for 'b - a' of the numbers before this choice -/
#guard_msgs (substring := true) in
distill theorem a difference with a name
  There are no positive integers a and b with a^2 = 2b^2 and b > a.
proof
  Suppose, for contradiction, that there are positive integers a and b with a^2 = 2b^2 and b > a. Let d = b - a. Choose a solution (a, b) with d minimal.

-- The sentence is about a and b, and where it cannot be shown, that is what is said of it.
/-- error: Distill cannot see that this follows -/
#guard_msgs (substring := true) in
distill theorem not shown of these
  There are no positive integers a and b with a^3 = 2b^3.
proof
  Suppose, for contradiction, that there are positive integers a and b with a^3 = 2b^3. Then a > b.

-- What has been found out before the choice belongs to the smallest solution, and it is still a solution of the statement.
distill theorem more is known before
  There are no positive integers a and b with a^3 = 2b^3.
proof
  Suppose, for contradiction, that there are positive integers a and b with a^3 = 2b^3. Then 2b^3 = a^3. Choose a solution (b, a) with a + b minimal.
  Then a^3 is even, so a is even. Write a = 2x. Then 8x^3 = 2b^3, so b^3 = 4x^3 is even. Hence b is even. Write b = 2y. Then x^3 = 2y^3.
  So (y, x) is a smaller solution. This contradicts the minimality of a + b.

-- What has been shown of one number in between is no other kind of pair.
distill theorem another existence in between
  There are no positive integers a and b with a^3 = 2b^3.
proof
  Suppose, for contradiction, that there are positive integers a and b with a^3 = 2b^3. Choose a solution (a, b) with a + b minimal.
  Then a^3 is even, so a is even. We claim that there is a positive integer x with a = 2x.
    Write a = 2k. Then x = k works.
  Write a = 2x. Then 8x^3 = 2b^3, so b^3 = 4x^3 is even. Hence b is even. Write b = 2y. Then x^3 = 2y^3.
  So (x, y) is a smaller solution. This contradicts the minimality of a + b.

/-- error: it is not clear whether -/
#guard_msgs (substring := true) in
distill theorem a condition on both numbers coprime
  There are no coprime integers a and b with a = 2b and b = 2a.
proof
  Suppose there are coprime integers a and b with a = 2b and b = 2a. Then a = 0 and b = 0. This is a contradiction.
  Hence there is no solution in integers.

/-- error: it is not clear whether -/
#guard_msgs (substring := true) in
distill theorem a condition on both numbers gcd
  There are no integers a and b with a = 2b, b = 2a, and gcd(a, b) = 1.
proof
  Suppose there are integers a and b with a = 2b, b = 2a, and gcd(a, b) = 1. Then a = 0 and b = 0. This is a contradiction.
  Hence there is no solution in integers.

/-- error: it is not clear whether -/
#guard_msgs (substring := true) in
distill theorem a condition on both numbers product
  There are no integers a and b with a = 2b, b = 2a, and a * b ≠ 0.
proof
  Suppose there are integers a and b with a = 2b, b = 2a, and a * b ≠ 0. Then a = 0 and b = 0. This is a contradiction.
  Hence there is no solution in integers.

/-- error: it is not clear whether -/
#guard_msgs (substring := true) in
distill theorem a condition on both numbers different
  There are no integers a and b with a = 2b, b = 2a, and a ≠ b.
proof
  Suppose there are integers a and b with a = 2b, b = 2a, and a ≠ b. Then a = 0 and b = 0. This is a contradiction.
  Hence there is no solution in integers.

/-- error: it is not clear whether -/
#guard_msgs (substring := true) in
distill theorem a condition on both numbers squares
  There are no integers a and b with a = 2b, b = 2a, and a^2 + b^2 > 0.
proof
  Suppose there are integers a and b with a = 2b, b = 2a, and a^2 + b^2 > 0. Then a = 0 and b = 0. This is a contradiction.
  Hence there is no solution in integers.

distill theorem what every such number satisfies
  There are no integers a and b with a ≥ 1 and b ≥ 1 and a + b = 1.
proof
  Suppose there are integers a and b with a ≥ 1 and b ≥ 1 and a + b = 1. This is a contradiction.
  Hence there is no solution in positive integers.

distill theorem numbers that are a solution
  Let n be an integer. Then there are odd integers a and b with a + b = 0.
proof
  Then (1, -1) is a solution in integers.

/-- error: it is not clear which solutions these are -/
#guard_msgs (substring := true) in
distill theorem inside of a claim
  Let a and b be positive integers with a + b = 7. Then 0 < 1.
proof
  Choose a solution (a, b) with a minimal.
  We claim that there are no positive integers u and v with u + v = 1.
    Suppose there are positive integers u and v with u + v = 1. Then (3, 4) is a solution. But u + v ≥ 2. This is a contradiction.
  Then 0 < 1.

/-- error: it is not clear which solutions these are -/
#guard_msgs (substring := true) in
distill theorem after a fact about others
  There are no positive integers a and b with a^3 = 2b^3.
proof
  Suppose, for contradiction, that there are positive integers a and b with a^3 = 2b^3. Choose a solution (a, b) with a + b minimal.
  We know that there are positive integers u and v with u + v = 3. Then (1, 2) is a solution.

distill theorem the equation turned around
  There are no positive integers a and b with a^3 = 2b^3.
proof
  Suppose, for contradiction, that there are positive integers a and b with 2b^3 = a^3. Choose a solution (a, b) with a + b minimal.
  Then a^3 is even, so a is even. Write a = 2x. Then 8x^3 = 2b^3, so b^3 = 4x^3 is even. Hence b is even. Write b = 2y. Then 2y^3 = x^3.
  So (x, y) is a smaller solution. This contradicts the minimality of a + b.

/-- then '0 ≤ a' * b' ^ 2 + a''. -/
#guard_msgs (substring := true) in
distill theorem a product as small as possible
  There are no positive integers a and b with a^3 = 2b^3.
proof
  Suppose, for contradiction, that there are positive integers a and b with a^3 = 2b^3. Choose a solution (a, b) with a b^2 + a minimal.

/-- error: it is not clear whether 'a ≥ 1' has to hold for a solution in integers -/
#guard_msgs (substring := true) in
distill theorem after a contradiction
  There are no integers a and b with a ≥ 1 and b ≥ 1 and a + b = 1.
proof
  Suppose there are integers a and b with a ≥ 1 and b ≥ 1 and a + b = 1. Then a + b ≥ 2. Hence there is no solution in integers. This is a contradiction.

/-- error: the smallest solution was not chosen on the way to a contradiction -/
#guard_msgs (substring := true) in
distill theorem a solution and no counterexample
  Let a and b be positive integers with a + b = 7. Then 0 < 1.
proof
  Choose a solution (a, b) with a minimal. Then (1, 6) is a counterexample. Then 0 < 1.

/-- error: it is not clear to what this is a counterexample -/
#guard_msgs (substring := true) in
distill theorem a counterexample to a claim
  There are no positive integers a and b with a^3 = 2b^3.
proof
  Suppose, for contradiction, that there are positive integers a and b with a^3 = 2b^3. Choose a solution (a, b) with a + b minimal.
  We claim that for all positive integers u and v, u + v ≥ 2.
    Let u and v be positive integers. Suppose, for contradiction, that u + v < 2. Then (a, b) is a counterexample. This is a contradiction.
  Then a^3 is even, so a is even. Write a = 2x. Then 8x^3 = 2b^3, so b^3 = 4x^3 is even. Hence b is even. Write b = 2y. Then x^3 = 2y^3. So (x, y) is a smaller solution. This is a contradiction.

/-! ## Numbers side by side -/

-- As on paper, 2 x^2 is two times a square, and not the square of 2x.
/-- error: Distill cannot see that this follows -/
#guard_msgs (substring := true) in
distill theorem twice a square
  Let x be an integer. Then 2 x^2 is divisible by 4.
proof
  Then 2 x^2 is divisible by 4.

open Lean Elab Command Meta Distill.Core in
/-- What a formula means is the same as what the other one means, where every sign is written. -/
private def sameMeaning? (kinds written meant : String) : CommandElabM (Option String) := do
  let text := s!"open Distill Distill.English\ndistill theorem t\n  {kinds} Then {written} = {meant}.\n"
  let s ← liftIO <| IO.processCommands (Parser.mkInputContext text "products") {} (Command.mkState (← getEnv) {} (Elab.async.set {} false))
  let errors ← (s.commandState.messages.toList.filter (·.severity matches .error)).mapM (·.data.toString)
  let some info := s.commandState.env.find? `t | return some s!"'{written}' cannot be read: {errors}"
  liftTermElabM <| withEnv s.commandState.env <| forallTelescope info.type fun _ claim => do
    let some (_, a, b) := claim.eq? | return some s!"'{written}' is read as {← ppExpr claim}"
    if ← withReducibleAndInstances (isDefEq a b) then return none
    return some s!"'{written}' is read as {← ppExpr a}, and not as {← ppExpr b}"

open Lean Elab Command in
run_cmd do
  let integers := "Let a, b, c, k, n, and x be integers."
  let fractions := "Let a, b, c, k, n, and x be rational numbers."
  let sequence := "Let s : ℕ → ℕ. Let k, m, and n be natural numbers."
  let indexed := "Let a_1, a_2, k, and x be natural numbers."
  let naturals := "Let a, b, c, k, n, and x be natural numbers."
  for (kinds, written, meant) in [
      -- An exponent belongs to what is right before it, whatever stands before that.
      (integers, "(a+b)(a+b)^2", "(a+b) * (a+b)^2"), (integers, "(n+1)(k+2)^2", "(n+1) * (k+2)^2"), (integers, "(n+1) (k+2)^2", "(n+1) * (k+2)^2"),
      (integers, "(2n+1)(k+2)^3", "(2*n+1) * (k+2)^3"), (integers, "3(n+1)(k+2)^2", "3 * ((n+1) * (k+2)^2)"),
      (integers, "n(k+2)^2", "n * (k+2)^2"), (integers, "2(k+2)^2", "2 * (k+2)^2"), (integers, "2n(k+2)^2", "2 * (n * (k+2)^2)"),
      (integers, "k n(k+2)^2", "k * n * (k+2)^2"), (integers, "3 n(k)^2", "3 * n * k^2"), (integers, "(n^2+1)(k+2)^2", "(n^2+1) * (k+2)^2"),
      (integers, "(-n)(k+1)^2", "(-n) * (k+1)^2"), (integers, "(2n)(k)^2", "(2*n) * k^2"), (integers, "(n+1)k^2", "(n+1) * k^2"),
      (fractions, "(1/2)(k+1)^2", "(1/2) * (k+1)^2"), (fractions, "(n/2)(k+1)^2", "(n/2) * (k+1)^2"),
      ("Let f : ℤ → ℤ. Let k be an integer.", "(f(k))(k+1)^2", "f(k) * (k+1)^2"), ("Let f : ℤ → ℤ. Let k be an integer.", "f(k+1)^2", "(f (k+1))^2"),
      ("Let f, g : ℤ → ℤ. Let k be an integer.", "(g ∘ f)(k)^2", "((g ∘ f) k)^2"), ("Let f : ℤ → ℤ. Let k be an integer.", "2f(k)^2", "2 * (f k)^2"),
      -- What is beside a power is no part of its exponent.
      (naturals, "2^k(n+1)", "2^k * (n+1)"), (naturals, "2^k(n+1)^2", "2^k * (n+1)^2"), (naturals, "x^(k+1)(n+1)", "x^(k+1) * (n+1)"),
      ("Let f : ℕ → ℕ. Let k be a natural number.", "2^f(k)", "2^(f k)"),
      ("Let f : ℕ → ℕ. Let k and n be natural numbers.", "2^kf(n)", "2^(k * f n)"), ("Let f : ℕ → ℕ. Let k and n be natural numbers.", "2^kf(n)^2", "2^(k * f n ^ 2)"),
      (sequence, "2^s_n(m+1)", "2^(s n) * (m+1)"), (sequence, "2^s_n(m+1)^2", "2^(s n) * (m+1)^2"), (sequence, "2^ks_n(m+1)", "2^(k * s n) * (m+1)"),
      (sequence, "s_n(m+1)^2", "s n * (m+1)^2"), (sequence, "2^s_n m", "2^(s n) * m"), (sequence, "s(n)^2", "(s n)^2"), (sequence, "2^s(n)", "2^(s n)"),
      (indexed, "2^a_1a_2(x+1)", "2^(a_1 * a_2) * (x+1)"), (indexed, "2^ka_1(x+1)^2", "2^(k * a_1) * (x+1)^2"), (indexed, "2^a_1(x+1)", "2^a_1 * (x+1)"),
      (naturals, "2^nk(x+1)", "2^(n * k) * (x+1)"), (naturals, "2^nk(x+1)^2", "2^(n * k) * (x+1)^2"), (naturals, "ak(x+1)^2", "a * k * (x+1)^2"),
      -- With a space
      (integers, "2 x^2", "2 * x^2"), (integers, "(2 n) k^2", "(2 * n) * k^2"), (integers, "(n^2+1) k^2", "(n^2+1) * k^2"), (integers, "(-n) k^2", "(-n) * k^2"),
      (fractions, "(1/2) k^2", "(1/2) * k^2"), (integers, "a^2 b^2 c", "a^2 * b^2 * c")] do
    if let some problem ← sameMeaning? kinds written meant then throwError problem

/-- error: -/
#guard_msgs (substring := true) in
distill theorem no fourth power
  Let a and b be integers. Then (a+b)(a+b)^2 = (a+b)^4.
proof
  Then (a+b)(a+b)^2 = (a+b)^4 by arithmetic.

-- A value is a formula, too.
distill theorem a value with a space
  Let x be an integer. Then there is an integer m with m = 2 * x^2.
proof
  Let m = 2 x^2. Then m = 2 * x^2.

distill theorem a value that works
  Let x be an integer. Then there is an integer m with m = 2 * x^2.
proof
  Then m = 2 x^2 works.

distill theorem an operand with a space
  Let a, b, and x be integers with a = b. Then 2 * x^2 * a = 2 * x^2 * b.
proof
  Multiplying both sides by 2 x^2 gives 2 * x^2 * a = 2 * x^2 * b.

distill theorem an operand of two factors
  Let a, b, and x be integers with a = b. Then (x + 1)^3 * a = (x + 1)^3 * b.
proof
  Multiplying both sides by (x + 1)(x + 1)^2 gives (x + 1)^3 * a = (x + 1)^3 * b.

distill theorem operands with two exponents
  Let a, b, x, and y be integers with a = b. Then x^2 * y^2 * a = x^2 * y^2 * b.
proof
  Multiplying both sides by x^2 y^2 gives x^2 * y^2 * a = x^2 * y^2 * b.

distill theorem an operand of letters
  Let a, b, x, and y be integers with a = b. Then x * y^2 * a = x * y^2 * b.
proof
  Multiplying both sides by x y^2 gives x * y^2 * a = x * y^2 * b.

distill theorem an operand for fractions
  Let a, b, and x be rational numbers with a = b. Then a + 2 * x^2 = b + 2 * x^2.
proof
  Adding 2 * x^2 to both sides gives a + 2 * x^2 = b + 2 * x^2.

distill theorem a fact beside another one
  Let a, b, and x be rational numbers with a = b and x ≠ 0. Then a / (2 * x^2) = b / (2 * x^2).
proof
  Dividing both sides by 2 x^2 gives a / (2 * x^2) = b / (2 * x^2).

-- Letters that the formula itself introduces
distill theorem letters that are bound
  For all integers u and v, if u = 0 then u v^2 = 0.
proof
  Let u and v be integers. Suppose u = 0. Then u v^2 = 0.

/-- error: it is not clear how far this goes after '/' -/
#guard_msgs (substring := true) in
distill theorem after a fraction without a space
  Let m, n, and k be rational numbers. Then m / n(k + 1) = 0.
proof
  This is clear.

-- Lean itself reads as always, also where the words of Distill are known.
example (q : Rat) (h : q = (fun x => x) 1 ^ 2 / 2) : q * 2 = 1 := by rw [h]; grind
notation "⟦" x "⟧sq" => (id) x ^ 2
example (f g : Nat → Nat) (n : Nat) (z : Int) (h : ((f ∘ g) n : Int) = z) : ((f ∘ g) n ^ 2 : Int) = z ^ 2 := by rw [h]

-- In "x y", a function is not a factor, and "/" does not say how far it goes.
/-- error: -/
#guard_msgs (substring := true) in
distill theorem no product with a function
  Let f : ℤ → ℤ. Let k be an integer. Then k f = 0.
proof
  This is clear.

/-- error: -/
#guard_msgs (substring := true) in
distill theorem a number as index after a letter
  Let s : ℕ → ℕ. Let k and m be natural numbers. Then 2^ks_1(m+1) = 2^(k * s(1) * (m+1)).
proof
  This is clear.

/-- error: -/
#guard_msgs (substring := true) in
distill theorem a number as index
  Let s : ℕ → ℕ. Let m be a natural number. Then 2^s_1(m+1) = 0.
proof
  This is clear.

/-- error: it is not clear how far this goes after '/' -/
#guard_msgs (substring := true) in
distill theorem after a fraction
  Let a, b, and x be rational numbers. Then a / b x^2 = 0.
proof
  This is clear.

/-! ## Powers of multiples -/

distill theorem divided by a power
  Let n, x, y, and z be positive integers with (2x)^n + (2y)^n = (2z)^n. Then x^n + y^n = z^n.
proof
  Dividing the equation by 2^n gives x^n + y^n = z^n.

/-- error: this is not what that gives -/
#guard_msgs (substring := true) in
distill theorem divided by something else
  Let n, x, y, and z be positive integers with (2x)^n + (2y)^n = (2z)^n. Then x^n + y^n = 2z^n.
proof
  Dividing the equation by 2^n gives x^n + y^n = 2z^n.

distill theorem a side of the equation
  Let n, c, x, and y be positive integers. Suppose that n ≥ 3 and 4c^n = 2^(n+1) x^n + 3·2^n y^n. Then c is even.
proof
  Since n ≥ 3, the right-hand side is divisible by 8. So c^n is even. Hence c is even by divisibility of powers.

/-- error: Distill cannot see that this follows -/
#guard_msgs (substring := true) in
distill theorem not divisible
  Let n, c, x, and y be positive integers. Suppose that n ≥ 2 and 4c^n = 2^(n+1) x^n + 3·2^n y^n. Then c > 0.
proof
  Since n ≥ 2, the right-hand side is divisible by 8.

/-! ## What a reader is told of a choice -/

open Lean Elab Command Distill.Core in
private def explained (text : String) : CommandElabM (List String) := do
  let state := { Command.mkState (← getEnv) {} (Elab.async.set {} false) with infoState := { enabled := true } }
  let s ← liftIO <| IO.processCommands (Parser.mkInputContext ("open Distill Distill.English\n" ++ text) "choice") {} state
  let doc ← liftTermElabM <| inspectTreesWithMessages s.commandState.infoState.trees.toArray s.commandState.messages
  return doc.declarations.toList.flatMap fun d => (d.steps.flatMap (·.children)).toList.filterMap (·.englishSource?)

open Lean Elab Command in
run_cmd do
  for (text, told) in [("distill theorem t
  Let n be an integer with n ≥ 0. Then n^2 + n is even.
proof
  Take a counterexample with n smallest.", ["Here we suppose, for contradiction, that there is a counterexample.",
      "Among numbers that are not negative, there is a smallest one, so there is a solution where n is as small as possible."]),
      ("distill theorem t
  There are no positive integers a and b with a^3 = 2b^3.
proof
  Suppose, for contradiction, that there are positive integers a and b with a^3 = 2b^3. Choose a solution with b minimal.", ["A solution consists of a, b here.",
      "Among numbers that are not negative, there is a smallest one, so there is a solution where b is as small as possible."])] do
    let found ← explained text
    for sentence in told do unless found.contains sentence do throwError "'{sentence}' is not in {found}"

/-! ## The Lean for it checks, too, and is about the same theorem -/

open Lean Elab Command in
run_cmd below "open Distill Distill.English\nset_option linter.unusedVariables false\nset_option linter.unusedSimpArgs false\n" do
  for (name, text) in [("a sentence without a first word", "distill theorem t
  Let a and b be integers. Suppose a^2 = 3b. Then 3 divides a.
proof
  Squares are 0 or 1 modulo 3.
  If a were not divisible by 3, then a^2 would be congruent to 1 modulo 3, which is impossible. Hence 3 divides a."),
      ("the squares", "distill theorem t
  Let a and c be integers. Suppose 2a^2 ≡ c^2 (mod 3). Then 3 divides a.
proof
  The squares modulo 3 are 0 and 1, so if a were not divisible by 3 we would have c^2 ≡ 2 (mod 3), which is impossible. Hence 3 divides a."),
      ("a cube", "distill theorem t
  There are no positive integers a and b with a^3 = 2b^3.
proof
  Suppose, for contradiction, that there are positive integers a and b with a^3 = 2b^3. Among all such pairs choose one with a + b minimal.
  Then a^3 is even, so a is even. Write a = 2x. Then 8x^3 = 2b^3, so b^3 = 4x^3 is even. Hence b is even. Write b = 2y. Then x^3 = 2y^3.
  So (x, y) is a solution with x + y < a + b, which contradicts the minimality of a + b."), ("a pair", "distill theorem t
  There are no positive integers a and b with a^3 = 2b^3.
proof
  Suppose, for contradiction, that there are positive integers a and b with a^3 = 2b^3. Let (a, b) be a solution with a + b minimal.
  Then a^3 is even, so a is even. Write a = 2x. Then 8x^3 = 2b^3, so b^3 = 4x^3 is even. Hence b is even. Write b = 2y. Then x^3 = 2y^3.
  Hence (x, y) is a smaller solution. This contradicts the choice of a and b."), ("a counterexample", "distill theorem t
  Let n be an integer with n ≥ 0. Then n^2 + n is even.
proof
  Take a counterexample with n smallest.
  If n = 0, then n^2 + n = 0 is even, which is a contradiction. So n ≥ 1. Write n = m + 1. Then n^2 + n = m^2 + m + 2(m + 1).
  Hence m^2 + m is not even. So m is a counterexample with m < n, which contradicts the minimality of n."), ("Putnam 2024 A1", "distill theorem t
  Let n be a positive integer. Then there exist positive integers a, b, and c satisfying 2a^n + 3b^n = 4c^n if and only if n = 1.
proof
  If n = 1, then a = 1, b = 2, c = 2 works, since 2·1 + 3·2 = 8 = 4·2.

  Now let n ≥ 2 and suppose, for contradiction, that there are positive integers a, b, c with 2a^n + 3b^n = 4c^n. Among all such triples choose one with a + b + c minimal.

  Case 1: n = 2. Then 2a^2 + 3b^2 = 4c^2. Reducing modulo 3 gives 2a^2 ≡ c^2 (mod 3). The squares modulo 3 are 0 and 1, so if a were not divisible by 3 we would have c^2 ≡ 2 (mod 3), which is impossible. Hence 3 divides a, and therefore 3 divides c^2, so 3 divides c. Now 3b^2 = 4c^2 - 2a^2 is divisible by 9, so 3 divides b^2 and hence 3 divides b. But then (a/3, b/3, c/3) is a solution in positive integers with a smaller sum, contradicting minimality.

  Case 2: n ≥ 3. Since 3b^n = 4c^n - 2a^n is even, b is even. Write b = 2y. Then 2a^n = 4c^n - 3·2^n·y^n is divisible by 4, so a^n is even and a is even. Write a = 2x. Then 4c^n = 2^(n+1) x^n + 3·2^n y^n. Since n ≥ 3, the right-hand side is divisible by 8, so c^n is even and c is even. Write c = 2z. Dividing the equation by 2^n gives 2x^n + 3y^n = 4z^n, so (x, y, z) is a solution with x + y + z < a + b + c, which contradicts the minimality of a + b + c.

  Hence there is no solution when n ≥ 2, and the theorem is proved. ∎")] do
    if let some problem ← codeViewProblem? (← read) text then throwError "[{name}] {problem}"

end Distill.Tests.SmallestSolution
