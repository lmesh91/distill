import Distill.Course

/-!
# An induction needs its step

After a finished base case, "Thus the claim holds for every natural number" was read at the goal of the step, which nobody had begun, and automation proved it there. So an
induction without a step was verified (#285). The step is now closed only by a sentence that is about it.
-/

namespace Distill.Tests.StepOfInduction

open Distill.English

/-- error: One case is still missing -/
#guard_msgs (substring := true) in
distill theorem for every number
  Let n be a natural number. Then n^2 ≥ n.
proof
  We use induction on n.
  Base case: 0^2 = 0. So 0^2 ≥ 0.
  Thus the claim holds for every natural number.

/-- error: One case is still missing -/
#guard_msgs (substring := true) in
distill theorem in all cases
  Let n be a natural number. Then 4 divides 5^n - 1.
proof
  We use induction on n.
  Base case: 5^0 - 1 = 0, so 4 divides 5^0 - 1.
  Therefore, in all cases, the claim holds.

/-- error: One case is still missing -/
#guard_msgs (substring := true) in
distill theorem another object
  Let n be a natural number. Then 4 divides 5^n - 1.
proof
  We use induction on n.
  Base case: 5^0 - 1 = 0, so 4 divides 5^0 - 1.
  If 1 = 1, then the claim holds.

-- "The claim" says nothing of the number, in whatever it stands.
/-- error: One case is still missing -/
#guard_msgs (substring := true) in
distill theorem beside another claim
  Let n be a natural number. Then 0 + n = n.
proof
  We use induction on n.
  Base case: 0 + 0 = 0.
  Therefore, in all cases, 1 = 1 and the claim holds.

/-- error: One case is still missing -/
#guard_msgs (substring := true) in
distill theorem in a condition
  Let n be a natural number. Then 0 + n = n.
proof
  We use induction on n.
  Base case: 0 + 0 = 0.
  If 1 = 1, then 2 = 2 and the claim holds.

-- The `k` of a function is not the number of the step, as Lean reads it.
/-- error: One case is still missing -/
#guard_msgs (substring := true) in
distill theorem another k
  Let n be a natural number. Then 4 divides 5^n - 1.
proof
  We use induction on n.
  Base case: 5^0 - 1 = 0, so 4 divides 5^0 - 1.
  Define f : Nat → Nat by f(x) = (fun k : Nat => k) x.
  Therefore, in all cases, the claim holds.

/-- error: One case is still missing -/
#guard_msgs (substring := true) in
distill theorem something else is supposed
  Let n be a natural number. Then 4 divides 5^n - 1.
proof
  We use induction on n.
  Base case: 5^0 - 1 = 0, so 4 divides 5^0 - 1.
  Suppose for contradiction that 1 = 2. This is a contradiction. Therefore the claim holds.

/-- error: One case is still missing -/
#guard_msgs (substring := true) in
distill theorem a letter of its own
  Let n be a natural number. Then 4 divides 5^n - 1.
proof
  We use induction on n.
  Base case: 5^0 - 1 = 0, so 4 divides 5^0 - 1.
  Thus the claim holds for every natural number k.

/-- error: One case is still missing -/
#guard_msgs (substring := true) in
distill theorem a claim about all numbers
  Let n be a natural number. Then 4 divides 5^n - 1.
proof
  We use induction on n.
  Base case: 5^0 - 1 = 0, so 4 divides 5^0 - 1.
  For every natural number k, k ≥ 0. Therefore the claim holds.

/-- error: One case is still missing -/
#guard_msgs (substring := true) in
distill theorem a part about something else
  Let n be a natural number. Then 4 divides 5^n - 1.
proof
  We use induction on n.
  Base case: 5^0 - 1 = 0, so 4 divides 5^0 - 1.
  We show that 1 = 1:
    Then 1 = 1.
  Therefore the claim holds.

/-- error: One case is still missing -/
#guard_msgs (substring := true) in
distill theorem lean about something else
  Let n be a natural number. Then 4 divides 5^n - 1.
proof
  We use induction on n.
  Base case: 5^0 - 1 = 0, so 4 divides 5^0 - 1.
  have h9 : 1 = 1 := rfl
  Therefore the claim holds.

/-- error: One case is still missing -/
#guard_msgs (substring := true) in
distill theorem an object that is not its number
  Let n be a natural number. Then 4 divides 5^n - 1.
proof
  We use induction on n.
  Base case: 5^0 - 1 = 0, so 4 divides 5^0 - 1.
  Let c be a natural number with c = 1. Then c = 1. Thus the claim holds for every natural number.

/-- error: One case is still missing -/
#guard_msgs (substring := true) in
distill theorem a contradiction about something else
  Let n be a natural number. Then 4 does not divide 4n + 1.
proof
  We use induction on n.
  Base case: 4 does not divide 4 * 0 + 1.
  Suppose for contradiction that 1 = 2. This is a contradiction.

/-! ## What begins the step -/

#guard_msgs in
distill theorem its name
  Let n be a natural number. Then 4 divides 5^n - 1.
proof
  We use induction on n.
  Base case: 5^0 - 1 = 0, so 4 divides 5^0 - 1.
  The inductive step is clear.

#guard_msgs in
distill theorem another letter
  Let n be a natural number. Then 4 divides 5^n - 1.
proof
  We use induction on n.
  If n = 0, then 5^0 - 1 = 0, so 4 divides 5^0 - 1.
  Suppose that 4 divides 5^m - 1. Then 5^(m+1) - 1 = 5 * (5^m - 1) + 4. Hence 4 divides 5^(m+1) - 1.

#guard_msgs in
distill theorem without a heading
  Let n be a natural number. Then 4 divides 5^n - 1.
proof
  We proceed by induction on n.
  We have 5^0 - 1 = 0, so 4 divides 5^0 - 1.
  Assume the claim holds for k. Then 5^(k+1) - 1 = 5 * (5^k - 1) + 4. Hence 4 divides 5^(k+1) - 1.

-- Distill's letter for the number is the author's, too.
#guard_msgs in
theorem the_same_letter (n : Nat) : 0 + n = n := by
  We prove this by induction on n.
  Base case: 0 + 0 = 0.
  Assume that 0 + k = k for some k.
  Then 0 + (k + 1) = (0 + k) + 1 = k + 1.

#guard_msgs in
distill theorem its claim at once
  Let n be a natural number. Then 4 divides 5^n - 1.
proof
  We use induction on n.
  Base case: 5^0 - 1 = 0, so 4 divides 5^0 - 1.
  Then 5^(k+1) - 1 = 5 * (5^k - 1) + 4. Therefore the claim holds.

#guard_msgs in
distill theorem a calculation
  Let n and m be natural numbers. Then m + n = n + m.
proof
  We use induction on n.
  Base case: m + 0 = 0 + m.
  Then m + (k + 1) = (m + k) + 1 = (k + m) + 1 = (k + 1) + m.

#guard_msgs in
distill theorem its hypothesis as the reason
  Let n be a natural number. Then 4 divides 5^n - 1.
proof
  We use induction on n.
  Base case: 5^0 - 1 = 0, so 4 divides 5^0 - 1.
  Since 4 divides 5^k - 1, the claim holds.

#guard_msgs in
distill theorem the step for every number
  Let n be a natural number. Then 4 divides 5^n - 1.
proof
  We use induction on n.
  Base case: 5^0 - 1 = 0, so 4 divides 5^0 - 1.
  For every natural number m, if 4 divides 5^m - 1, then 4 divides 5^(m+1) - 1.

end Distill.Tests.StepOfInduction
