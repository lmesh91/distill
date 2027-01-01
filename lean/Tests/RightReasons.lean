import Distill.Course

/-!
# Reasons that are right, and reasons that are not needed

"Since b is even, 2 divides n" gives a right reason, also if the proof that Lean has found used that 4 divides b. Whoever reads that the reason is not needed
changes a proof that was right. So a reason is right if the step fails without it, once everything that says as much is taken away. A reason about something else is
still told, also if the sentence names a method.
-/

namespace Distill.Tests.RightReasons

open Distill.English

/-! ## Right, where more is known -/

#guard_msgs in
distill theorem a multiple of four
  Let b and n be integers. Suppose 4 divides b and 3n = 4 * 5 - b. Then 2 divides n.
proof
  We know that b is even. Since b is even, 2 divides n.

#guard_msgs in
distill theorem greater than two
  Let n be an integer. Suppose n > 2. Then 2n ≥ 4.
proof
  Since n ≥ 2, 2n ≥ 4.

#guard_msgs in
distill theorem at least three
  Let n be an integer. Suppose n ≥ 3. Then n^2 ≥ 4.
proof
  We have that n^2 ≥ 4 because n ≥ 2.

#guard_msgs in
distill theorem an equation
  Let a and k be integers. Suppose a = 2k. Then a^2 is even.
proof
  Since a is even, a^2 is even.

#guard_msgs in
distill theorem a square
  Let a be an integer. Suppose 4 divides a. Then a^2 is even.
proof
  Since a is even, a^2 is even.

#guard_msgs in
distill theorem with a method
  Let a and b be integers. Suppose a and b are even. Then 8 divides a^3.
proof
  Since a is even, 8 divides a^3 by divisibility of powers.

/-! ## About something else -/

/-- warning: This gives as a reason that 'b' is even, but that is not needed to see that 'a ^ 2' is even. -/
#guard_msgs in
distill theorem the other one
  Let a and b be integers. Suppose a is even and b is even. Then a^2 is even.
proof
  Since b is even, a^2 is even.

-- That n = 6 says more, and without it "n is even" is not enough.
/-- warning: This gives as a reason that 'n' is even, but that is not needed to see that 'n > 3'. -/
#guard_msgs in
distill theorem not enough
  Let n be an integer. Suppose n = 6. Then n > 3.
proof
  Since n is even, n > 3.

-- 2b is even whatever b is.
/-- warning: This gives as a reason that 'b' is even, but that is not needed to see that 'a' is even. -/
#guard_msgs in
distill theorem even without it
  Let a and b be integers. Suppose 4 divides b and a = 2b + 2. Then a is even.
proof
  Since b is even, a is even.

/-- warning: This gives as a reason that 'n ≥ 2', but that is not needed to see that 'n + 1 > n'. -/
#guard_msgs in
distill theorem always greater
  Let n be an integer. Suppose n > 2. Then n + 1 > n.
proof
  Since n ≥ 2, n + 1 > n.

-- The name of a method does not make a wrong reason right.
/-- warning: This gives as a reason that 'b' is even, but that is not needed to see that '8 ∣ a ^ 3'. -/
#guard_msgs in
distill theorem the other one with a method
  Let a and b be integers. Suppose a and b are even. Then 8 divides a^3.
proof
  Since b is even, 8 divides a^3 by divisibility of powers.

/-- warning: This gives as a reason that 'b' is odd, but that is not needed to see that 'a ^ 2 ≡ 1 (mod 8)'. -/
#guard_msgs in
distill theorem the other one by remainders
  Let a and b be integers. Suppose a and b are odd. Then a^2 ≡ 1 (mod 8).
proof
  Since b is odd, a^2 ≡ 1 (mod 8) by looking at all remainders.

end Distill.Tests.RightReasons
