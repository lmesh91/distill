import Distill

/-!
# What a false claim is false for

The numbers have to satisfy everything that is known, and Lean decides that. If there are none, or if something is known that is not
decided, the message does not say that the claim is false.
-/

namespace Distill.Tests.FalseFor

open Distill Distill.Set Distill.English

def Even (n : Int) : Prop := ∃ k, n = 2 * k
distill adjective Even "even"

/-- error: Distill cannot see that this follows from what is known so far. In fact, it is false for a = 0 and b = 1: the left side is 0, and the right side is 1 -/
#guard_msgs in
example (a b : Int) : a * a = b := by
  Then a * a = b.

/-- error: Distill cannot see that this follows from what is known so far. In fact, it is false for n = 2 and k = 1, which satisfy everything that is known about them: the left side is 4, and the right side is 2 -/
#guard_msgs in
example (n k : Int) (h : n = 2 * k) (p : 0 < n) : n * n = 2 * k := by
  Then n * n = 2 * k.

-- A property that a definition explains is decided, too.
/-- error: Distill cannot see that this follows from what is known so far. In fact, it is false for n = 1, which satisfies everything that is known about it -/
#guard_msgs in
example (n : Int) (p : 0 < n) : Even n := by
  Then n is even.

-- What is known contradicts itself, so nothing is false here.
/-- warning: This follows only because the facts so far contradict each other, and from those everything follows. Say which facts it comes from with "since", or say that this is a contradiction. -/
#guard_msgs in
example (n : Int) (h : n < 0) (p : 0 < n) : Even n := by
  Then n is even.

-- Nobody knows what `P n` is.
/-- error: Distill cannot see that this follows from what is known so far. Say which facts it follows from with 'since', or add a step before it -/
#guard_msgs in
example (P : Int → Prop) (n : Int) (h : P n) : n = 1 := by
  Then n = 1.

-- With real knowledge about `n` that is not decided, nothing is claimed about small numbers.
/-- error: Distill cannot see that this follows from what is known so far. Say which facts it follows from with 'since', or add a step before it -/
#guard_msgs in
example (f : Int → Int) (n : Int) (h : f n = 0) : n = 1 := by
  Then n = 1.

end Distill.Tests.FalseFor
