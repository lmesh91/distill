import Distill.Course
open Distill Distill.English

distill def Pythagorean triple
  Let a, b, and c be integers.
  We say that a, b, and c form a Pythagorean triple if a^2 + b^2 = c^2.

distill def primitive Pythagorean triple
  Let a, b, and c be integers.
  We say that a, b, and c form a primitive Pythagorean triple if a, b, and c form a Pythagorean triple and there is no integer d > 1 such that d ∣ a and d ∣ b and d ∣ c.

distill theorem equation
  Let x, y, and z be integers. Suppose that x, y, and z form a primitive Pythagorean triple. Then x^2 + y^2 = z^2.
proof
  By the definition of a primitive Pythagorean triple, x^2 + y^2 = z^2.

distill theorem swapped
  Let a, b, and c be integers. Suppose that a, b, and c form a primitive Pythagorean triple. Then b, a, and c form a primitive Pythagorean triple.
proof
  Then b, a, and c form a primitive Pythagorean triple because a, b, and c form a primitive Pythagorean triple.
