import Distill

theorem good : True := by
  trivial

open Distill.English
distill example
  1 + 1 = 2.
proof
  Therefore 1 + 1 = 2.
