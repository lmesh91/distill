import Distill
open Distill Distill.English

distill theorem demo
  Then (1 : Int) / (1 + 1) = 0 and (1 : Rat) / (1 + 1) ≠ 0.
proof
  decide +kernel
