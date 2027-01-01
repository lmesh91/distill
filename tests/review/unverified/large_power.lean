import Distill
open Distill Distill.English

distill theorem small
  Then 1 / (2^100) = 0.
proof
  decide +kernel
