import Distill
open Distill Distill.Set Distill.English
set_option linter.unusedVariables false

distill theorem demo
  Let k be a natural number.
  Define f : Nat → Nat by f(n + k) = n for all n.
  Then f 0 = 0.
proof
  We have that f (0 + 0) = 0.
  Therefore, f 0 = 0.
