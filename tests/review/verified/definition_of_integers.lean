import Distill
open Distill Distill.Set Distill.English
set_option linter.unusedVariables false

distill def Pred
  Let n be a natural number.
  We define Pred n to mean that (1 : Int) - 2 = 0.

distill theorem demo
  Then ¬ Pred 0.
proof
  unfold Pred
  decide
