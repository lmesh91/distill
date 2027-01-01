import Distill
open Distill Distill.Set Distill.English
set_option linter.unusedVariables false

distill def spacecount : Nat := "a  b".length

theorem four : spacecount = 4 := rfl
