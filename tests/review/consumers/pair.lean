import Distill
open Distill Distill.English

theorem aa (a : Nat) (p : Bool) (b : Nat) : (a, p, b) = (a, p, b) := by
  rfl

example : (1, true, 2) = (1, true, 2) := aa 1 true 2
