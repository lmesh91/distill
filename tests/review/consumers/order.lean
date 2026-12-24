import Distill
open Distill Distill.English

theorem aa (a : Nat) (p : Int) (b : Nat) : a + b = a + b := by
  rfl

example : 1 + 3 = 1 + 3 := aa 1 2 3
