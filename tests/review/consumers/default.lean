import Distill
open Distill Distill.English

theorem aa (n : Nat := 0) : n = n := by
  rfl

example : 0 = 0 := aa
