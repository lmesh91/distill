import Distill
open Distill Distill.English

theorem aa ⦃n : Nat⦄ (h : n = 0) : n = 0 := by
  exact h

example : ∀ ⦃n : Nat⦄, n = 0 → n = 0 := aa
