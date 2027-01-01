import Distill
open Distill Distill.English

/-- Smaller. -/
@[simp] theorem aa {n : Nat} (small : n < 3) (k : Nat) (big : 3 ≤ k) : n < k := by
  omega

example : 1 < 5 := aa (big := by decide) (small := by decide) (k := 5)
