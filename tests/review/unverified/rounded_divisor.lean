import Distill
open Distill Distill.Set Distill.English
distill theorem rounded to nothing
  For all natural numbers n and m, if n > 0 and m > n then (1 : ℚ)/((n / m : ℕ) : ℚ) = 0.
proof
  intro n m h
  rw [Nat.div_eq_of_lt h.2]
  grind
