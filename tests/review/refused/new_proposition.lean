import Distill
open Distill Distill.Set Distill.English
distill theorem proposition inside
  Let A be a set. If x ∈ A implies P, then A = ∅.
proof
  intro h
  apply Set.ext
  · intro x hx
    exact (h x False hx).elim
  · intro x hx
    exact hx.elim
