import Distill.Course
open Distill Distill.Set Distill.English
distill theorem d3
  Let S be a set of integers. If k is an even integer implies 1 ∈ S, then 1 ∈ S.
proof
  intro h
  exact h 0 ⟨0, rfl⟩
