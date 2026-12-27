import Distill.Course
open Distill Distill.Set Distill.English
distill theorem c1
  Let S be a set of integers. If k and m ∈ S implies 1 ∈ S, then S = ∅ or 1 ∈ S.
proof
  intro h
  rcases Classical.em (S = ∅) with e | e
  · exact Or.inl e
  · refine Or.inr (Classical.byContradiction fun g => e (Set.ext ?_ ?_))
    · intro x hx
      exact (g (h x x hx hx)).elim
    · intro x hx
      exact hx.elim
#check @c1
