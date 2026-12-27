import Distill

/-- As in the course, which would be a second environment here -/
def Even (n : Int) : Prop := ∃ k, n = 2 * k
distill adjective Even "even"
open Distill Distill.Set Distill.English
distill theorem in braces
  Let S = {m ∈ ℤ | k is an even integer implies m > 0}. Then 0 ∉ S.
proof
  subst_vars
  intro h
  exact absurd (h 0 ⟨0, rfl⟩) (Int.lt_irrefl 0)
