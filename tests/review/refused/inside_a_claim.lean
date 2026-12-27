import Distill

/-- As in the course, which would be a second environment here -/
def Even (n : Int) : Prop := ∃ k, n = 2 * k
distill adjective Even "even"
open Distill Distill.Set Distill.English
distill theorem nested iff
  Let S be a set of integers. If S = ∅, then (k is an even integer implies 1 ∈ S) if and only if 1 ∈ S.
proof
  intro _
  exact ⟨fun h => h 0 ⟨0, rfl⟩, fun h _ _ => h⟩
