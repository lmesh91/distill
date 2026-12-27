import Distill

/-- As in the course, which would be a second environment here -/
def Even (n : Int) : Prop := ∃ k, n = 2 * k
distill adjective Even "even"
open Distill Distill.Set Distill.English
distill theorem shared letter
  Let S be a set of integers. Suppose that k is an even integer implies m ∈ S. Then m ∈ S.
proof
  have h : ∀ k : Int, Even k → m ∈ S := by assumption
  exact h 0 ⟨0, rfl⟩
