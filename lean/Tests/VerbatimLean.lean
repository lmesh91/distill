import Distill.Definitions.Sets
import Distill.Core.Registry

namespace Distill.Tests.VerbatimLean

open Distill

@[distill_name subset property of intersection]
theorem subset_inter {A B C : Set α} (hCA : C ⊆ A) (hCB : C ⊆ B) : C ⊆ A ∩ B := by
  intro x hx
  have ha : x ∈ A := hCA x hx
  have hb : x ∈ B := hCB x hx
  exact ⟨ha, hb⟩

end Distill.Tests.VerbatimLean
