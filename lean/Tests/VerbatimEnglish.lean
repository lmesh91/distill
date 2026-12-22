import Distill.Definitions.Sets
import Distill.English.Statement

namespace Distill.Tests.VerbatimEnglish

open Distill Distill.English

distill theorem subset property of intersection
  Let A, B, and C be sets.
  Suppose that C ⊆ A and C ⊆ B.
  Then C ⊆ A ∩ B.
proof
  By the definition of subset, it suffices to show that if x ∈ C, x ∈ A ∩ B.
  Let x ∈ C.
  Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.
  Similarly, because C ⊆ B and x ∈ C, we have that x ∈ B by the definition of subset.
  Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection.

end Distill.Tests.VerbatimEnglish
