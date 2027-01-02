import Tests.OwnLibraryLib

-- One definition with all that is said about it, and nothing of it again below.
#eval Distill.Tests.OwnLibrary.check ["Library/Sets"] [
  ("Distill.Set.ProperSubset", "Let A and B be sets. We say that A is a proper subset of B, and write A ⊊ B, if A ⊆ B and A ≠ B. We may also say that A is a strict subset of B, that A is properly contained in B, or that A is strictly contained in B."),
  ("Distill.Set.Union", "Let A and B be sets. We define the union of A and B, written A ∪ B, to be {x | x ∈ A ∨ x ∈ B}."),
  ("Distill.Set.Diff", "Let A and B be sets. We define the set difference of A and B, written A \\ B, to be {x | x ∈ A ∧ ¬x ∈ B}."),
  ("Distill.Set.Subset", "Let A and B be sets. We write A ⊆ B if for every x ∈ A, x ∈ B.")]
