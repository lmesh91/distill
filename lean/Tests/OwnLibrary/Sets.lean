import Tests.OwnLibraryLib

#eval Distill.Tests.OwnLibrary.check ["Library/Sets"] [
  ("Distill.Set.Union", "Let A and B be sets. We define the union of A and B, written A ∪ B, to be {x | x ∈ A ∨ x ∈ B}."),
  ("Distill.Set.Subset", "Let A and B be sets. We write A ⊆ B if for every x ∈ A, x ∈ B.")]
