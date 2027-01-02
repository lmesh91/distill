import Tests.OwnLibraryLib

#eval Distill.Tests.OwnLibrary.check ["Course"] [
  ("Distill.Even", "Let n be an integer. We say that n is even if there exists an integer k such that n = 2 * k."),
  ("Distill.PowerSet", "Let A be a set. We define the power set of A, written PowerSet A, to be {X | X ⊆ A}."),
  ("Distill.Image", "Let f be a function from α to β. Let A be a set of elements of α. We define the image of A under f, written Image f A, to be {y | ∃ x, x ∈ A ∧ f x = y}.")]
