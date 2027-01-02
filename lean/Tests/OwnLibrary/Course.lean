import Tests.OwnLibraryLib

#eval Distill.Tests.OwnLibrary.check ["Course"] [
  ("Distill.Even", "Let n be an integer. We say that n is even if there exists an integer k such that n = 2 * k. We may also say that n is an even number."),
  ("Distill.Congruent", "Let n, a, and b be integers. We say that a is congruent to b modulo n, and write a ≡ b (mod n), if n ∣ a - b. We may also say that a and b are congruent modulo n."),
  ("Distill.PowerSet", "Let A be a set. We define the power set of A, written 𝒫 A, to be {X | X ⊆ A}."),
  ("Distill.Product", "Let A be a set of elements of α. Let B be a set of elements of β. We define the Cartesian product of A and B, written Product A B, to be {p | p.fst ∈ A ∧ p.snd ∈ B}. We may also call it the product of A and B."),
  ("Distill.Image", "Let f be a function from α to β. Let A be a set of elements of α. We define the image of A under f, written Image f A, to be {y | ∃ x, x ∈ A ∧ f x = y}.")]
