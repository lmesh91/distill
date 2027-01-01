import Distill
open Distill Distill.Set Distill.English

@[distill_name sample]
theorem sample (P Q : Prop) (hPQ : P ∨ Q) : Q ∨ P := by
  rcases hPQ with h1 | h2
  · exact Or.inr h1
  · exact Or.inl h2

theorem reuse (P Q : Prop) (h : P ∨ Q) : Q ∨ P :=
  sample P Q h
