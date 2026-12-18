import Distill
open Distill

/-!
# Untitled Document

Write your mathematical exposition, definitions, lemmas, and theorems below.
-/

/-!
Elementary Set Algebra. Throughout this note, let $A$, $B$, and $C$ be sets of elements of a fixed ambient type, with intersection $A\cap B$, union $A\cup B$, and inclusion $A\subseteq B$.
-/

def CommonPart {α : Type} (A B : Set α) : Set α :=
  A ∩ B

theorem inter_right_incl {α : Type} (A B : Set α) : A ∩ B ⊆ B := by
  intro x hx
  exact hx.right
distill_citation inter_right_incl "InterSubsetRight"

theorem SubsetInter {α : Type} (A B C : Set α) (h1 : C ⊆ A) (h2 : C ⊆ B) : C ⊆ A ∩ B := by
  intro x hx
  have h : x ∈ A ∧ x ∈ B := ⟨h1 x hx, h2 x hx⟩
  exact h
distill_citation SubsetInter "SubsetInter"

theorem InterRightBound {α : Type} (A B C : Set α) (h : B ⊆ C) : A ∩ B ⊆ C := by
  intro x hx
  have h1 : x ∈ B := inter_right_incl A B x hx
  exact h x h1
distill_citation InterRightBound "InterRightBound"

theorem InterComm {α : Type} (A B : Set α) : A ∩ B = B ∩ A := by
  ext
  · intro x hx
    have h : x ∈ B ∧ x ∈ A := ⟨hx.right, hx.left⟩
    exact h
  · intro x hx
    have h : x ∈ A ∧ x ∈ B := ⟨hx.right, hx.left⟩
    exact h
distill_citation InterComm "InterComm"

theorem SubsetRefl {α : Type} (A : Set α) : A ⊆ A := by
  intro x hx
  exact hx
distill_citation SubsetRefl "SubsetRefl"

theorem UnionIntroLeft {α : Type} (A B : Set α) : A ⊆ A ∪ B := by
  intro x hx
  exact Or.inl hx
distill_citation UnionIntroLeft "UnionIntroLeft"

theorem MistakeRecovery {α : Type} (A B : Set α) : A ∩ B ⊆ A := by
  intro x hx
  exact hx.left
distill_citation MistakeRecovery "MistakeRecovery"
