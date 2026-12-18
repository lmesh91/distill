import Distill
open Distill

/-!
# Untitled Document

Write your mathematical exposition, definitions, lemmas, and theorems below.
-/

def RelativeDiff {α : Type} (A B : Set α) : Set α :=
  {x | x ∈ A ∧ x ∉ B}

theorem inter_symm_renamed {α : Type} (A B : Set α) : A ∩ B ⊆ B ∩ A := by
  intro x hx
  have h : x ∈ A := hx.left
  have h1 : x ∈ B ∧ x ∈ A := ⟨hx.right, h⟩
  exact h1
distill_citation inter_symm_renamed "InterSymmDemo"

theorem InsertStepDemo {α : Type} (A B : Set α) : A ∩ B ⊆ A := by
  intro x hx
  exact hx.left
distill_citation InsertStepDemo "InsertStepDemo"
