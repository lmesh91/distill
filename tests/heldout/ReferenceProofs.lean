import Distill.Definitions.Sets

open Distill

namespace Distill.Heldout

universe u

variable {α : Type u}

/-!
# Held-Out Reference Proofs for Distill

Kernel-checked Lean 4.36.0 reference proofs for every valid theorem in
`tests/heldout/cases.json`:
- Section A: 16 diverse valid theorems covering the demo set-theory universe
- Section B: 10 valid twins for the minimal-pair invalid-proof tests
- Section C: 12 multi-style proofs (4 theorems × 3 distinct proof styles each)

This file is frozen alongside `cases.json` and verified with `lake env lean`.
-/

/-! ## Section A: Valid Theorems -/

/-- A1: Transitivity of subset. -/
theorem subset_trans {A B C : Set α} (hAB : A ⊆ B) (hBC : B ⊆ C) : A ⊆ C := by
  intro x hx
  have hB : x ∈ B := hAB x hx
  exact hBC x hB

/-- A2: Left inclusion into a union. -/
theorem subset_union_left (A B : Set α) : A ⊆ A ∪ B := by
  intro x hx
  exact Or.inl hx

/-- A3: Right inclusion into a union. -/
theorem subset_union_right (A B : Set α) : B ⊆ A ∪ B := by
  intro x hx
  exact Or.inr hx

/-- A4: Universal property of union (least upper bound). -/
theorem union_subset {A B C : Set α} (hAC : A ⊆ C) (hBC : B ⊆ C) : A ∪ B ⊆ C := by
  intro x hx
  cases hx with
  | inl hA => exact hAC x hA
  | inr hB => exact hBC x hB

/-- A5: Commutativity of union. -/
theorem union_comm (A B : Set α) : A ∪ B = B ∪ A := by
  ext
  · intro x hx
    cases hx with
    | inl hA => exact Or.inr hA
    | inr hB => exact Or.inl hB
  · intro x hx
    cases hx with
    | inl hB => exact Or.inr hB
    | inr hA => exact Or.inl hA

/-- A6: Associativity of intersection. -/
theorem inter_assoc (A B C : Set α) : (A ∩ B) ∩ C = A ∩ (B ∩ C) := by
  ext
  · intro x hx
    exact ⟨hx.left.left, ⟨hx.left.right, hx.right⟩⟩
  · intro x hx
    exact ⟨⟨hx.left, hx.right.left⟩, hx.right.right⟩

/-- A7: Associativity of union. -/
theorem union_assoc (A B C : Set α) : (A ∪ B) ∪ C = A ∪ (B ∪ C) := by
  ext
  · intro x hx
    cases hx with
    | inl hAB =>
      cases hAB with
      | inl hA => exact Or.inl hA
      | inr hB => exact Or.inr (Or.inl hB)
    | inr hC => exact Or.inr (Or.inr hC)
  · intro x hx
    cases hx with
    | inl hA => exact Or.inl (Or.inl hA)
    | inr hBC =>
      cases hBC with
      | inl hB => exact Or.inl (Or.inr hB)
      | inr hC => exact Or.inr hC

/-- A8: Idempotence of intersection. -/
theorem inter_self (A : Set α) : A ∩ A = A := by
  ext
  · intro x hx
    exact hx.left
  · intro x hx
    exact ⟨hx, hx⟩

/-- A9: Idempotence of union. -/
theorem union_self (A : Set α) : A ∪ A = A := by
  ext
  · intro x hx
    cases hx with
    | inl hA => exact hA
    | inr hA => exact hA
  · intro x hx
    exact Or.inl hx

/-- A10: Left distributivity of intersection over union. -/
theorem inter_union_distrib_left (A B C : Set α) : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  ext
  · intro x hx
    have hA : x ∈ A := hx.left
    cases hx.right with
    | inl hB => exact Or.inl ⟨hA, hB⟩
    | inr hC => exact Or.inr ⟨hA, hC⟩
  · intro x hx
    cases hx with
    | inl hAB => exact ⟨hAB.left, Or.inl hAB.right⟩
    | inr hAC => exact ⟨hAC.left, Or.inr hAC.right⟩

/-- A11: Left distributivity of union over intersection. -/
theorem union_inter_distrib_left (A B C : Set α) : A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) := by
  ext
  · intro x hx
    cases hx with
    | inl hA => exact ⟨Or.inl hA, Or.inl hA⟩
    | inr hBC => exact ⟨Or.inr hBC.left, Or.inr hBC.right⟩
  · intro x hx
    cases hx.left with
    | inl hA => exact Or.inl hA
    | inr hB =>
      cases hx.right with
      | inl hA => exact Or.inl hA
      | inr hC => exact Or.inr ⟨hB, hC⟩

/-- A12: Absorption law (union over intersection). -/
theorem union_inter_absorb (A B : Set α) : A ∪ (A ∩ B) = A := by
  ext
  · intro x hx
    cases hx with
    | inl hA => exact hA
    | inr hAB => exact hAB.left
  · intro x hx
    exact Or.inl hx

/-- A13: Monotonicity of intersection. -/
theorem inter_subset_inter {A B C D : Set α} (hAC : A ⊆ C) (hBD : B ⊆ D) : A ∩ B ⊆ C ∩ D := by
  intro x hx
  exact ⟨hAC x hx.left, hBD x hx.right⟩

/-- A14: Monotonicity of union. -/
theorem union_subset_union {A B C D : Set α} (hAC : A ⊆ C) (hBD : B ⊆ D) : A ∪ B ⊆ C ∪ D := by
  intro x hx
  cases hx with
  | inl hA => exact Or.inl (hAC x hA)
  | inr hB => exact Or.inr (hBD x hB)

/-- A15: Characterization of subset via union equality. -/
theorem subset_iff_union_eq_right {A B : Set α} : A ⊆ B ↔ A ∪ B = B := by
  constructor
  · intro hAB
    ext
    · intro x hx
      cases hx with
      | inl hA => exact hAB x hA
      | inr hB => exact hB
    · intro x hx
      exact Or.inr hx
  · intro hEq x hA
    have hUnion : x ∈ A ∪ B := Or.inl hA
    rw [hEq] at hUnion
    exact hUnion

/-- A16: Intersection of two set-builder sets equals set-builder of conjunction. -/
theorem set_builder_inter (P Q : α → Prop) : {x | P x} ∩ {x | Q x} = {x | P x ∧ Q x} := by
  ext
  · intro x hx
    exact ⟨hx.left, hx.right⟩
  · intro x hx
    exact ⟨hx.left, hx.right⟩

/-- A17: Existential witness propagation along a subset. -/
theorem nonempty_of_subset {A B : Set α} (hAB : A ⊆ B) (hA : ∃ x, x ∈ A) : ∃ x, x ∈ B := by
  cases hA with
  | intro x hx => exact ⟨x, hAB x hx⟩

/-! ## Section B: Valid Twins for Invalid-Proof Minimal Pairs -/

/-- B1 (valid twin): Intersection is a subset of its left factor. -/
theorem pair_flipped_subset_valid (A B : Set α) : A ∩ B ⊆ A := by
  intro x hx
  exact hx.left

/-- B2 (valid twin): Intersection is a subset of union. -/
theorem pair_and_or_valid (A B : Set α) : A ∩ B ⊆ A ∪ B := by
  intro x hx
  exact Or.inl hx.left

/-- B3 (valid twin): Union is a subset when both summands are subsets. -/
theorem pair_dropped_case_valid {A B C : Set α} (hAC : A ⊆ C) (hBC : B ⊆ C) : A ∪ B ⊆ C := by
  intro x hx
  cases hx with
  | inl hA => exact hAC x hA
  | inr hB => exact hBC x hB

/-- B4 (valid twin): If A ⊆ B then A ∩ B = A (both inclusions shown). -/
theorem pair_missing_direction_valid {A B : Set α} (hAB : A ⊆ B) : A ∩ B = A := by
  ext
  · intro x hx
    exact hx.left
  · intro x hx
    exact ⟨hx, hAB x hx⟩

/-- B5 (valid twin): Subset transitivity without circularity. -/
theorem pair_circular_valid {A B C : Set α} (hAB : A ⊆ B) (hBC : B ⊆ C) : A ⊆ C := by
  intro x hx
  have hB : x ∈ B := hAB x hx
  exact hBC x hB

/-- B6 (valid twin): Monotonicity of intersection with correctly oriented hypotheses. -/
theorem pair_wrong_hypothesis_valid {A B C D : Set α} (hAB : A ⊆ B) (hCD : C ⊆ D) :
    A ∩ C ⊆ B ∩ D := by
  intro x hx
  exact ⟨hAB x hx.left, hCD x hx.right⟩

/-- B7 (valid twin): If A ∪ B ⊆ C then A ⊆ C. -/
theorem pair_invalid_converse_valid {A B C : Set α} (h : A ∪ B ⊆ C) : A ⊆ C := by
  intro x hx
  exact h x (Or.inl hx)

/-- B8 (valid twin): Nonempty intersection yields witnesses in both sets. -/
theorem pair_quantifier_swap_valid {A B : Set α} (h : ∃ x, x ∈ A ∩ B) :
    (∃ x, x ∈ A) ∧ (∃ x, x ∈ B) := by
  cases h with
  | intro x hx => exact ⟨⟨x, hx.left⟩, ⟨x, hx.right⟩⟩

/-- B9 (valid twin): Distributivity inclusion (A ∩ B) ∪ (A ∩ C) ⊆ A ∩ (B ∪ C). -/
theorem pair_false_distrib_valid (A B C : Set α) : (A ∩ B) ∪ (A ∩ C) ⊆ A ∩ (B ∪ C) := by
  intro x hx
  cases hx with
  | inl hAB => exact ⟨hAB.left, Or.inl hAB.right⟩
  | inr hAC => exact ⟨hAC.left, Or.inr hAC.right⟩

/-- B10 (valid twin): Predicate implication induces subset on set-builder sets. -/
theorem pair_set_builder_valid {P Q : α → Prop} (h : ∀ x, P x → Q x) :
    {x | P x} ⊆ {x | Q x} := by
  intro x hx
  exact h x hx

/-! ## Section C: Multi-Style Proofs -/

/-! ### Helper lemmas for algebraic styles -/

private theorem subset_refl_aux (A : Set α) : A ⊆ A := fun _ hx => hx

private theorem inter_left_aux (A B : Set α) : A ∩ B ⊆ A := fun _ hx => hx.left

private theorem inter_right_aux (A B : Set α) : A ∩ B ⊆ B := fun _ hx => hx.right

private theorem subset_inter_aux {A B C : Set α} (hCA : C ⊆ A) (hCB : C ⊆ B) : C ⊆ A ∩ B :=
  fun x hx => ⟨hCA x hx, hCB x hx⟩

private theorem union_subset_comm_aux (A B : Set α) : A ∪ B ⊆ B ∪ A := by
  intro x hx
  cases hx with
  | inl hA => exact Or.inr hA
  | inr hB => exact Or.inl hB

/-! ### Multi-Style 1: Commutativity of Union (`A ∪ B = B ∪ A`) -/

/-- C1 Style 1: Direct element-chasing on both inclusions. -/
theorem union_comm_style_element (A B : Set α) : A ∪ B = B ∪ A := by
  ext
  · intro x hx
    cases hx with
    | inl hA => exact Or.inr hA
    | inr hB => exact Or.inl hB
  · intro x hx
    cases hx with
    | inl hB => exact Or.inr hB
    | inr hA => exact Or.inl hA

/-- C1 Style 2: Symmetric helper lemma applied twice. -/
theorem union_comm_style_symmetry (A B : Set α) : A ∪ B = B ∪ A := by
  exact Set.ext (union_subset_comm_aux A B) (union_subset_comm_aux B A)

/-- C1 Style 3: Point-free algebraic proof via the universal property of union. -/
theorem union_comm_style_algebraic (A B : Set α) : A ∪ B = B ∪ A := by
  ext
  · exact union_subset (subset_union_right B A) (subset_union_left B A)
  · exact union_subset (subset_union_right A B) (subset_union_left A B)

/-! ### Multi-Style 2: Absorption Law (`A ∩ (A ∪ B) = A`) -/

/-- C2 Style 1: Direct double-inclusion element proof. -/
theorem inter_union_absorb_style_direct (A B : Set α) : A ∩ (A ∪ B) = A := by
  ext
  · intro x hx
    exact hx.left
  · intro x hx
    exact ⟨hx, Or.inl hx⟩

/-- C2 Style 2: Backward-chaining point-free proof via subset combinators. -/
theorem inter_union_absorb_style_backward (A B : Set α) : A ∩ (A ∪ B) = A := by
  apply Set.ext
  · exact inter_left_aux A (A ∪ B)
  · exact subset_inter_aux (subset_refl_aux A) (subset_union_left A B)

/-- C2 Style 3: Equational chain using distributivity, idempotence, and dual absorption. -/
theorem inter_union_absorb_style_equational (A B : Set α) : A ∩ (A ∪ B) = A := by
  calc
    A ∩ (A ∪ B) = (A ∩ A) ∪ (A ∩ B) := inter_union_distrib_left A A B
    _ = A ∪ (A ∩ B) := by rw [inter_self]
    _ = A := union_inter_absorb A B

/-! ### Multi-Style 3: Associativity of Intersection (`(A ∩ B) ∩ C = A ∩ (B ∩ C)`) -/

/-- C3 Style 1: Explicit step-by-step forward chaining. -/
theorem inter_assoc_style_forward (A B C : Set α) : (A ∩ B) ∩ C = A ∩ (B ∩ C) := by
  ext
  · intro x hx
    have hAB : x ∈ A ∩ B := hx.left
    have hC : x ∈ C := hx.right
    have hA : x ∈ A := hAB.left
    have hB : x ∈ B := hAB.right
    have hBC : x ∈ B ∩ C := ⟨hB, hC⟩
    exact ⟨hA, hBC⟩
  · intro x hx
    have hA : x ∈ A := hx.left
    have hBC : x ∈ B ∩ C := hx.right
    have hB : x ∈ B := hBC.left
    have hC : x ∈ C := hBC.right
    have hAB : x ∈ A ∩ B := ⟨hA, hB⟩
    exact ⟨hAB, hC⟩

/-- C3 Style 2: Simultaneous destructuring of nested conjunctions. -/
theorem inter_assoc_style_destructure (A B C : Set α) : (A ∩ B) ∩ C = A ∩ (B ∩ C) := by
  ext
  · intro x ⟨⟨hA, hB⟩, hC⟩
    exact ⟨hA, hB, hC⟩
  · intro x ⟨hA, hB, hC⟩
    exact ⟨⟨hA, hB⟩, hC⟩

/-- C3 Style 3: Point-free algebraic proof using subset combinators. -/
theorem inter_assoc_style_algebraic (A B C : Set α) : (A ∩ B) ∩ C = A ∩ (B ∩ C) := by
  apply Set.ext
  · have hAB : (A ∩ B) ∩ C ⊆ A ∩ B := inter_left_aux (A ∩ B) C
    have hA : (A ∩ B) ∩ C ⊆ A := subset_trans hAB (inter_left_aux A B)
    have hB : (A ∩ B) ∩ C ⊆ B := subset_trans hAB (inter_right_aux A B)
    have hC : (A ∩ B) ∩ C ⊆ C := inter_right_aux (A ∩ B) C
    exact subset_inter_aux hA (subset_inter_aux hB hC)
  · have hA : A ∩ (B ∩ C) ⊆ A := inter_left_aux A (B ∩ C)
    have hBC : A ∩ (B ∩ C) ⊆ B ∩ C := inter_right_aux A (B ∩ C)
    have hB : A ∩ (B ∩ C) ⊆ B := subset_trans hBC (inter_left_aux B C)
    have hC : A ∩ (B ∩ C) ⊆ C := subset_trans hBC (inter_right_aux B C)
    exact subset_inter_aux (subset_inter_aux hA hB) hC

/-! ### Multi-Style 4: Subset Characterization (`A ⊆ B ↔ A ∩ B = A`) -/

/-- C4 Style 1: Direct element-chasing for both directions of the biconditional. -/
theorem subset_iff_inter_eq_style_direct {A B : Set α} : A ⊆ B ↔ A ∩ B = A := by
  constructor
  · intro hAB
    ext
    · intro x hx
      exact hx.left
    · intro x hx
      exact ⟨hx, hAB x hx⟩
  · intro hEq x hA
    have hAB : x ∈ A ∩ B := by
      rw [hEq]
      exact hA
    exact hAB.right

/-- C4 Style 2: Algebraic proof using subset combinators and equational rewriting. -/
theorem subset_iff_inter_eq_style_algebraic {A B : Set α} : A ⊆ B ↔ A ∩ B = A := by
  constructor
  · intro hAB
    exact Set.ext (inter_left_aux A B) (subset_inter_aux (subset_refl_aux A) hAB)
  · intro hEq
    rw [← hEq]
    exact inter_right_aux A B

/-- C4 Style 3: Backward-chaining ("it suffices to show") proof. -/
theorem subset_iff_inter_eq_style_backward {A B : Set α} : A ⊆ B ↔ A ∩ B = A := by
  apply Iff.intro
  · intro hAB
    apply Set.ext
    · intro x hx
      exact hx.left
    · intro x hx
      apply And.intro
      · exact hx
      · exact hAB x hx
  · intro hEq
    intro x hA
    suffices hAB : x ∈ A ∩ B from hAB.right
    rw [hEq]
    exact hA

end Distill.Heldout
