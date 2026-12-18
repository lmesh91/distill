import Distill.Definitions.Sets

/-!
# Independent Held-Out Evaluation Suite Specification (Iteration 5)

Authored under a strict information barrier using only `Distill.Definitions.Sets`
and Lean 4 core logic. Contains:
- 20 valid elementary set-theory theorems across 6 categories
- 10 adversarial invalid proofs that must fail to elaborate
-/

namespace Distill.Tests.English.HeldOutSpec

/-- Shared user-defined set-theory predicates/operations used by the held-out suite. -/
def sharedPrelude : String :=
  "import Distill.Definitions.Sets\n" ++
  "open Distill\n\n" ++
  "def EmptySet {α : Type u} : Set α := {_x | False}\n" ++
  "def SetDiff {α : Type u} (A B : Set α) : Set α := {x | x ∈ A ∧ x ∉ B}\n" ++
  "def DisjointSet {α : Type u} (A B : Set α) : Prop := ∀ x, x ∈ A → x ∉ B\n" ++
  "def NonemptySet {α : Type u} (A : Set α) : Prop := ∃ x, x ∈ A\n"

/-- Specification of a single held-out evaluation test case. -/
structure HeldOutCase where
  id : String
  category : String
  header : String
  referenceLeanProof : String
  expectedValid : Bool
  naturalEnglishSteps : Array String
  deriving Repr, BEq

/-- The 30 immutable held-out test cases (20 valid + 10 adversarial invalid). -/
def heldOutCases : Array HeldOutCase := #[
  -- =========================================================================
  -- Category 1: Subset & membership reasoning (4 valid theorems)
  -- =========================================================================
  {
    id := "heldout_sub_01"
    category := "subset_membership"
    header := "theorem heldout_sub_01 {α : Type} (A B C D : Set α) (hAB : A ⊆ B) (hCD : C ⊆ D) : A ∩ C ⊆ B ∩ D"
    referenceLeanProof := "by\n  intro x hx\n  exact ⟨hAB x hx.1, hCD x hx.2⟩"
    expectedValid := true
    naturalEnglishSteps := #[
      "Let x ∈ A ∩ C.",
      "We have x ∈ A and x ∈ C.",
      "Since A ⊆ B, we have x ∈ B.",
      "Since C ⊆ D, we have x ∈ D.",
      "Therefore x ∈ B ∩ D."
    ]
  },
  {
    id := "heldout_sub_02"
    category := "subset_membership"
    header := "theorem heldout_sub_02 {α : Type} (A B C D : Set α) (hAB : A ⊆ B) (hCD : C ⊆ D) : A ∪ C ⊆ B ∪ D"
    referenceLeanProof := "by\n  intro x hx\n  cases hx with\n  | inl hA => exact Or.inl (hAB x hA)\n  | inr hC => exact Or.inr (hCD x hC)"
    expectedValid := true
    naturalEnglishSteps := #[
      "Let x ∈ A ∪ C.",
      "By cases on x ∈ A ∪ C:",
      "Assume x ∈ A. Since A ⊆ B, we have x ∈ B, so x ∈ B ∪ D.",
      "Assume x ∈ C. Since C ⊆ D, we have x ∈ D, so x ∈ B ∪ D.",
      "We conclude A ∪ C ⊆ B ∪ D."
    ]
  },
  {
    id := "heldout_sub_03"
    category := "subset_membership"
    header := "theorem heldout_sub_03 {α : Type} (A B C D : Set α) (hAB : A ⊆ B) (hBC : B ⊆ C) (hAD : A ⊆ D) : A ⊆ C ∩ D"
    referenceLeanProof := "by\n  intro x hx\n  exact ⟨hBC x (hAB x hx), hAD x hx⟩"
    expectedValid := true
    naturalEnglishSteps := #[
      "Let x ∈ A.",
      "Since A ⊆ B, we have x ∈ B.",
      "Since B ⊆ C, we have x ∈ C.",
      "Since A ⊆ D, we have x ∈ D.",
      "Therefore x ∈ C ∩ D."
    ]
  },
  {
    id := "heldout_sub_04"
    category := "subset_membership"
    header := "theorem heldout_sub_04 {α : Type} (A B C : Set α) : (A ∪ B ⊆ C) ↔ (A ⊆ C ∧ B ⊆ C)"
    referenceLeanProof := "by\n  constructor\n  · intro h\n    exact ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩\n  · intro ⟨hA, hB⟩ x hx\n    cases hx with\n    | inl ha => exact hA x ha\n    | inr hb => exact hB x hb"
    expectedValid := true
    naturalEnglishSteps := #[
      "We prove both directions.",
      "Assume A ∪ B ⊆ C.",
      "Let x ∈ A. Then x ∈ A ∪ B, hence x ∈ C, so A ⊆ C.",
      "Let x ∈ B. Then x ∈ A ∪ B, hence x ∈ C, so B ⊆ C.",
      "Conversely, assume A ⊆ C and B ⊆ C, and let x ∈ A ∪ B.",
      "By cases on x ∈ A ∪ B, either x ∈ A or x ∈ B; in either case x ∈ C.",
      "We conclude (A ∪ B ⊆ C) ↔ (A ⊆ C ∧ B ⊆ C)."
    ]
  },

  -- =========================================================================
  -- Category 2: Set equality via extensionality (4 valid theorems)
  -- =========================================================================
  {
    id := "heldout_ext_01"
    category := "extensionality"
    header := "theorem heldout_ext_01 {α : Type} (A : Set α) : A ∪ A = A"
    referenceLeanProof := "by\n  apply Set.ext\n  · intro x hx\n    cases hx with\n    | inl h => exact h\n    | inr h => exact h\n  · intro x hx\n    exact Or.inl hx"
    expectedValid := true
    naturalEnglishSteps := #[
      "By extensionality.",
      "First, let x ∈ A ∪ A. By cases on x ∈ A ∪ A, in either case x ∈ A.",
      "Second, let x ∈ A. Then x ∈ A ∪ A.",
      "We conclude A ∪ A = A."
    ]
  },
  {
    id := "heldout_ext_02"
    category := "extensionality"
    header := "theorem heldout_ext_02 {α : Type} (A B : Set α) : A ∩ (A ∪ B) = A"
    referenceLeanProof := "by\n  apply Set.ext\n  · intro x hx\n    exact hx.1\n  · intro x hx\n    exact ⟨hx, Or.inl hx⟩"
    expectedValid := true
    naturalEnglishSteps := #[
      "By extensionality.",
      "First, let x ∈ A ∩ (A ∪ B). We have x ∈ A.",
      "Second, let x ∈ A. Then x ∈ A ∪ B, so x ∈ A ∩ (A ∪ B).",
      "We conclude A ∩ (A ∪ B) = A."
    ]
  },
  {
    id := "heldout_ext_03"
    category := "extensionality"
    header := "theorem heldout_ext_03 {α : Type} (A B C : Set α) : (A ∪ B) ∪ C = A ∪ (B ∪ C)"
    referenceLeanProof := "by\n  apply Set.ext\n  · intro x hx\n    cases hx with\n    | inl hAB =>\n      cases hAB with\n      | inl hA => exact Or.inl hA\n      | inr hB => exact Or.inr (Or.inl hB)\n    | inr hC => exact Or.inr (Or.inr hC)\n  · intro x hx\n    cases hx with\n    | inl hA => exact Or.inl (Or.inl hA)\n    | inr hBC =>\n      cases hBC with\n      | inl hB => exact Or.inl (Or.inr hB)\n      | inr hC => exact Or.inr hC"
    expectedValid := true
    naturalEnglishSteps := #[
      "By extensionality.",
      "First, let x ∈ (A ∪ B) ∪ C.",
      "By cases on x ∈ (A ∪ B) ∪ C: if x ∈ A then x ∈ A ∪ (B ∪ C); if x ∈ B then x ∈ B ∪ C hence x ∈ A ∪ (B ∪ C); if x ∈ C then x ∈ B ∪ C hence x ∈ A ∪ (B ∪ C).",
      "Second, let x ∈ A ∪ (B ∪ C).",
      "By cases on x ∈ A ∪ (B ∪ C): if x ∈ A then x ∈ A ∪ B hence x ∈ (A ∪ B) ∪ C; if x ∈ B then x ∈ A ∪ B hence x ∈ (A ∪ B) ∪ C; if x ∈ C then x ∈ (A ∪ B) ∪ C.",
      "We conclude (A ∪ B) ∪ C = A ∪ (B ∪ C)."
    ]
  },
  {
    id := "heldout_ext_04"
    category := "extensionality"
    header := "theorem heldout_ext_04 {α : Type} (A B C : Set α) : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C)"
    referenceLeanProof := "by\n  apply Set.ext\n  · intro x ⟨hA, hBC⟩\n    cases hBC with\n    | inl hB => exact Or.inl ⟨hA, hB⟩\n    | inr hC => exact Or.inr ⟨hA, hC⟩\n  · intro x hx\n    cases hx with\n    | inl hAB => exact ⟨hAB.1, Or.inl hAB.2⟩\n    | inr hAC => exact ⟨hAC.1, Or.inr hAC.2⟩"
    expectedValid := true
    naturalEnglishSteps := #[
      "By extensionality.",
      "First, let x ∈ A ∩ (B ∪ C). We have x ∈ A and x ∈ B ∪ C.",
      "By cases on x ∈ B ∪ C: if x ∈ B then x ∈ A ∩ B; if x ∈ C then x ∈ A ∩ C. Thus x ∈ (A ∩ B) ∪ (A ∩ C).",
      "Second, let x ∈ (A ∩ B) ∪ (A ∩ C).",
      "By cases on x ∈ (A ∩ B) ∪ (A ∩ C): if x ∈ A ∩ B then x ∈ A and x ∈ B ∪ C; if x ∈ A ∩ C then x ∈ A and x ∈ B ∪ C. Thus x ∈ A ∩ (B ∪ C).",
      "We conclude A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C)."
    ]
  },

  -- =========================================================================
  -- Category 3: Set difference & complements (4 valid theorems)
  -- =========================================================================
  {
    id := "heldout_diff_01"
    category := "set_difference"
    header := "theorem heldout_diff_01 {α : Type} (A B : Set α) : SetDiff A B ⊆ A"
    referenceLeanProof := "by\n  intro x hx\n  exact hx.1"
    expectedValid := true
    naturalEnglishSteps := #[
      "Let x ∈ SetDiff A B.",
      "We have x ∈ A and x ∉ B.",
      "Therefore x ∈ A."
    ]
  },
  {
    id := "heldout_diff_02"
    category := "set_difference"
    header := "theorem heldout_diff_02 {α : Type} (A B : Set α) : SetDiff A B ∩ B ⊆ EmptySet"
    referenceLeanProof := "by\n  intro x ⟨⟨_, hnotB⟩, hB⟩\n  exact hnotB hB"
    expectedValid := true
    naturalEnglishSteps := #[
      "Let x ∈ SetDiff A B ∩ B.",
      "We have x ∈ SetDiff A B and x ∈ B.",
      "From x ∈ SetDiff A B, we have x ∉ B.",
      "Contradiction with x ∈ B.",
      "Therefore x ∈ EmptySet."
    ]
  },
  {
    id := "heldout_diff_03"
    category := "set_difference"
    header := "theorem heldout_diff_03 {α : Type} (A B C : Set α) : SetDiff A (B ∪ C) = SetDiff A B ∩ SetDiff A C"
    referenceLeanProof := "by\n  apply Set.ext\n  · intro x ⟨hA, hnotBC⟩\n    exact ⟨⟨hA, fun hB => hnotBC (Or.inl hB)⟩, ⟨hA, fun hC => hnotBC (Or.inr hC)⟩⟩\n  · intro x ⟨⟨hA, hnotB⟩, ⟨_, hnotC⟩⟩\n    refine ⟨hA, fun hBC => ?_⟩\n    cases hBC with\n    | inl hB => exact hnotB hB\n    | inr hC => exact hnotC hC"
    expectedValid := true
    naturalEnglishSteps := #[
      "By extensionality.",
      "First, let x ∈ SetDiff A (B ∪ C). We have x ∈ A and x ∉ B ∪ C.",
      "If x ∈ B then x ∈ B ∪ C, contradiction; hence x ∉ B and x ∈ SetDiff A B.",
      "If x ∈ C then x ∈ B ∪ C, contradiction; hence x ∉ C and x ∈ SetDiff A C.",
      "Thus x ∈ SetDiff A B ∩ SetDiff A C.",
      "Second, let x ∈ SetDiff A B ∩ SetDiff A C. We have x ∈ A, x ∉ B, and x ∉ C.",
      "Assume x ∈ B ∪ C. By cases on x ∈ B ∪ C, either x ∈ B (contradiction) or x ∈ C (contradiction).",
      "Thus x ∉ B ∪ C, so x ∈ SetDiff A (B ∪ C).",
      "We conclude SetDiff A (B ∪ C) = SetDiff A B ∩ SetDiff A C."
    ]
  },
  {
    id := "heldout_diff_04"
    category := "set_difference"
    header := "theorem heldout_diff_04 {α : Type} (A B C : Set α) (hAB : A ⊆ B) : SetDiff C B ⊆ SetDiff C A"
    referenceLeanProof := "by\n  intro x ⟨hC, hnotB⟩\n  exact ⟨hC, fun hA => hnotB (hAB x hA)⟩"
    expectedValid := true
    naturalEnglishSteps := #[
      "Let x ∈ SetDiff C B.",
      "We have x ∈ C and x ∉ B.",
      "Assume x ∈ A. Since A ⊆ B, we have x ∈ B, contradiction.",
      "Hence x ∉ A.",
      "Therefore x ∈ SetDiff C A."
    ]
  },

  -- =========================================================================
  -- Category 4: Contradiction, negation & disjointness (3 valid theorems)
  -- =========================================================================
  {
    id := "heldout_disj_01"
    category := "contradiction_disjoint"
    header := "theorem heldout_disj_01 {α : Type} (A B : Set α) (h : DisjointSet A B) : DisjointSet B A"
    referenceLeanProof := "by\n  intro x hB hA\n  exact h x hA hB"
    expectedValid := true
    naturalEnglishSteps := #[
      "Let x ∈ B.",
      "Assume x ∈ A.",
      "Since DisjointSet A B and x ∈ A, we have x ∉ B.",
      "Contradiction with x ∈ B.",
      "We conclude DisjointSet B A."
    ]
  },
  {
    id := "heldout_disj_02"
    category := "contradiction_disjoint"
    header := "theorem heldout_disj_02 {α : Type} (A B C : Set α) (hAB : DisjointSet A B) (hCA : C ⊆ A) : DisjointSet C B"
    referenceLeanProof := "by\n  intro x hC hB\n  exact hAB x (hCA x hC) hB"
    expectedValid := true
    naturalEnglishSteps := #[
      "Let x ∈ C.",
      "Assume x ∈ B.",
      "Since C ⊆ A, we have x ∈ A.",
      "Since DisjointSet A B and x ∈ A, we have x ∉ B.",
      "Contradiction.",
      "We conclude DisjointSet C B."
    ]
  },
  {
    id := "heldout_disj_03"
    category := "contradiction_disjoint"
    header := "theorem heldout_disj_03 {α : Type} (A B : Set α) (x : α) (hAB : A ⊆ B) (hnotB : x ∉ B) : x ∉ A"
    referenceLeanProof := "by\n  intro hA\n  exact hnotB (hAB x hA)"
    expectedValid := true
    naturalEnglishSteps := #[
      "Assume x ∈ A.",
      "Since A ⊆ B, we have x ∈ B.",
      "Contradiction with x ∉ B.",
      "Therefore x ∉ A."
    ]
  },

  -- =========================================================================
  -- Category 5: Existentials & nonemptiness (2 valid theorems)
  -- =========================================================================
  {
    id := "heldout_nonempty_01"
    category := "existentials_nonempty"
    header := "theorem heldout_nonempty_01 {α : Type} (A B : Set α) (hA : NonemptySet A) (hAB : A ⊆ B) : NonemptySet B"
    referenceLeanProof := "by\n  cases hA with\n  | intro x hx => exact ⟨x, hAB x hx⟩"
    expectedValid := true
    naturalEnglishSteps := #[
      "Obtain x ∈ A from hA.",
      "Since A ⊆ B, we have x ∈ B.",
      "Witness x.",
      "Therefore NonemptySet B."
    ]
  },
  {
    id := "heldout_nonempty_02"
    category := "existentials_nonempty"
    header := "theorem heldout_nonempty_02 {α : Type} (A B : Set α) (h : NonemptySet (A ∩ B)) : NonemptySet A ∧ NonemptySet B"
    referenceLeanProof := "by\n  cases h with\n  | intro x hx => exact ⟨⟨x, hx.1⟩, ⟨x, hx.2⟩⟩"
    expectedValid := true
    naturalEnglishSteps := #[
      "Obtain x ∈ A ∩ B from h.",
      "We have x ∈ A and x ∈ B.",
      "Witness x to show NonemptySet A.",
      "Witness x to show NonemptySet B.",
      "Therefore NonemptySet A ∧ NonemptySet B."
    ]
  },

  -- =========================================================================
  -- Category 6: Multi-declaration lemma reuse (3-lemma chain)
  -- =========================================================================
  {
    id := "heldout_chain_01"
    category := "multi_decl_reuse"
    header := "theorem heldout_chain_01 {α : Type} (A B C : Set α) (h : A ⊆ B) : A ∩ C ⊆ B ∩ C"
    referenceLeanProof := "by\n  intro x hx\n  exact ⟨h x hx.1, hx.2⟩"
    expectedValid := true
    naturalEnglishSteps := #[
      "Let x ∈ A ∩ C.",
      "We have x ∈ A and x ∈ C.",
      "Since A ⊆ B, we have x ∈ B.",
      "Therefore x ∈ B ∩ C."
    ]
  },
  {
    id := "heldout_chain_02"
    category := "multi_decl_reuse"
    header := "theorem heldout_chain_02 {α : Type} (A B : Set α) : A ∩ B = B ∩ A"
    referenceLeanProof := "by\n  apply Set.ext\n  · intro x hx\n    exact ⟨hx.2, hx.1⟩\n  · intro x hx\n    exact ⟨hx.2, hx.1⟩"
    expectedValid := true
    naturalEnglishSteps := #[
      "By extensionality.",
      "First, let x ∈ A ∩ B. We have x ∈ A and x ∈ B, hence x ∈ B ∩ A.",
      "Second, let x ∈ B ∩ A. We have x ∈ B and x ∈ A, hence x ∈ A ∩ B.",
      "We conclude A ∩ B = B ∩ A."
    ]
  },
  {
    id := "heldout_chain_03"
    category := "multi_decl_reuse"
    header := "theorem heldout_chain_03 {α : Type} (A B C : Set α) (h : A ⊆ B) : C ∩ A ⊆ C ∩ B"
    referenceLeanProof := "by\n  rw [heldout_chain_02 C A, heldout_chain_02 C B]\n  exact heldout_chain_01 A B C h"
    expectedValid := true
    naturalEnglishSteps := #[
      "We claim C ∩ A = A ∩ C by heldout_chain_02.",
      "We claim C ∩ B = B ∩ C by heldout_chain_02.",
      "We claim A ∩ C ⊆ B ∩ C by heldout_chain_01.",
      "Therefore C ∩ A ⊆ C ∩ B."
    ]
  },

  -- =========================================================================
  -- Adversarial Invalid Proofs (10 traps — MUST fail to elaborate)
  -- =========================================================================
  {
    id := "heldout_adv_01"
    category := "adversarial_invalid"
    header := "theorem heldout_adv_01 {α : Type} (A B : Set α) : A ∪ B ⊆ A ∩ B"
    referenceLeanProof := ""
    expectedValid := false
    naturalEnglishSteps := #[
      "Let x ∈ A ∪ B.",
      "We have x ∈ A and x ∈ B.",
      "Therefore x ∈ A ∩ B."
    ]
  },
  {
    id := "heldout_adv_02"
    category := "adversarial_invalid"
    header := "theorem heldout_adv_02 {α : Type} (A B : Set α) (h : A ⊆ B) : B ⊆ A"
    referenceLeanProof := ""
    expectedValid := false
    naturalEnglishSteps := #[
      "Let x ∈ B.",
      "Since A ⊆ B, we have x ∈ A.",
      "Therefore B ⊆ A."
    ]
  },
  {
    id := "heldout_adv_03"
    category := "adversarial_invalid"
    header := "theorem heldout_adv_03 {α : Type} (A B C : Set α) (hAB : A ⊆ B) (hBC : B ⊆ C) : A ⊆ C"
    referenceLeanProof := ""
    expectedValid := false
    naturalEnglishSteps := #[
      "Let x ∈ A.",
      "We claim x ∈ C by hAB.",
      "Therefore A ⊆ C."
    ]
  },
  {
    id := "heldout_adv_04"
    category := "adversarial_invalid"
    header := "theorem heldout_adv_04 {α : Type} (A B C : Set α) (hA : A ⊆ C) (hB : B ⊆ C) : A ∪ B ⊆ C"
    referenceLeanProof := ""
    expectedValid := false
    naturalEnglishSteps := #[
      "Let x ∈ A ∪ B.",
      "Assume x ∈ A.",
      "Since A ⊆ C, we have x ∈ C.",
      "Therefore A ∪ B ⊆ C."
    ]
  },
  {
    id := "heldout_adv_05"
    category := "adversarial_invalid"
    header := "theorem heldout_adv_05 {α : Type} (A : Set α) (x y : α) (hx : x ∈ A) : NonemptySet A"
    referenceLeanProof := ""
    expectedValid := false
    naturalEnglishSteps := #[
      "Witness y.",
      "We have y ∈ A.",
      "Therefore NonemptySet A."
    ]
  },
  {
    id := "heldout_adv_06"
    category := "adversarial_invalid"
    header := "theorem heldout_adv_06 {α : Type} (A B : Set α) (h : A ⊆ B) : A = B"
    referenceLeanProof := ""
    expectedValid := false
    naturalEnglishSteps := #[
      "By extensionality.",
      "First, A ⊆ B holds by h.",
      "Therefore A = B."
    ]
  },
  {
    id := "heldout_adv_07"
    category := "adversarial_invalid"
    header := "theorem heldout_adv_07 {α : Type} (A B : Set α) (x : α) (hx : x ∈ A) : x ∈ B"
    referenceLeanProof := ""
    expectedValid := false
    naturalEnglishSteps := #[
      "Assume x ∉ B.",
      "Contradiction.",
      "Therefore x ∈ B."
    ]
  },
  {
    id := "heldout_adv_08"
    category := "adversarial_invalid"
    header := "theorem heldout_adv_08 {α : Type} (A B : Set α) : SetDiff A B ⊆ SetDiff B A"
    referenceLeanProof := ""
    expectedValid := false
    naturalEnglishSteps := #[
      "Let x ∈ SetDiff A B.",
      "We have x ∈ A and x ∉ B.",
      "Therefore x ∈ B and x ∉ A.",
      "We conclude SetDiff A B ⊆ SetDiff B A."
    ]
  },
  {
    id := "heldout_adv_09"
    category := "adversarial_invalid"
    header := "theorem heldout_adv_09 {α : Type} (A B : Set α) : A ∩ B ⊆ A"
    referenceLeanProof := ""
    expectedValid := false
    naturalEnglishSteps := #[
      "Let x ∈ A ∩ B.",
      "We have x ∈ A.",
      "Therefore A ∩ B ⊆ A.",
      "We claim x ∈ B ∧ x ∉ B."
    ]
  },
  {
    id := "heldout_adv_10"
    category := "adversarial_invalid"
    header := "theorem heldout_adv_10 {α : Type} (A B : Set α) (h : NonemptySet (A ∪ B)) : NonemptySet (A ∩ B)"
    referenceLeanProof := ""
    expectedValid := false
    naturalEnglishSteps := #[
      "Obtain x ∈ A ∪ B from h.",
      "We have x ∈ A and x ∈ B.",
      "Witness x.",
      "Therefore NonemptySet (A ∩ B)."
    ]
  }
]

end Distill.Tests.English.HeldOutSpec
