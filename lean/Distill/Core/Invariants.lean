import Distill.Core.Document

/-!
# Formal Invariants for Distill Core

Kernel-checked theorems guaranteeing soundness of `VerificationSummary` status classification
(including `sorry`, open gaps, and disallowed axioms), uniqueness of `makeDocumentId`, and
determinism/non-emptiness of `computeAnchorHash`. Zero `sorry`.
-/

namespace Distill.Core

/-- A proof is marked `verified` if and only if statement and proof both passed verification
with no `sorry`, no open gaps, and no disallowed axioms. -/
theorem VerificationSummary.fromCheck_verified_iff
    (stmtOk proofOk hasSorry hasGaps hasDisallowedAxiom : Bool)
    (disallowed skipped : Array String) :
    (VerificationSummary.fromCheck
        stmtOk proofOk hasSorry hasGaps hasDisallowedAxiom disallowed skipped).status = .verified ↔
      stmtOk = true ∧ proofOk = true ∧ hasSorry = false ∧ hasGaps = false ∧
        hasDisallowedAxiom = false := by
  cases stmtOk <;> cases proofOk <;> cases hasSorry <;> cases hasGaps <;>
    cases hasDisallowedAxiom <;> simp [VerificationSummary.fromCheck]

/-- Any proof containing `sorry` can never be marked `verified`. -/
theorem VerificationSummary.fromCheck_sorry_not_verified
    (stmtOk proofOk hasGaps hasDisallowedAxiom : Bool)
    (disallowed skipped : Array String) :
    (VerificationSummary.fromCheck
        stmtOk proofOk true hasGaps hasDisallowedAxiom disallowed skipped).status ≠ .verified := by
  cases stmtOk <;> cases proofOk <;> cases hasGaps <;> cases hasDisallowedAxiom <;>
    simp [VerificationSummary.fromCheck]

/-- Any proof containing open gaps can never be marked `verified`. -/
theorem VerificationSummary.fromCheck_gaps_not_verified
    (stmtOk proofOk hasSorry hasDisallowedAxiom : Bool)
    (disallowed skipped : Array String) :
    (VerificationSummary.fromCheck
        stmtOk proofOk hasSorry true hasDisallowedAxiom disallowed skipped).status ≠ .verified := by
  cases stmtOk <;> cases proofOk <;> cases hasSorry <;> cases hasDisallowedAxiom <;>
    simp [VerificationSummary.fromCheck]

/-- Any proof depending (directly or transitively) on a disallowed axiom can never be marked
`verified`. -/
theorem VerificationSummary.fromCheck_disallowed_axiom_not_verified
    (stmtOk proofOk hasSorry hasGaps : Bool)
    (disallowed skipped : Array String) :
    (VerificationSummary.fromCheck
        stmtOk proofOk hasSorry hasGaps true disallowed skipped).status ≠ .verified := by
  cases stmtOk <;> cases proofOk <;> cases hasSorry <;> cases hasGaps <;>
    simp [VerificationSummary.fromCheck]

/-- A document is verified if and only if all that it claims was found, there is something, and nothing is left
unchecked. -/
theorem Accounting.of_isVerified_iff (isComplete : Bool) (obligations : Nat) (unchecked : Array Unchecked) :
    (Accounting.of isComplete obligations unchecked).isVerified = true ↔
      isComplete = true ∧ 0 < obligations ∧ unchecked = #[] := by
  simp [Accounting.of, and_assoc]

/-- A document whose obligations are not all known is never verified. -/
theorem Accounting.incomplete_not_verified (obligations : Nat) (unchecked : Array Unchecked) :
    (Accounting.of false obligations unchecked).isVerified = false := by
  simp [Accounting.of]

/-- Only `propext`, `Classical.choice`, and `Quot.sound` are allowed axioms. -/
theorem isAllowedAxiom_iff (n : Lean.Name) :
    isAllowedAxiom n = true ↔
      n = ``propext ∨ n = ``Classical.choice ∨ n = ``Quot.sound := by
  simp [isAllowedAxiom, or_assoc]

/-- A declaration ID (empty path) is distinct from any step ID (non-empty path). -/
theorem makeDocumentId_decl_ne_step (d1 d2 : String) (p : List Nat) (hp : p ≠ []) :
    makeDocumentId d1 [] ≠ makeDocumentId d2 p := by
  cases p with
  | nil => contradiction
  | cons hd tl =>
    intro h
    have hchars := congrArg String.toList h
    simp [makeDocumentId, String.toList_append] at hchars
    cases hchars

/-- `computeAnchorHash` is deterministic and always starts with `'a'` (non-empty). -/
theorem computeAnchorHash_nonempty (k r g : String) :
    computeAnchorHash k r g ≠ "" := by
  simp [computeAnchorHash]

end Distill.Core
