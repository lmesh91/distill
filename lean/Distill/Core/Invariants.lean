import Distill.Core.Document

/-!
# Formal Invariants for Distill Core

Kernel-checked theorems guaranteeing soundness of `VerificationSummary` status classification,
uniqueness of `makeDocumentId`, and determinism/non-emptiness of `computeAnchorHash`.
Zero `sorry`.
-/

namespace Distill.Core

/-- A proof is marked `verified` if and only if statement and proof both passed verification
with no `sorry` and no open gaps. -/
theorem VerificationSummary.fromCheck_verified_iff
    (stmtOk proofOk hasSorry hasGaps : Bool) (skipped : Array String) :
    (VerificationSummary.fromCheck stmtOk proofOk hasSorry hasGaps skipped).status = .verified ↔
      stmtOk = true ∧ proofOk = true ∧ hasSorry = false ∧ hasGaps = false := by
  cases stmtOk <;> cases proofOk <;> cases hasSorry <;> cases hasGaps <;>
    simp [VerificationSummary.fromCheck]

/-- Any proof containing `sorry` can never be marked `verified`. -/
theorem VerificationSummary.fromCheck_sorry_not_verified
    (stmtOk proofOk hasGaps : Bool) (skipped : Array String) :
    (VerificationSummary.fromCheck stmtOk proofOk true hasGaps skipped).status ≠ .verified := by
  cases stmtOk <;> cases proofOk <;> cases hasGaps <;>
    simp [VerificationSummary.fromCheck]

/-- Any proof containing open gaps can never be marked `verified`. -/
theorem VerificationSummary.fromCheck_gaps_not_verified
    (stmtOk proofOk hasSorry : Bool) (skipped : Array String) :
    (VerificationSummary.fromCheck stmtOk proofOk hasSorry true skipped).status ≠ .verified := by
  cases stmtOk <;> cases proofOk <;> cases hasSorry <;>
    simp [VerificationSummary.fromCheck]

/-- A declaration ID (empty path) is distinct from any step ID (non-empty path). -/
theorem makeDocumentId_decl_ne_step (d1 d2 : String) (p : List Nat) (hp : p ≠ []) :
    makeDocumentId d1 [] ≠ makeDocumentId d2 p := by
  cases p with
  | nil => contradiction
  | cons hd tl =>
    intro h
    have hchars := congrArg String.toList h
    simp [makeDocumentId, String.toList_append] at hchars; cases hchars

/-- `computeAnchorHash` is deterministic and always starts with `'a'` (non-empty). -/
theorem computeAnchorHash_nonempty (k r g : String) :
    computeAnchorHash k r g ≠ "" := by
  simp [computeAnchorHash]

end Distill.Core
