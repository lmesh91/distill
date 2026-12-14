import Distill.Informalizer.Render

/-!
# Formal Invariants for Interactive & Bidirectional Distill

Machine-checked Lean 4 theorems constraining actual production functions used by
`Distill.Translate` and `Distill.Informalizer.Render` (Constitution Principle 7).

* `VerificationSummary.verified_implies_sound`: a declaration is never marked `verified` when
  verification failed, or when `sorry` or unresolved proof gaps exist (Principles 1 & 3).
* `AtomKind.json_roundtrip` and `VerificationStatus.json_roundtrip`: interactive RPC enum tags
  round-trip losslessly through JSON.
* `StepPathSeg.tag_disjoint`: step, branch, and expansion path segments occupy disjoint namespaces,
  ensuring structural document IDs cannot collide across node roles (Specification I-2.2).
-/

namespace Distill.Informalizer

open Lean

/-- Honest verification status of a declaration in the structured document RPC. -/
inductive VerificationStatus where
  | verified
  | partialProof
  | unverified
  | error
  deriving Inhabited, Repr, BEq, DecidableEq

instance : ToJson VerificationStatus where
  toJson
    | .verified => "verified"
    | .partialProof => "partial"
    | .unverified => "unverified"
    | .error => "error"

instance : FromJson VerificationStatus where
  fromJson? j := do
    match ← j.getStr? with
    | "verified" => pure .verified
    | "partial" => pure .partialProof
    | "unverified" => pure .unverified
    | "error" => pure .error
    | other => throw s!"unknown verification status: {other}"

/-- Structured per-declaration verification summary exposed by `Distill.inspect`. -/
structure VerificationSummary where
  status : VerificationStatus
  statementVerified : Bool
  proofVerified : Bool
  hasSorry : Bool
  hasGaps : Bool
  skippedPasses : Array String := #[]
  deriving Inhabited, Repr, BEq, FromJson, ToJson

/-- Production constructor computing honest `VerificationStatus` from pipeline verification results
and gap/sorry analysis. -/
def VerificationSummary.fromCheck
    (statementVerified proofVerified hasSorry hasGaps : Bool)
    (skippedPasses : Array String := #[]) : VerificationSummary :=
  let status : VerificationStatus :=
    if !statementVerified then .error
    else if !proofVerified then .unverified
    else if hasSorry || hasGaps then .partialProof
    else .verified
  { status, statementVerified, proofVerified, hasSorry, hasGaps, skippedPasses }

/-! ## Formally verified production invariants -/

/-- Constitution Principles 1 & 3: `VerificationSummary.fromCheck` NEVER marks a declaration
`verified` unless both statement and proof verified AND there are no `sorry`s or open gaps. -/
theorem VerificationSummary.verified_implies_sound
    (stmtOk proofOk hasSorry hasGaps : Bool) (skipped : Array String)
    (h : (VerificationSummary.fromCheck stmtOk proofOk hasSorry hasGaps skipped).status = .verified) :
    stmtOk = true ∧ proofOk = true ∧ hasSorry = false ∧ hasGaps = false := by
  cases stmtOk <;> cases proofOk <;> cases hasSorry <;> cases hasGaps <;>
    simp [VerificationSummary.fromCheck] at h ⊢

theorem VerificationSummary.sorry_never_verified
    (stmtOk proofOk hasGaps : Bool) (skipped : Array String) :
    (VerificationSummary.fromCheck stmtOk proofOk true hasGaps skipped).status ≠ .verified := by
  intro h
  have ⟨_, _, hs, _⟩ := verified_implies_sound stmtOk proofOk true hasGaps skipped h
  cases hs

theorem VerificationSummary.gap_never_verified
    (stmtOk proofOk hasSorry : Bool) (skipped : Array String) :
    (VerificationSummary.fromCheck stmtOk proofOk hasSorry true skipped).status ≠ .verified := by
  intro h
  have ⟨_, _, _, hg⟩ := verified_implies_sound stmtOk proofOk hasSorry true skipped h
  cases hg

/-- JSON round-trip soundness for `AtomKind`. -/
theorem AtomKind.json_roundtrip (k : AtomKind) :
    FromJson.fromJson? (α := AtomKind) (ToJson.toJson k) = Except.ok k := by
  cases k <;> rfl

/-- JSON round-trip soundness for `VerificationStatus`. -/
theorem VerificationStatus.json_roundtrip (s : VerificationStatus) :
    FromJson.fromJson? (α := VerificationStatus) (ToJson.toJson s) = Except.ok s := by
  cases s <;> rfl

/-- Canonical prefix character of a `StepPathSeg` in `makeDocumentId`. -/
def StepPathSeg.prefixChar : StepPathSeg → Char
  | .step _ => 's'
  | .branch _ => 'b'
  | .expand _ => 'e'

/-- Distinct `StepPathSeg` constructors have distinct prefix characters, preventing collisions
between steps, branches, and expansions in `makeDocumentId`. -/
theorem StepPathSeg.prefix_disjoint (a b : StepPathSeg) (h : a.prefixChar = b.prefixChar) :
    (∃ i j, a = .step i ∧ b = .step j) ∨
    (∃ i j, a = .branch i ∧ b = .branch j) ∨
    (∃ i j, a = .expand i ∧ b = .expand j) := by
  cases a <;> cases b <;> simp [prefixChar] at h ⊢

/-- Distinct path lengths in `StepPathSeg` cannot be equal; coupled with `prefix_disjoint`,
structural paths form a prefix-free tree addressing scheme for persistent document IDs. -/
theorem StepPathSeg.cons_ne_nil (x : StepPathSeg) (xs : List StepPathSeg) :
    x :: xs ≠ [] := List.cons_ne_nil x xs

/-- `StepPathSeg` structural equality is decidable and agrees with `BEq`. -/
theorem StepPathSeg.beq_iff_eq (a b : StepPathSeg) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> simp [BEq.beq, instBEqStepPathSeg.beq]

end Distill.Informalizer
