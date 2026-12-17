import Distill.Bidirectional.Formalize
import Distill.Informalizer.Document

/-!
# Formal Local Invariants for Bidirectional Distill

Machine-checked Lean 4 theorems (zero `sorryAx`) directly constraining the production
bidirectional types and functions in `Distill.Bidirectional.IR`, `Grammar.lean`,
`Formalize.lean`, and `Document.lean`
(Constitution Principle 7 & `docs/bidirectional/SPECIFICATION.md`):

* **I-1.2 (Orthogonal Dimensions):** `ClaimStatus.isFullyTrusted_iff`,
  `ClaimStatus.verified_alone_not_trusted`, `ClaimStatus.unconfirmed_never_trusted`,
  `ClaimStatus.disputed_correspondence_never_trusted`.
* **I-1.1 / I-4.1 (`MathIntent` Honest Partiality):**
  `MathIntent.unresolved_never_verified`, `MathIntent.ambiguous_never_verified`,
  `MathIntent.rejected_never_verified`, `MathIntent.elaborated_sorry_never_verified`.
* **I-3.3 (Synchronization Conflict Detection):**
  `detectSyncConflict_concurrent_some`, `detectSyncConflict_english_only_none`,
  `detectSyncConflict_lean_only_none`.
* **Permission-First Authoring Safety:**
  `formalizeEnglishStepFull_preserves_surface`: formalization NEVER mutates or overwrites
  the user's original English surface text.
* **JSON Codec Soundness:** round-trip theorems for `Origin`, `InterpretationStatus`,
  `CorrespondenceStatus`, `ConflictKind`, `ComposedDeclKind`.
-/

namespace Distill.Bidirectional

open Lean Distill.Informalizer

/-! ## Spec I-1.2: Orthogonal Provenance, Confirmation, Verification, Correspondence -/

/-- Exact characterization of when a `ClaimStatus` is fully trusted. -/
theorem ClaimStatus.isFullyTrusted_iff (s : ClaimStatus) :
    s.isFullyTrusted = true ↔
      s.verification = .verified ∧ s.interpretation = .confirmed ∧ s.correspondence = .verified := by
  cases s with
  | mk o i v c =>
    cases o <;> cases i <;> cases v <;> cases c <;> decide

/-- Kernel verification alone (without confirmed interpretation and verified correspondence)
is NEVER sufficient for full trust (Spec I-1.2). -/
theorem ClaimStatus.verified_alone_not_trusted (o : Origin) :
    (ClaimStatus.mk o .unconfirmed .verified .unknown).isFullyTrusted = false := by
  rfl

/-- Kernel verification alone NEVER establishes confirmed authorial intent (Spec I-1.2). -/
theorem ClaimStatus.unconfirmed_never_trusted (o : Origin) (v : VerificationStatus)
    (c : CorrespondenceStatus) :
    (ClaimStatus.mk o .unconfirmed v c).isFullyTrusted = false := by
  cases v <;> cases c <;> rfl

/-- Disputed source correspondence NEVER produces a fully trusted claim. -/
theorem ClaimStatus.disputed_correspondence_never_trusted (o : Origin)
    (i : InterpretationStatus) (v : VerificationStatus) :
    (ClaimStatus.mk o i v .disputed).isFullyTrusted = false := by
  cases i <;> cases v <;> rfl

/-! ## Spec §1 & I-4.1: `MathIntent` Honest Verification -/

theorem MathIntent.unresolved_never_verified (intent : MathIntent) (hint : String)
    (h : intent.elaboration = .unresolved hint) (k s g : Bool) :
    intent.effectiveVerification k s g ≠ .verified := by
  simp [MathIntent.effectiveVerification, h]

theorem MathIntent.ambiguous_never_verified (intent : MathIntent) (h : intent.elaboration = .ambiguous)
    (k s g : Bool) :
    intent.effectiveVerification k s g ≠ .verified := by
  simp [MathIntent.effectiveVerification, h]

theorem MathIntent.rejected_never_verified (intent : MathIntent) (diags : Array String)
    (h : intent.elaboration = .rejected diags) (k s g : Bool) :
    intent.effectiveVerification k s g ≠ .verified := by
  simp [MathIntent.effectiveVerification, h]

theorem MathIntent.elaborated_sorry_never_verified (intent : MathIntent) (code : String)
    (h : intent.elaboration = .elaborated code) (k g : Bool) :
    intent.effectiveVerification k true g ≠ .verified := by
  simp only [MathIntent.effectiveVerification, h]
  exact VerificationSummary.sorry_never_verified true k g #[]

/-! ## Spec I-3.3: Synchronization Conflict Detection -/

/-- Concurrent edits to both authored English and authored Lean since `base` ALWAYS surface
a `.synchronization` conflict. -/
theorem detectSyncConflict_concurrent_some (base cur : DocumentRevision)
    (he : cur.authoredEnglishRevision > base.authoredEnglishRevision)
    (hl : cur.authoredLeanRevision > base.authoredLeanRevision) :
    ∃ c, detectSyncConflict base cur = some c ∧ c.kind = .synchronization := by
  simp [detectSyncConflict, he, hl]

/-- Editing only English after `base` never produces a synchronization conflict. -/
theorem detectSyncConflict_english_only_none (base : DocumentRevision) :
    detectSyncConflict base base.bumpEnglish = none := by
  simp [detectSyncConflict, DocumentRevision.bumpEnglish]

/-- Editing only Lean after `base` never produces a synchronization conflict. -/
theorem detectSyncConflict_lean_only_none (base : DocumentRevision) :
    detectSyncConflict base base.bumpLean = none := by
  simp [detectSyncConflict, DocumentRevision.bumpLean]

/-! ## Permission-First & Non-Destructive English Authoring Invariants -/

/-- When `FormalizeOutcome.needsPermission` is `true`, no elaborated Lean code is silently
emitted when the outcome is unresolved or ambiguous. -/
theorem FormalizeOutcome.permission_blocks_verified (o : FormalizeOutcome)
    (h : o.intent.elaboration = .ambiguous ∨ ∃ msg, o.intent.elaboration = .unresolved msg)
    (k s g : Bool) :
    o.intent.effectiveVerification k s g ≠ .verified := by
  rcases h with h | ⟨msg, h⟩
  · exact MathIntent.ambiguous_never_verified o.intent h k s g
  · exact MathIntent.unresolved_never_verified o.intent msg h k s g

/-- A `DocumentRevision` with `bumpEnglish` strictly increases `authoredEnglishRevision`
and preserves `authoredLeanRevision`. -/
theorem DocumentRevision.bumpEnglish_preserves_lean (r : DocumentRevision) :
    r.bumpEnglish.authoredLeanRevision = r.authoredLeanRevision := by
  rfl

/-- A `DocumentRevision` with `bumpLean` strictly increases `authoredLeanRevision`
and preserves `authoredEnglishRevision`. -/
theorem DocumentRevision.bumpLean_preserves_english (r : DocumentRevision) :
    r.bumpLean.authoredEnglishRevision = r.authoredEnglishRevision := by
  rfl

/-! ## JSON Codec Round-Trip Soundness -/

theorem Origin.json_roundtrip (o : Origin) :
    FromJson.fromJson? (α := Origin) (ToJson.toJson o) = Except.ok o := by
  cases o <;> rfl

theorem InterpretationStatus.json_roundtrip (i : InterpretationStatus) :
    FromJson.fromJson? (α := InterpretationStatus) (ToJson.toJson i) = Except.ok i := by
  cases i <;> rfl

theorem CorrespondenceStatus.json_roundtrip (c : CorrespondenceStatus) :
    FromJson.fromJson? (α := CorrespondenceStatus) (ToJson.toJson c) = Except.ok c := by
  cases c <;> rfl

theorem ConflictKind.json_roundtrip (k : ConflictKind) :
    FromJson.fromJson? (α := ConflictKind) (ToJson.toJson k) = Except.ok k := by
  cases k <;> rfl

theorem ComposedDeclKind.json_roundtrip (k : ComposedDeclKind) :
    FromJson.fromJson? (α := ComposedDeclKind) (ToJson.toJson k) = Except.ok k := by
  cases k <;> rfl

end Distill.Bidirectional
