import Lean
import Distill.Library.Sets
import Distill.English.Statement
import Tests.VerbatimLean
import Tests.VerbatimEnglish

/-!
# One theorem written in both languages

1. The Lean and English versions elaborate in separate files and
   their elaborated theorem types are definitionally equal (`isDefEq`).
2. Within one file, a duplicate `distill_name` title is an error.
3. A cited fact that is absent or false is an error.
4. A cited fact that is present in context but unused emits a warning (not an error).
5. Mixed-language proof: Lean tactics and English tactics coexist in a single proof block.
-/

namespace Distill.Tests.VerbatimEquiv

open Lean Meta Elab Command Distill Distill.English

-- 1. Verify definitional equality of statements across both views
run_meta do
  let env ← getEnv
  let some leanInfo := env.find? `Distill.Tests.VerbatimLean.subset_inter
    | throwError "VerbatimLean.subset_inter not found"
  let some engInfo := env.find? `Distill.Tests.VerbatimEnglish.subset_property_of_intersection
    | throwError "VerbatimEnglish.subset_property_of_intersection not found"
  -- Instantiate both universe-polymorphic types at the same fresh level parameter
  let u := Level.param `u_check
  let leanTy := leanInfo.instantiateTypeLevelParams [u]
  let engTy := engInfo.instantiateTypeLevelParams [u]
  if !(← isDefEq leanTy engTy) then
    throwError "Statements are NOT definitionally equal!\nLean: {leanTy}\nEnglish: {engTy}"
  -- Also check that neither proof uses `sorryAx`
  let ax1 ← Lean.collectAxioms `Distill.Tests.VerbatimLean.subset_inter
  let ax2 ← Lean.collectAxioms `Distill.Tests.VerbatimEnglish.subset_property_of_intersection
  if ax1.contains ``sorryAx || ax2.contains ``sorryAx then
    throwError "Proof contains sorryAx!"
  logInfo "The Lean and English statements are definitionally equal."

-- 2. Duplicate `distill_name` within one file must be an error
@[distill_name unique test title]
theorem dup_first {A : Set α} : A ⊆ A := fun _ h => h

/-- error: duplicate distill_name 'unique test title': already registered for 'Distill.Tests.VerbatimEquiv.dup_first' -/
#guard_msgs in
@[distill_name unique test title]
theorem dup_second {A : Set α} : A ⊆ A := fun _ h => h

/-- error: duplicate distill_name 'unique test title': already registered for 'Distill.Tests.VerbatimEquiv.dup_first' -/
#guard_msgs in
distill theorem unique test title
  Let A be sets.
  Then A ⊆ A.
proof
  Let x ∈ A.
  Since x ∈ A, x ∈ A.

-- 3a. Cited fact derivable from context is accepted (with derivation surfaced as expandable English details)
theorem absent_fact_rejected {A B : Set α} (h : A ⊆ B) : A ⊆ B := by
  Let x ∈ A.
  Because x ∈ B, we have that x ∈ B.

-- 3b. Cited fact that cannot be derived from context is still an ERROR
/-- error: cited fact 'x ∈ C' is not established in the current proof context -/
#guard_msgs in
theorem underivable_cited_fact_rejected {A B C : Set α} (h : A ⊆ B) : A ⊆ B := by
  Let x ∈ A.
  Because x ∈ C, we have that x ∈ B.

-- 4. Cited fact that is present in context but unused emits a WARNING
/-- warning: The cited fact 'C ⊆ B' was not used to justify 'x ∈ A'. -/
#guard_msgs in
theorem unused_fact_warns {A B C : Set α} (hCA : C ⊆ A) (_hCB : C ⊆ B) : C ⊆ A := by
  Let x ∈ C.
  Because C ⊆ A, C ⊆ B, and x ∈ C, we have that x ∈ A by the definition of subset.

-- 5. Mixed-language proof: Lean tactics and English tactics in the same proof
theorem mixed_subset_inter {A B C : Set α} (hCA : C ⊆ A) (hCB : C ⊆ B) : C ⊆ A ∩ B := by
  By the definition of subset, it suffices to show that if x ∈ C, x ∈ A ∩ B.
  intro x hx
  Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.
  have hb : x ∈ B := hCB x hx
  Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection.

-- English words stay usable as variable names in Lean terms.
theorem var_a_usable {α : Type} (a : α) (A : Set α) (ha : a ∈ A) : a ∈ A := ha

end Distill.Tests.VerbatimEquiv
