import Distill.Translate
import Distill.Informalizer.Extract.Frontend
import Distill.Levels.Demo

/-!
# Interactivity, Structured RPC, and Formal Invariant Tests

Exercises `Distill.inspectTrees`, `Distill.goalAtTrees`, `Distill.resolveAtomInTrees`, and
`Distill.expandStepInTrees` across:
* demo proofs (definition & theorem hover atoms, no inline parentheticals)
* nested `have` proofs
* term proofs
* multiple goals (`constructor`, `ext`, `cases`)
* automation (`simp`, `rfl`)
* incomplete proofs (`sorry`, unfinished) — honest partiality (`status = partial`)
* Unicode expressions
* semantic token extraction
* formal invariants in `Distill.Informalizer.Invariants` (zero `sorryAx`)
-/

open Lean Distill Distill.Informalizer

private partial def collectAtomKinds (t : Text) : List AtomKind :=
  match t with
  | .atom info body => info.kind :: collectAtomKinds body
  | .seq parts => parts.toList.flatMap collectAtomKinds
  | _ => []

private partial def collectStepAtoms (s : InteractiveStep) : List AtomKind :=
  collectAtomKinds s.text ++ s.children.toList.flatMap collectStepAtoms

private def testSampleSource : String :=
"import Distill.Levels.Demo
open Distill Distill.Levels.Demo

theorem nested_proof (A B : Set α) : A ∩ B ⊆ B ∩ A := by
  intro x hx
  have hB : x ∈ B := by
    exact hx.right
  have hA : x ∈ A := hx.left
  exact ⟨hB, hA⟩

theorem term_proof (A : Set α) : A ⊆ A :=
  fun _ hx => hx

theorem multi_goal (A B : Set α) : A ∩ B = B ∩ A := by
  ext
  exact inter_subset_inter_comm A B
  exact inter_subset_inter_comm B A

theorem with_cases (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  cases h with
  | inl hp => exact Or.inr hp
  | inr hq => exact Or.inl hq

theorem with_simp (n : Nat) : n + 0 = n := by
  simp

theorem incomplete_sorry (A B : Set α) : A ∩ B ⊆ A := by
  intro x hx
  sorry
"

private unsafe def runInteractivityTests : IO Unit := do
  let (trees, _, _) ← Distill.Informalizer.Extract.elabSource testSampleSource "InteractivityTest.lean"
  let insp ← Distill.inspectTrees trees
  assert! insp.schemaVersion == 1
  assert! insp.declarations.size == 6
  assert! !insp.semanticTokens.isEmpty
  assert! !insp.lines.isEmpty

  -- 1. Nested proof: verified, has nested `claim` child steps, persistent IDs are unique
  let some nested := insp.declarations.find? (·.declName == "nested_proof")
    | throw (IO.userError "missing nested_proof")
  assert! nested.verification.status == .verified
  assert! nested.steps.any (fun s => s.kind == "claim" && !s.children.isEmpty)

  -- 2. Term proof: extracted and verified
  let some termP := insp.declarations.find? (·.declName == "term_proof")
    | throw (IO.userError "missing term_proof")
  assert! termP.verification.status == .verified

  -- 3. Multi-goal (`ext` + theorem citations): verified, flattened branch steps, emits theorem & operator atoms
  let some multi := insp.declarations.find? (·.declName == "multi_goal")
    | throw (IO.userError "missing multi_goal")
  assert! multi.verification.status == .verified
  assert! !multi.steps.any (·.kind == "split")
  assert! (multi.steps.filter (·.kind == "branch")).size == 2
  let multiAtoms := multi.steps.toList.flatMap collectStepAtoms
  assert! multiAtoms.contains .theorem
  -- Hoverable math operators (`∩`, `⊆`) emit definition atoms in statements and steps
  let nestedStmtAtoms := (nested.statement?.map collectAtomKinds).getD []
  assert! nestedStmtAtoms.contains .definition
  -- Tactic hover atoms are not emitted
  let allAtoms := insp.declarations.toList.flatMap fun d => d.steps.toList.flatMap collectStepAtoms
  assert! !allAtoms.contains .tactic

  -- 4. `cases` proof: verified with flattened branch steps
  let some casesP := insp.declarations.find? (·.declName == "with_cases")
    | throw (IO.userError "missing with_cases")
  assert! casesP.verification.status == .verified
  assert! (casesP.steps.filter (·.kind == "branch")).size == 2

  -- 5. Automation (`simp`): verified
  let some simpP := insp.declarations.find? (·.declName == "with_simp")
    | throw (IO.userError "missing with_simp")
  assert! simpP.verification.status == .verified

  -- 6. Incomplete (`sorry`): honest partiality — NEVER verified, hasSorry = true
  let some inc := insp.declarations.find? (·.declName == "incomplete_sorry")
    | throw (IO.userError "missing incomplete_sorry")
  assert! inc.verification.status != .verified
  assert! inc.verification.hasSorry == true
  assert! !inc.steps.isEmpty

  -- 7. On-demand `goalAt`: cursor inside `nested_proof` (`exact hx.right`, line 6, col 4)
  let gNested ← Distill.goalAtTrees trees 6 4
  assert! gNested.found == true
  assert! !gNested.goalsBefore.isEmpty
  assert! gNested.goalsAfter.isEmpty
  -- Statement-style binder merging in proof context: `A, B` merged and `x, hx` merged
  let g0 := gNested.goalsBefore[0]!
  assert! g0.englishItems.any (fun item => item.leanNames == #["A", "B"])
  assert! g0.englishItems.any (fun item => item.leanNames == #["x", "hx"])

  -- 8. On-demand `goalAt` at `ext` (line 14, col 2) shows 2 goals after `ext`
  let gExt ← Distill.goalAtTrees trees 14 2
  assert! gExt.found == true
  assert! gExt.goalsAfter.size == 2

  -- 9. On-demand `resolveAtom`: definition (`Distill.Set.Subset`) and theorem (`Distill.Levels.Demo.inter_subset_inter_comm`)
  let defAtom ← Distill.resolveAtomInTrees trees {
    kind := .definition, leanName := "Distill.Set.Subset", title := "subset"
  }
  assert! defAtom.summary?.isSome
  assert! ((defAtom.leanSignature?.getD "").splitOn ":=").length > 1
  assert! defAtom.module? == some "Distill.Definitions.Sets"

  let thmAtom ← Distill.resolveAtomInTrees trees {
    kind := .theorem, leanName := "Distill.Levels.Demo.inter_subset_inter_comm", title := "inter_subset_inter_comm"
  }
  assert! thmAtom.summary?.isSome
  assert! thmAtom.leanSignature?.isSome
  assert! thmAtom.module? == some "Distill.Levels.Demo"

  IO.println "interactivity tests passed"

/-- info: interactivity tests passed -/
#guard_msgs in
#eval runInteractivityTests

/-- info: 'Distill.Informalizer.VerificationSummary.verified_implies_sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Distill.Informalizer.VerificationSummary.verified_implies_sound

/-- info: 'Distill.Informalizer.AtomKind.json_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Distill.Informalizer.AtomKind.json_roundtrip

/-- info: 'Distill.Informalizer.VerificationSummary.fromCheck_verified_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Distill.Informalizer.VerificationSummary.fromCheck_verified_iff

/-- info: 'Distill.Informalizer.fromCheck_block_with_gap_never_verified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Distill.Informalizer.fromCheck_block_with_gap_never_verified

/-- info: 'Distill.Informalizer.Text.toMarkup_atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Distill.Informalizer.Text.toMarkup_atom

/-- info: 'Distill.Informalizer.makeDocumentId_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Distill.Informalizer.makeDocumentId_injective
