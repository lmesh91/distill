import Lean
import Distill.Translate
import Distill.English
import Distill.Core.Invariants
import Distill.Definitions.Sets

/-!
# Bidirectional RPC & Invariants Test Suite

Verifies:
1. `Distill.inspectTrees` (schemaVersion 2, declarations, steps, `anchorHash`, `sourceMode`,
   `semanticTokens`, `lines`)
2. `Distill.goalAtTrees` (before/after Lean + English goal states)
3. `Distill.resolveAtomInTrees` (full `def` body on definition hover)
4. `Distill.convertStepInTrees` (per-step Lean → English conversion)
5. Kernel-checked axioms of `Distill.Core.Invariants` (0 `sorryAx`)
-/

namespace Distill.Tests.RpcSuite

open Lean Elab Distill Distill.Core

private def sampleLean : String :=
  "import Distill.Definitions.Sets\n" ++
  "open Distill\n\n" ++
  "theorem sample_subset_inter {A B C : Set α} (hCA : C ⊆ A) (hCB : C ⊆ B) : C ⊆ A ∩ B := by\n" ++
  "  intro x hx\n" ++
  "  have ha : x ∈ A := hCA x hx\n" ++
  "  have hb : x ∈ B := hCB x hx\n" ++
  "  exact ⟨ha, hb⟩\n\n" ++
  "theorem sample_union_comm {A B : Set α} : A ∪ B = B ∪ A := by\n" ++
  "  apply Set.ext\n" ++
  "  · intro x h\n" ++
  "    cases h with\n" ++
  "    | inl ha => right; exact ha\n" ++
  "    | inr hb => left; exact hb\n" ++
  "  · intro x h\n" ++
  "    cases h with\n" ++
  "    | inl hb => right; exact hb\n" ++
  "    | inr ha => left; exact ha\n"

#eval show IO Unit from do
  unsafe enableInitializersExecution
  initSearchPath (← findSysroot) [".lake/build/lib/lean"]
  let inputCtx := Parser.mkInputContext sampleLean "SampleRpc.lean"
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header {} messages inputCtx
  let cmdState := Lean.Elab.Command.mkState env messages {}
  let cmdState := { cmdState with infoState.enabled := true }
  let s ← Lean.Elab.IO.processCommands inputCtx parserState cmdState
  if s.commandState.messages.hasErrors then
    throw <| IO.userError "sampleLean failed to elaborate!"
  let trees := s.commandState.infoState.trees.toArray

  -- 1. Distill.inspectTrees
  let insp ← inspectTrees trees
  if insp.schemaVersion != 2 then
    throw <| IO.userError s!"expected schemaVersion 2, got {insp.schemaVersion}"
  let some decl := insp.declarations.find? (·.declName == "sample_subset_inter")
    | throw <| IO.userError "sample_subset_inter missing from inspectTrees"
  if decl.verification.status != .verified then
    throw <| IO.userError s!"expected verified status, got {repr decl.verification.status}"
  if decl.steps.size != 4 then
    throw <| IO.userError s!"expected 4 steps, got {decl.steps.size}"
  if insp.semanticTokens.isEmpty then
    throw <| IO.userError "expected non-empty semanticTokens"

  -- 2. Distill.goalAtTrees (line 4 is `intro x hx`, 0-based)
  let ga ← goalAtTrees trees 4 2
  if !ga.found || ga.goalsBefore.isEmpty || ga.goalsAfter.isEmpty then
    throw <| IO.userError "goalAtTrees failed to return before/after goals"
  -- Verify English proof context merges `A, B, C : Set α` and hides implicit `α : Type` & `x : α`
  let afterItems := ga.goalsAfter[0]!.englishItems
  let mergedSets := afterItems.any (fun it => it.leanNames.size == 3 && !it.isProp)
  let leaksSort := afterItems.any (fun it => it.leanNames.contains "α")
  let leaksBareElem := afterItems.any (fun it => !it.isProp && it.leanNames.contains "x")
  if !mergedSets || leaksSort || leaksBareElem then
    throw <| IO.userError s!"English context regression: mergedSets={mergedSets}, leaksSort={leaksSort}, leaksBareElem={leaksBareElem}, items={repr afterItems}"

  -- 3. Distill.resolveAtomInTrees (verify full `def` body on `Distill.Set.Subset`)
  let atom ← resolveAtomInTrees trees { kind := .definition, leanName := "Distill.Set.Subset", title := "subset" }
  let sig := atom.leanSignature?.getD ""
  if (sig.splitOn ":=").length < 2 then
    throw <| IO.userError s!"expected full def body (`:=`) in hover signature, got: {sig}"

  -- 4. Distill.convertStepInTrees (Lean -> English for step 0: `intro x hx`)
  let step0 := decl.steps[0]!
  let conv ← convertStepInTrees trees { decl := decl.declName, stepId := step0.id, targetMode := "english" }
  if !conv.ok || conv.replacement?.getD "" != "Let x ∈ C." then
    throw <| IO.userError s!"unexpected convertStep result: {repr conv}"

  -- 4b. Hierarchical branch children & Distill.expandStepInTrees
  let some udecl := insp.declarations.find? (·.declName == "sample_union_comm")
    | throw <| IO.userError "sample_union_comm missing from inspectTrees"
  let branchSteps := udecl.steps.filter (fun s => s.kind == .branch && s.hasExpansion && !s.children.isEmpty)
  if branchSteps.size != 2 then
    throw <| IO.userError s!"expected 2 expandable branch steps in sample_union_comm, got {branchSteps.size}"
  let expanded ← expandStepInTrees trees { decl := udecl.declName, stepId := branchSteps[0]!.id }
  if expanded.isEmpty then
    throw <| IO.userError "expandStepInTrees returned empty children for branch step"

  IO.println "RPC SUITE PASSED: inspect (v2), goalAt, resolveAtom (full def body), expandStep (hierarchical), and convertStep verified!"

-- 5. Verify formal invariants have 0 sorryAx
#eval show MetaM Unit from do
  for nm in [``VerificationSummary.fromCheck_verified_iff,
             ``VerificationSummary.fromCheck_sorry_not_verified,
             ``VerificationSummary.fromCheck_gaps_not_verified,
             ``makeDocumentId_decl_ne_step,
             ``computeAnchorHash_nonempty] do
    let axs ← Lean.collectAxioms nm
    if axs.contains ``sorryAx then
      throwError "Invariant {nm} depends on sorryAx!"

-- Item 5: syntax-guide-examples must elaborate with 0 errors and 0 warnings
open Lean Elab Command Frontend in
#eval show CommandElabM Unit from do
  let hasSub (haystack needle : String) : Bool := (haystack.splitOn needle).length > 1
  let guideSrc := String.intercalate "\n" [
    "open Distill Distill.Set Distill.English",
    "distill theorem guide_inter_comm",
    "  Let A and B be sets.",
    "  Then A ∩ B = B ∩ A.",
    "proof",
    "  We show both inclusions.",
    "  (⇒) Let x ∈ A ∩ B. Clearly, x ∈ A and x ∈ B, whence x ∈ B ∩ A (by the definition of intersection).",
    "  Conversely, let x ∈ B ∩ A. Immediately, x ∈ B and x ∈ A, which means x ∈ A ∩ B.",
    "distill theorem guide_inter_symm",
    "  Let A and B be sets.",
    "  Then A ∩ B = B ∩ A.",
    "proof",
    "  Observe that for any sets X and Y, X ∩ Y ⊆ Y ∩ X : let x ∈ X ∩ Y; then x ∈ X and x ∈ Y, so x ∈ Y ∩ X.",
    "  Applying this inclusion to (A, B) gives A ∩ B ⊆ B ∩ A.",
    "  Applying this inclusion to (B, A) gives B ∩ A ⊆ A ∩ B.",
    "  By extensionality, A ∩ B = B ∩ A.",
    "distill inductive guide_peano where",
    "  | zero : guide_peano",
    "  | succ : guide_peano → guide_peano",
    "distill def guide_peano_id (a : guide_peano) : guide_peano → guide_peano := fun _ => a",
    "theorem guide_subset_inter {α : Type} (A B : Set α) : A ∩ B ⊆ B ∩ A := by",
    "  intro x hx",
    "  have hA : x ∈ A := hx.left",
    "  have hB : x ∈ B := hx.right",
    "  exact ⟨hB, hA⟩"
  ]
  let env ← getEnv
  let inputCtx := Lean.Parser.mkInputContext guideSrc "syntax_guide_examples.lean"
  let cs := { Command.mkState env {} {} with infoState := { enabled := true } }
  let s ← liftM <| IO.processCommands inputCtx {} cs
  let guideErrs ← s.commandState.messages.toList.filter (·.severity == .error) |>.mapM (·.toString)
  let guideWarns ← s.commandState.messages.toList.filter (·.severity == .warning) |>.mapM (·.toString)
  if !guideErrs.isEmpty || !guideWarns.isEmpty then
    throwError s!"FAIL Item 5: syntax-guide-examples had {guideErrs.length} errors and {guideWarns.length} warnings: errs={guideErrs} warns={guideWarns}"
  let insp ← liftM <| Distill.inspectTreesWithMessages s.commandState.infoState.trees.toArray s.commandState.messages
  if !insp.mathSpans.any (fun sp => sp.raw == "guide_peano → guide_peano" && hasSub sp.latex "\\to" && !hasSub sp.latex "\\Rightarrow") then
    throwError s!"FAIL Item 5: guide_peano → guide_peano did not render with \\to"
  IO.println "GUIDE EXAMPLES SUITE PASSED: 0 errors, 0 warnings, type-directed arrows verified!"

  -- Phase 7: Per-declaration error status via inspectTreesWithMessages (product inspect path)
  let mixedSrc := String.intercalate "\n" [
    "open Distill",
    "theorem p7_ok {α : Type} (A : Set α) : A ⊆ A := by",
    "  intro x hx",
    "  exact hx",
    "theorem p7_bad {α : Type} (A B : Set α) : A ⊆ B := by",
    "  intro x hx",
    "  exact hx"
  ]
  let mCtx := Lean.Parser.mkInputContext mixedSrc "p7_per_decl_status.lean"
  let mCs := { Command.mkState env {} {} with infoState := { enabled := true } }
  let ms ← liftM <| IO.processCommands mCtx {} mCs
  let mInsp ← liftM <| Distill.inspectTreesWithMessages ms.commandState.infoState.trees.toArray ms.commandState.messages
  let some dOk := mInsp.declarations.find? (·.declName == "p7_ok")
    | throwError "FAIL Phase 7: missing p7_ok"
  let some dBad := mInsp.declarations.find? (·.declName == "p7_bad")
    | throwError "FAIL Phase 7: missing p7_bad"
  if dOk.verification.status != .verified then
    throwError s!"FAIL Phase 7: p7_ok should be verified, got {repr dOk.verification.status}"
  if dBad.verification.status != .error then
    throwError s!"FAIL Phase 7: p7_bad should be error, got {repr dBad.verification.status}"
  if dOk.fullEnglish?.isNone then
    throwError "FAIL Phase 7: p7_ok missing fullEnglish?"
  IO.println "PHASE 7 PER-DECL STATUS TEST PASSED: p7_ok=verified, p7_bad=error via inspectTreesWithMessages!"

end Distill.Tests.RpcSuite

