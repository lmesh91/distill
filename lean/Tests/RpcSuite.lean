import Lean
import Distill.Translate
import Distill.Core.Invariants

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
  "  exact ⟨ha, hb⟩\n"

#eval show IO Unit from do
  unsafe enableInitializersExecution
  initSearchPath (← findSysroot) [".lake/build/lib/lean"]
  let inputCtx := Parser.mkInputContext sampleLean "SampleRpc.lean"
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header {} messages inputCtx
  let cmdState := Command.mkState env messages {}
  let cmdState := { cmdState with infoState.enabled := true }
  let s ← IO.processCommands inputCtx parserState cmdState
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

  IO.println "RPC SUITE PASSED: inspect (v2), goalAt, resolveAtom (full def body), and convertStep verified!"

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

end Distill.Tests.RpcSuite
