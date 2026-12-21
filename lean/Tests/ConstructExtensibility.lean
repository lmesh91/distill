import Lean
import Distill.English
import Distill.Definitions.Sets
import Distill.Translate
import Tests.ToyConstruct

/-!
# Construct Extensibility Test (Phase 4)

Verifies that a brand-new English proof construct (both a flat clause and an indented section
construct) can be added in an external module using ONLY `syntax` + `@[distill_clause]` /
`@[distill_indented_section]` + public combinators from `Distill.English.Tactics`, with zero
edits to any core `Distill.*` file.
-/

namespace Distill.Tests.ConstructExtensibility

open Lean Elab Tactic Command Distill Distill.English Distill.Set

-- 1. External flat clause construct: `We observe that <prop> [<reason>]`
syntax (name := dcObserve) "We" "observe" "that" distill_prop (distill_reason)? : distill_clause

@[distill_clause dcObserve]
def elabDcObserve : ClauseElab := fun c prefixReason => do
  let trailReason ← resolveReasonOpt c[4]
  let effReason := match trailReason with | .none => prefixReason | r => r
  elabForwardStep #[] c[3] effReason (allowPostClose := true)

-- 2. External indented section construct: `Subclaim: <prop>.` followed by indented child steps
syntax (name := dcSubclaim) "We" "verify" "that" distill_prop : distill_clause

@[distill_indented_section dcSubclaim]
def elabDcSubclaim : IndentedBlockElab := fun headerSent childTacs => do
  let some c := (extractHeaderClauses headerSent[0]).find? (·.isOfKind ``dcSubclaim) | return ()
  elabIndentedSection headerSent c[3] childTacs

-- 3. Prove a theorem using BOTH external constructs (no edits to Distill core!)
open Distill.Set in
distill theorem construct extensibility demo
  Let A, B, and C be sets.
  Suppose that C ⊆ A and C ⊆ B.
  Then C ⊆ A ∩ B.
proof
  Let x ∈ C.
  We verify that x ∈ A.
    We observe that x ∈ A by the definition of subset.
  We observe that x ∈ B by the definition of subset.
  Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection.

#eval show CommandElabM Unit from do
  let env ← getEnv
  let some ci := env.find? `Distill.Tests.ConstructExtensibility.construct_extensibility_demo
    | throwError "[Phase 4] construct_extensibility_demo not found in environment"
  if ci.value?.map (·.hasSorry) == some true then
    throwError "[Phase 4] construct_extensibility_demo contains sorry!"

  -- 4. Follow-up Item 3: Toy construct Lean→English informalization + custom section extract
  let toyLeanSrc := String.intercalate "\n" [
    "open Distill Distill.Tests.ToyConstruct",
    "theorem toy_lean_demo (n : Nat) : n = n := by",
    "  toy_close"
  ]
  let inputCtx := Parser.mkInputContext toyLeanSrc "toy_lean_demo.lean"
  let cs := { Command.mkState env {} {} with infoState := { enabled := true } }
  let st ← liftIO <| Elab.IO.processCommands inputCtx {} cs
  if st.commandState.messages.hasErrors then
    let errs ← liftIO <| st.commandState.messages.toList.filter (·.severity == .error) |>.mapM (·.toString)
    throwError s!"[Item 3] toy_lean_demo failed: {errs}"
  let insp ← liftIO <| Distill.inspectTreesWithMessages
    st.commandState.infoState.trees.toArray st.commandState.messages
  let some dToy := insp.declarations.find? (·.declName == "toy_lean_demo")
    | throwError "[Item 3] missing toy_lean_demo"
  let engToy := dToy.fullEnglish?.getD ""
  if (engToy.splitOn "By our toy reflexivity rule, n = n.").length <= 1 then
    throwError s!"[Item 3] Toy construct Lean→English informalization failed:\n{engToy}"
  if dToy.steps[0]?.map (·.kind) != some .close then
    throwError s!"[Item 3] Toy construct kind mismatch: {repr (dToy.steps[0]?.map (·.kind))}"

  let toyEngSrc := String.intercalate "\n" [
    "open Distill Distill.English Distill.Tests.ToyConstruct",
    "distill theorem toy_eng_demo",
    "  Let n : Nat.",
    "  Then n = n.",
    "proof",
    "  Toy block for n = n.",
    "    We are done."
  ]
  let inputCtx2 := Parser.mkInputContext toyEngSrc "toy_eng_demo.lean"
  let cs2 := { Command.mkState env {} {} with infoState := { enabled := true } }
  let st2 ← liftIO <| Elab.IO.processCommands inputCtx2 {} cs2
  if st2.commandState.messages.hasErrors then
    let errs ← liftIO <| st2.commandState.messages.toList.filter (·.severity == .error) |>.mapM (·.toString)
    throwError s!"[Item 3] toy_eng_demo failed: {errs}"
  let insp2 ← liftIO <| Distill.inspectTreesWithMessages
    st2.commandState.infoState.trees.toArray st2.commandState.messages
  let some dToy2 := insp2.declarations.find? (·.declName == "toy_eng_demo")
    | throwError "[Item 3] missing toy_eng_demo"
  let leanSrc2 := (dToy2.steps[0]?.bind (·.leanSource?)).getD ""
  if (leanSrc2.splitOn "-- toy\nrfl").length <= 1 then
    throwError s!"[Item 3] Toy construct custom section extract failed: {repr leanSrc2}"

  IO.println "PHASE 4 CONSTRUCT EXTENSIBILITY TEST PASSED!"

end Distill.Tests.ConstructExtensibility
