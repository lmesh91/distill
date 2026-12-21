import Lean
import Distill.English
import Distill.Definitions.Sets
import Distill.Translate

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
  IO.println "PHASE 4 CONSTRUCT EXTENSIBILITY TEST PASSED!"

end Distill.Tests.ConstructExtensibility
