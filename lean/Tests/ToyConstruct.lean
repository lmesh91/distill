import Lean
import Distill.Core.StepRender
import Distill.English.Syntax
import Distill.English.Construct
import Distill.English.Tactics

/-!
# A construct defined outside the core

Standalone construct module proving that a brand-new proof construct with:
1. Lean→English informalization (`@[distill_step_render toy_close]`)
2. English→Lean elaboration (`@[distill_indented_section dcToyBlock]`)
3. Custom Lean-view section extraction (`@[distill_section_extract toy_section]`)
works with ONLY its own file plus a single `import` line, with zero edits to
`Document.lean`, `Extract.lean`, `Plan.lean`, or `Render.lean`.
-/

namespace Distill.Tests.ToyConstruct

open Lean Elab Tactic Distill.Core Distill.English

/-- Toy Lean tactic closing reflexive equalities. -/
macro "toy_close" : tactic => `(tactic| rfl)

/-- Lean→English informalizer for `toy_close`, registered via `@[distill_step_render]`. -/
@[distill_step_render toy_close]
def renderToyClose : StepRenderFn := fun step => do
  let some goal := step.goal? | return none
  let phrase := say "By our toy reflexivity rule, {goal}." [("goal", ← goal.phrase)]
  return some { kind := .close, phrase }

/-- Toy English indented section header `Toy block for <prop>.` -/
scoped syntax (name := dcToyBlock) &"Toy" &"block" &"for" distill_prop : distill_clause

@[distill_indented_section dcToyBlock]
def elabToyBlock : IndentedBlockElab := fun headerRef childTacs => do
  if ← syncGoalTrackingDecl then introLeadingBindersAndArrows
  let some claim := (extractHeaderClauses headerRef[0]).find? (·.isOfKind ``dcToyBlock) | throwUnsupportedSyntax
  let isGoal ← withMainContext do Meta.isDefEq (← elabDistillProp claim[3]) (← getMainTarget)
  unless isGoal do
    throwErrorAt claim "this is not what is to be shown"
  for child in childTacs do evalTactic child
  withRef headerRef (recordSectionWrapper (.custom `toy_section #["toy"]))

/-- Custom Lean-view section extractor for `toy_section`, registered via `@[distill_section_extract]`. -/
@[distill_section_extract toy_section]
def extractToySection : SectionExtractFn := fun args allLines =>
  let tag := args[0]?.getD "toy"
  let body := String.intercalate "\n" allLines
  #[s!"-- {tag}\n{body}"]

end Distill.Tests.ToyConstruct
