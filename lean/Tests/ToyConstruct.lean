import Lean
import Distill.Core.Document
import Distill.English.Syntax
import Distill.English.Construct
import Distill.English.Tactics

/-!
# Toy Construct Module (Follow-up Item 3 Extensibility Test)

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
def renderToyClose : StepRenderFn := fun inp =>
  if !inp.isTerm && !inp.beforeTarget.isEmpty then
    let txt := s!"By our toy reflexivity rule, {inp.beforeTarget}."
    some {
      kind := .close
      english := txt
      ui := #[.text "By our toy reflexivity rule, ", .math inp.beforeTarget, .text "."]
    }
  else none

/-- Toy English indented section header `Toy block for <prop>.` -/
scoped syntax (name := dcToyBlock) &"Toy" &"block" &"for" distill_prop : distill_clause

@[distill_indented_section dcToyBlock]
def elabToyBlock : IndentedBlockElab := fun headerRef childTacs => do
  if ← syncGoalTrackingDecl then introLeadingBindersAndArrows
  for child in childTacs do evalTactic child
  withRef headerRef (recordSectionWrapper (.custom `toy_section #["toy"]))

/-- Custom Lean-view section extractor for `toy_section`, registered via `@[distill_section_extract]`. -/
@[distill_section_extract toy_section]
def extractToySection : SectionExtractFn := fun args allLines =>
  let tag := args[0]?.getD "toy"
  let body := String.intercalate "\n" allLines
  #[s!"-- {tag}\n{body}"]

end Distill.Tests.ToyConstruct
