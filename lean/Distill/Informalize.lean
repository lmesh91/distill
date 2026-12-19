import Lean
import Distill.Core.Registry
import Distill.Core.Document
import Distill.Core.Invariants
import Distill.Informalize.Extract
import Distill.Informalize.Plan
import Distill.Informalize.Render

/-!
# Distill.Informalize

Unified informalization pipeline turning Lean `InfoTree`s (authored in Lean, `Distill.English`,
or mixed) into `InteractiveDecl`s, `LineTranslation`s, and canonical formalizable `Distill.English`
source for semantic round-trip verification and per-step bidirectional conversion.
-/

namespace Distill.Informalize

open Lean Meta Elab Distill.Core

/-- Informalize a single `ExtractedDecl` into `(InteractiveDecl, Array LineTranslation, canonicalEnglishSource)`. -/
def informalizeDecl (d : ExtractedDecl) (hasErrors : Bool := false) :
    IO (InteractiveDecl × Array LineTranslation × String) := do
  let (stmtUi, engHeader) ←
    try d.ctx.runMetaM {} (renderStatement d.declName d.declType)
    catch _ => pure (#[.text (toString d.declName)], s!"distill theorem {d.declName}")
  let leanHeader ←
    try d.ctx.runMetaM {} (renderLeanHeader d.declName d.declType d.title?)
    catch _ => pure s!"theorem {d.declName} := by"
  let planned ← planDecl d
  let steps ← planned.mapM (renderPlannedStep d.declName d.ctx)
  let verification := VerificationSummary.fromCheck
    (stmtOk := !hasErrors)
    (proofOk := !hasErrors)
    (hasSorry := d.hasSorry)
    (hasGaps := d.hasOpenGoals)
  let decl : InteractiveDecl := {
    id := makeDocumentId (toString d.declName) []
    declName := toString d.declName
    title? := d.title?
    role := d.role
    span := d.span
    headerSpan? := d.headerSpan?
    bodySpan? := d.bodySpan?
    headerOrigin := d.headerOrigin
    isTermProof := d.isTermProof
    statement? := some stmtUi
    englishHeader? := some engHeader
    leanHeader? := some leanHeader
    verification
    steps
  }
  let mut lines : Array LineTranslation := #[]
  lines := lines.push { line := d.span.startLine, english := stmtUi }
  for s in steps do
    if let some sp := s.leanSpans[0]? then
      lines := lines.push { line := sp.startLine, english := s.text }
  let engStepLines := steps.filterMap (·.englishSource?) |>.map (fun s => s!"  {s}")
  let fullEnglish := s!"{engHeader}\nproof\n" ++ String.intercalate "\n" engStepLines.toList
  return (decl, lines, fullEnglish)

/-- Informalize all declarations in a command `InfoTree`. -/
def informalizeTree (tree : InfoTree) (hasErrors : Bool := false) :
    IO (Array (InteractiveDecl × Array LineTranslation × String)) := do
  let decls ← extractTree tree
  decls.mapM (informalizeDecl · (hasErrors := hasErrors))

end Distill.Informalize
