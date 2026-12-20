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

private def lineConcludesProp (line prop : String) : Bool :=
  let t := line.trimAscii.toString
  if t.startsWith "Observe that " then false
  else
  (t.splitOn s!"we have that {prop}.").length > 1 ||
  (t.splitOn s!"we have that {prop} by ").length > 1 ||
  (t.splitOn s!"we have that {prop} since ").length > 1 ||
  t.endsWith s!", {prop}." ||
  (t.splitOn s!", {prop} by ").length > 1 ||
  (t.splitOn s!", {prop} since ").length > 1

mutual
private partial def collectEngSteps (indent : String) (st : InteractiveStep) : List String :=
  if st.origin == "generated" then []
  else
    let self := match st.englishSource? with
      | some s => (s.splitOn "\n").map fun line => s!"{indent}{line}"
      | none => []
    let inlinedHave := st.kind == "have" && (st.englishSource?.getD "").startsWith "Observe that " && ((st.englishSource?.getD "").splitOn " : ").length > 1
    if inlinedHave then self
    else if st.kind == "have" && !st.children.isEmpty then
      let kids := collectEngStepList indent st.children.toList
      let hasScopedIntro := kids.any fun l =>
        let t := l.trimAscii.toString
        t.startsWith "Let " || t.startsWith "Suppose "
      let hasGap := st.children.any fun c => c.kind == "gap" || c.admitted
      if hasGap then self ++ kids
      else if !kids.isEmpty && !hasScopedIntro then kids else self
    else
      let childIndent := if st.kind == "branch" then indent else indent ++ "  "
      let kids := collectEngStepList childIndent st.children.toList
      self ++ kids

private partial def collectEngStepList (indent : String) (steps : List InteractiveStep) : List String :=
  let rawLines : List String := steps.flatMap (collectEngSteps indent)
  match rawLines.reverse with
  | last :: prev :: restRev =>
    let lt := last.trimAscii.toString
    if lt.startsWith "Therefore, " && lt.endsWith "." then
      let prop := ((lt.drop 11).dropEnd 1).toString
      if !prop.isEmpty && lineConcludesProp prev prop then
        (prev :: restRev).reverse
      else rawLines
    else rawLines
  | _ => rawLines
end

/-- Informalize a single `ExtractedDecl` into `(InteractiveDecl, Array LineTranslation, canonicalEnglishSource)`. -/
private partial def markAdmittedStep (declHasSorry : Bool) (st : InteractiveStep) : InteractiveStep :=
  let kids := st.children.map (markAdmittedStep declHasSorry)
  let ls := st.leanSource?.getD ""
  let isAdm := st.kind == "gap" || kids.any (·.admitted) ||
    (declHasSorry && ((ls.splitOn "sorry -- admitted").length > 1 || (ls.splitOn ":= by sorry").length > 1))
  { st with children := kids, admitted := isAdm }

private partial def hasAnyAdmittedStep (arr : Array InteractiveStep) : Bool :=
  arr.any fun st => st.admitted || hasAnyAdmittedStep st.children

def informalizeDecl (d : ExtractedDecl) (hasErrors : Bool := false)
    (extraNotations : Array NotationEntry := #[]) :
    IO (InteractiveDecl × Array LineTranslation × String) := do
  let attached :=
    Id.run do
      let mut out := d.attachedNotations
      for n in extraNotations do
        if !out.any (fun e => e.symbol == n.symbol && e.latex == n.latex) then
          out := out.push n
      return out
  let isNonProof := d.role == "definition" || d.role == "structure" || d.role == "inductive" || d.role == "axiom" || d.role == "opaque"
  if isNonProof then
    let (stmtUi, engSource, leanSource) ←
      try d.ctx.runMetaM {} (renderNonProofDecl d.declName d.role d.declType d.title? attached d.leanText? d.declBodyText? d.ctx.currNamespace)
      catch _ => pure (#[.text (toString d.declName)], s!"distill def {d.declName}", d.leanText?.getD s!"def {d.declName}")
    let verification := VerificationSummary.fromCheck
      (stmtOk := !hasErrors)
      (proofOk := !hasErrors)
      (hasSorry := d.hasSorry)
      (hasGaps := false)
      (hasDisallowedAxiom := !d.disallowedAxioms.isEmpty)
      (disallowedAxioms := d.disallowedAxioms)
    let decl : InteractiveDecl := {
      id := makeDocumentId (toString d.declName) []
      declName := toString d.declName
      title? := d.title?
      role := d.role
      span := d.span
      headerSpan? := d.headerSpan?
      bodySpan? := none
      headerOrigin := d.headerOrigin
      isTermProof := true
      statement? := some stmtUi
      englishHeader? := some engSource
      leanHeader? := some leanSource
      attachedNotations := attached
      verification
      steps := #[]
    }
    let lines : Array LineTranslation := #[{ line := d.span.startLine, english := stmtUi }]
    return (decl, lines, engSource)
  else
    let (stmtUi, engHeader) ←
      try d.ctx.runMetaM {} (renderStatement d.declName d.declType d.role)
      catch _ => pure (#[.text (toString d.declName)], s!"distill {d.role} {d.declName}")
    let leanHeader ←
      try d.ctx.runMetaM {} (renderLeanHeader d.declName d.declType d.title? d.role d.ctx.currNamespace)
      catch _ => pure s!"{d.role} {d.declName} := by"
    let planned ← planDecl d
    let mut rawSteps : Array InteractiveStep := #[]
    let mut seenBr := false
    for ps in planned do
      let isBr := match ps.action with | .branchContainer _ => true | _ => false
      rawSteps := rawSteps.push (← renderPlannedStep d.declName d.ctx ps [] (isFirstBranch := isBr && !seenBr))
      if isBr then seenBr := true
    let steps := rawSteps.map (markAdmittedStep d.hasSorry)
    let anyAdmitted := hasAnyAdmittedStep steps
    let verification := VerificationSummary.fromCheck
      (stmtOk := !hasErrors)
      (proofOk := !hasErrors)
      (hasSorry := d.hasSorry || anyAdmitted)
      (hasGaps := d.hasOpenGoals || d.hasCitationWarning)
      (hasDisallowedAxiom := !d.disallowedAxioms.isEmpty)
      (disallowedAxioms := d.disallowedAxioms)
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
      attachedNotations := attached
      verification
      steps
    }
    let mut lines : Array LineTranslation := #[]
    lines := lines.push { line := d.span.startLine, english := stmtUi }
    for s in steps do
      if let some sp := s.leanSpans[0]? then
        lines := lines.push { line := sp.startLine, english := s.text }
    let engStepLines := collectEngStepList "  " steps.toList
    let fullEnglish := s!"{engHeader}\nproof\n" ++ String.intercalate "\n" engStepLines
    return (decl, lines, fullEnglish)

/-- Informalize all declarations in a command `InfoTree`. -/
def informalizeTree (tree : InfoTree) (hasErrors : Bool := false) :
    IO (Array (InteractiveDecl × Array LineTranslation × String)) := do
  let decls ← extractTree tree
  decls.mapM (informalizeDecl · (hasErrors := hasErrors))

end Distill.Informalize
