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

private def isInlinedHaveStep (ps : PlannedStep) (st : InteractiveStep) : Bool :=
  match ps.action with
  | .derive .. =>
    !st.children.isEmpty && st.children.all fun c =>
      c.kind != "opaque" && c.kind != "gap" && c.kind != "step" && (c.children.filter (·.origin != "generated")).isEmpty && c.englishSource?.isSome
  | _ => false

private def exprsEquivalent (lastPs : PlannedStep) (p q : Expr) : IO Bool := do
  if p.consumeMData == q.consumeMData then return true
  match lastPs.primaryStep? with
  | some st =>
    match st.goalsBefore.head? with
    | some g =>
      let ci : ContextInfo := { st.ctx with mctx := st.mctxBefore }
      let lctx := (st.mctxBefore.findDecl? g).map (·.lctx) |>.getD {}
      try ci.runMetaM lctx (isDefEq p q) catch _ => pure false
    | none => pure false
  | none => pure false

private def isDuplicateTrailingConclude (prevPs lastPs : PlannedStep) (prevSt : InteractiveStep) : IO Bool := do
  if !lastPs.isTrivialConclude || isInlinedHaveStep prevPs prevSt then return false
  match prevPs.concludes?, lastPs.concludes? with
  | some p, some q => exprsEquivalent lastPs p q
  | _, _ => return false

private def formatStepLines (indent : String) (st : InteractiveStep) : List String :=
  match st.englishSource? with
  | none => []
  | some s =>
    match s.splitOn "\n" with
    | [] => []
    | first :: rest =>
      if st.sourceMode == .english then
        s!"{indent}{first}" :: rest.map fun line =>
          if line.startsWith indent then line else s!"{indent}{line}"
      else
        (first :: rest).map fun line => s!"{indent}{line}"

mutual
private partial def collectEngSteps (indent : String) (ps : PlannedStep) (st : InteractiveStep) (includeGen : Bool := false) : IO (List String) := do
  if st.origin == "generated" && !includeGen then return []
  let self := formatStepLines indent st
  if st.kind == "goal" && !st.children.isEmpty then
    let hasAuthoredKids := st.children.any (·.origin != "generated")
    let kids ← collectEngStepPairs (indent ++ "  ") (ps.children.toList.zip st.children.toList) (!hasAuthoredKids)
    return self ++ kids
  else if isInlinedHaveStep ps st then return self
  else if st.kind == "have" && !st.children.isEmpty then
    let kids ← collectEngStepPairs indent (ps.children.toList.zip st.children.toList) includeGen
    let hasScopedIntro := ps.children.any fun c => match c.action with | .introduce _ => true | _ => false
    let hasGap := st.children.any fun c => c.kind == "gap" || c.admitted
    if hasGap then return self ++ kids
    else if !kids.isEmpty && !hasScopedIntro then return kids else return self
  else
    let childIndent := if st.kind == "branch" && self.isEmpty then indent else indent ++ "  "
    let kids ← collectEngStepPairs childIndent (ps.children.toList.zip st.children.toList) includeGen
    return self ++ kids

private partial def collectEngStepPairs (indent : String) (pairs : List (PlannedStep × InteractiveStep)) (includeGen : Bool := false) : IO (List String) := do
  let pruned ← match pairs.reverse with
    | (lastPs, _) :: (prevPs, prevSt) :: restRev =>
      if ← isDuplicateTrailingConclude prevPs lastPs prevSt then pure ((prevPs, prevSt) :: restRev).reverse
      else pure pairs
    | _ => pure pairs
  let mut out : List String := []
  for (ps, st) in pruned do
    out := out ++ (← collectEngSteps indent ps st includeGen)
  return out
end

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
      let isBr := match ps.action with | .branchContainer _ _ => true | _ => false
      rawSteps := rawSteps.push (← renderPlannedStep d.declName d.ctx ps [] (isFirstBranch := isBr && !seenBr))
      if isBr then seenBr := true
    let steps := rawSteps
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
    let engStepLines ← collectEngStepPairs "  " (planned.toList.zip steps.toList)
    let fullEnglish := s!"{engHeader}\nproof\n" ++ String.intercalate "\n" engStepLines
    return (decl, lines, fullEnglish)

/-- Informalize all declarations in a command `InfoTree`. -/
def informalizeTree (tree : InfoTree) (hasErrors : Bool := false) :
    IO (Array (InteractiveDecl × Array LineTranslation × String)) := do
  let decls ← extractTree tree
  decls.mapM (informalizeDecl · (hasErrors := hasErrors))

end Distill.Informalize
