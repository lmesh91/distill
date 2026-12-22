import Lean
import Distill.Core.Registry
import Distill.Core.Document
import Distill.Core.Invariants
import Distill.Informalize.Extract
import Distill.Informalize.Reasons
import Distill.Informalize.Plan
import Distill.Informalize.TraceOmega
import Distill.Informalize.Render

/-!
# Distill.Informalize

Unified informalization pipeline turning Lean `InfoTree`s (authored in Lean, `Distill.English`,
or mixed) into `InteractiveDecl`s, `LineTranslation`s, and canonical formalizable `Distill.English`
source for semantic round-trip verification and per-step bidirectional conversion.
-/

namespace Distill.Informalize

open Lean Meta Elab Distill.Core

/-- True when a `have` / derived-fact step's children are all simple non-opaque, non-gap steps
that can be elided in favor of the parent's single-line English summary. -/
private def isInlinedHaveStep (ps : PlannedStep) (st : InteractiveStep) : Bool :=
  match ps.action with
  | .move (.claim (closes := false) ..) =>
    !st.children.isEmpty && st.children.all fun c =>
      c.kind.isInlinableChild &&
      (c.children.filter (·.origin != .generated)).isEmpty &&
      c.englishSource?.isSome
  | _ => false

/-- Check structural or definitional equivalence of two `Prop` expressions in the tactic
metavariable/local context of `lastPs`, used to prune redundant trailing conclusions. -/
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

/-- True when `lastPs` is a trivial conclusion (e.g. `exact h`) that merely restates the
proposition already established by the immediately preceding step `prevPs`. -/
private def isDuplicateTrailingConclude
    (prevPs lastPs : PlannedStep) (prevSt : InteractiveStep) : IO Bool := do
  if !lastPs.isTrivialConclude || isInlinedHaveStep prevPs prevSt then
    return false
  match prevPs.concludes?, lastPs.concludes? with
  | some p, some q => exprsEquivalent lastPs p q
  | _, _ => return false

/-- Indent a step's `englishSource?` lines for regenerated Distill English output.
Authored multi-line English steps preserve their existing relative indentation on continuation
lines so round-tripping is byte-for-byte identical. -/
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
/-- Collect indented canonical `Distill.English` proof lines for a single `(PlannedStep,
InteractiveStep)` pair. Generated children are omitted unless `includeGen` is set (e.g. inside
a Lean-authored goal step whose only children are generated derivation steps). -/
private partial def collectEngSteps
    (indent : String) (ps : PlannedStep) (st : InteractiveStep)
    (includeGen : Bool := false) : IO (List String) := do
  match st.origin with
  | .generated => if !includeGen then return []
  | .authored => pure ()
  let self := formatStepLines indent st
  match st.kind with
  | .goal =>
    if !st.children.isEmpty then
      let hasAuthoredKids := st.children.any (·.origin != .generated)
      let pairs := ps.children.toList.zip st.children.toList
      let kids ← collectEngStepPairs (indent ++ "  ") pairs (!hasAuthoredKids)
      return self ++ kids
    return self
  | .«have» =>
    if isInlinedHaveStep ps st then
      return self
    if !st.children.isEmpty then
      let pairs := ps.children.toList.zip st.children.toList
      let kids ← collectEngStepPairs indent pairs includeGen
      let hasScopedIntro := ps.children.any fun c =>
        match c.action with
        | .move (.introduce _) => true
        | _ => false
      let hasGap := st.children.any fun c => c.kind == .gap || c.admitted
      if hasGap then return self ++ kids
      else if !kids.isEmpty && !hasScopedIntro then return kids
      else return self
    return self
  | .branch =>
    let childIndent := if self.isEmpty then indent else indent ++ "  "
    let pairs := ps.children.toList.zip st.children.toList
    let kids ← collectEngStepPairs childIndent pairs includeGen
    return self ++ kids
  | .intro | .split | .unfold | .close | .gap | .opaque | .remark | .step
  | .apply | .justification | .projection | .inferredFact | .unpack | .lemma
  | .substep | .explanationUnavailable | .detail =>
    if isInlinedHaveStep ps st then
      return self
    let pairs := ps.children.toList.zip st.children.toList
    let kids ← collectEngStepPairs (indent ++ "  ") pairs includeGen
    return self ++ kids

/-- Collect regenerated English lines for a sibling sequence, pruning a redundant trailing
conclusion when it restates the preceding step's established `Expr`. -/
private partial def collectEngStepPairs
    (indent : String) (pairs : List (PlannedStep × InteractiveStep))
    (includeGen : Bool := false) : IO (List String) := do
  let pruned ←
    match pairs.reverse with
    | (lastPs, _) :: (prevPs, prevSt) :: restRev =>
      if ← isDuplicateTrailingConclude prevPs lastPs prevSt then
        pure ((prevPs, prevSt) :: restRev).reverse
      else
        pure pairs
    | _ => pure pairs
  let mut out : List String := []
  for (ps, st) in pruned do
    out := out ++ (← collectEngSteps indent ps st includeGen)
  return out
end

/-- True if any step in the tree (at any nesting depth) is marked `admitted` (`sorry` / gap). -/
private partial def hasAnyAdmittedStep (arr : Array InteractiveStep) : Bool :=
  arr.any fun st => st.admitted || hasAnyAdmittedStep st.children

/-- Render a step. One that cannot be rendered is shown as Lean, and does not take the rest of the
document with it. -/
private def renderOrShowAsLean (d : ExtractedDecl) (ps : PlannedStep) (isFirstBranch : Bool) :
    IO InteractiveStep := do
  try renderPlannedStep d.declName d.ctx ps [] isFirstBranch
  catch _ =>
    let source := StepSource.written ((ps.primaryStep?.map (·.rawSource)).getD "")
    renderPlannedStep d.declName d.ctx { ps with
      action := .opaque ps.primaryStep?.isNone none, source
      children := #[], groupedChildren := #[], generatedChildren := #[], trace := #[] }

/-- Informalize one `ExtractedDecl` into its `InteractiveDecl`, legacy `LineTranslation`s, and
canonical formalizable `Distill.English` source text. -/
def informalizeDecl (d : ExtractedDecl) (hasErrors : Bool := false)
    (extraNotations : Array NotationEntry := #[]) :
    IO (InteractiveDecl × Array LineTranslation) := do
  let attached :=
    Id.run do
      let mut out := d.attachedNotations
      for n in extraNotations do
        if !out.any (fun e => e.symbol == n.symbol && e.latex == n.latex) then
          out := out.push n
      return out
  let isNonProof :=
    d.role == "definition" || d.role == "structure" || d.role == "inductive" ||
    d.role == "axiom" || d.role == "opaque"
  if isNonProof then
    let (stmtUi, engSource, leanSource) ←
      try
        d.ctx.runMetaM {} do
          renderNonProofDecl d.declName d.role d.declType d.title? attached
            d.leanText? d.declBodyText? d.ctx.currNamespace
      catch _ =>
        pure (
          #[.text (toString d.declName)],
          s!"distill def {d.declName}",
          d.leanText?.getD s!"def {d.declName}"
        )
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
      fullEnglish? := some engSource
      attachedNotations := attached
      verification
      steps := #[]
    }
    let lines : Array LineTranslation := #[{ line := d.span.startLine, english := stmtUi }]
    return (decl, lines)
  else
    let (stmtUi, engHeader) ←
      try d.ctx.runMetaM {} (withPrintingLimit <| renderStatement d.declName d.declType d.role d.ctx.currNamespace)
      catch _ => pure (#[.code (toString d.declName), .text " (Distill cannot show this statement.)"], s!"distill {d.role} {d.declName}")
    let leanHeader ←
      try
        d.ctx.runMetaM {} <| withPrintingLimit do
          renderLeanHeader d.declName d.declType d.title? d.role d.ctx.currNamespace
      catch _ =>
        pure s!"{d.role} {d.declName} := by"
    let planned ← planDecl d
    let mut rawSteps : Array InteractiveStep := #[]
    let mut seenBr := false
    for ps in planned do
      let isBr :=
        match ps.action with
        | .branch _ | .move (.case ..) => true
        | _ => false
      let rendered ← renderOrShowAsLean d ps (isBr && !seenBr)
      rawSteps := rawSteps.push rendered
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
      endsUnfinished := d.endsUnfinished
      statement? := some stmtUi
      englishHeader? := some engHeader
      leanHeader? := some leanHeader
      fullEnglish? := some (s!"{engHeader}\nproof\n" ++
        String.intercalate "\n" (← collectEngStepPairs "  " (planned.toList.zip steps.toList)))
      attachedNotations := attached
      verification
      steps
    }
    let mut lines : Array LineTranslation := #[]
    lines := lines.push { line := d.span.startLine, english := stmtUi }
    for s in steps do
      if let some sp := s.leanSpans[0]? then
        lines := lines.push { line := sp.startLine, english := s.text }
    return (decl, lines)

end Distill.Informalize
