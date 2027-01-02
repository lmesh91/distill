import Lean
import Distill.Core.Registry
import Distill.Core.Document
import Distill.Core.Invariants
import Distill.Core.Meaning
import Distill.Informalize.Extract
import Distill.Informalize.Reasons
import Distill.Informalize.Plan
import Distill.Informalize.TraceOmega
import Distill.Informalize.Definitions
import Distill.Informalize.Textbook
import Distill.Informalize.Members
import Distill.Informalize.Parts
import Distill.English.ReadAgain

/-!
# Distill.Informalize

Unified informalization pipeline turning Lean `InfoTree`s (authored in Lean, `Distill.English`,
or mixed) into `InteractiveDecl`s and canonical formalizable `Distill.English`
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

/-- True when `lastPs` is a trivial conclusion (e.g. `exact h`) that merely restates the
proposition already established by the immediately preceding step `prevPs`. -/
private def isDuplicateTrailingConclude
    (prevPs lastPs : PlannedStep) (prevSt : InteractiveStep) : IO Bool := do
  if !lastPs.isTrivialConclude || isInlinedHaveStep prevPs prevSt then
    return false
  match prevPs.concludes?, lastPs.concludes? with
  -- "x ∈ ∅" restates a contradiction only for someone who unfolds it.
  | some p, some q => return p.consumeMData == q.consumeMData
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
  | .substep | .explanationUnavailable | .detail | .cases =>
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

/-- What can be above the English of a declaration to say what is only for Lean: its attributes and documentation, and
if that is not enough, its name and its arguments, as they are written or else as Lean has them. The first one that leaves the
declaration as it is will do. -/
private def linesAbove (d : ExtractedDecl) : IO (WrittenModifiers × List String) := do
  let isTheorem := ["example", "theorem", "lemma"].contains d.role
  -- The words for what is defined are in the English.
  let isInEnglish (a : String) := !isTheorem && a.startsWith "distill_" && !["distill_unfold", "distill_ext"].any (a.startsWith ·)
  let attributes := d.modifiers.attributes.filter (!isInEnglish ·)
  -- `abbrev` is a definition with these attributes.
  let isAbbreviation := d.role == "definition" && getReducibilityStatusCore d.ctx.env d.declName == .reducible &&
    !["reducible", "abbrev_reducible"].any attributes.contains
  let modifiers := { d.modifiers with attributes := if isAbbreviation then #["inline", "reducible"] ++ attributes else attributes }
  let (written, binders) := d.signature
  let name := if d.role == "example" then [] else
    [if written.isEmpty then (privateToUserName d.declName).replacePrefix d.ctx.currNamespace .anonymous |>.toString else written]
  let signature (binders : List String) := " ".intercalate (["distill_signature"] ++ name ++ binders)
  let all ← try d.ctx.runMetaM {} <| forallTelescope d.declType fun xs _ => return [(← formatFVarBinders xs).trimAscii.toString]
    catch _ => pure []
  let signatures := [[], [signature []], [signature binders.toList], [signature all]]
  let lines := signatures.map fun s => (modifiers.show s.toArray).trimAsciiEnd.toString
  -- Lean's keywords need an attribute or a comment before them.
  let lines := if modifiers.keywords.isEmpty then lines else lines.filter fun l => l.startsWith "@[" || l.startsWith "/-"
  return (modifiers, lines.eraseDups)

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

/-- The class `name` as one definition that says everything about it, if there is one that does. The last part is what only Lean needs. -/
def sayAgainInFull? (ctx : ContextInfo) (name : Name) : IO (Option (TextbookText × Core.Sentences × Array Name)) := do
  let some (said, computed) ← try ctx.runMetaM {} (sayInFull? name) catch _ => pure none | return none
  let text := "\n".intercalate (s!"distill def {said.title}" :: said.lines.toList.map fun (space, line) => space ++ line.source)
  return (← English.readDescriptionAgain ctx name text).map fun header => (said, header, computed)

/-- What goes above the English if it takes the place of the Lean, with the comments that the author has written there -/
private def withComments (comments : Array String) (details? : Option String) : Option String :=
  if comments.isEmpty then details? else some ("\n".intercalate (comments.toList ++ details?.toList))

/-- The lines of a header with the comments above the lines of what they are about, and the comments that are about none of them. -/
private def placeComments (comments : Array (Option String × String)) (lines : Array String) (lineOf? : String → Option Nat) : Array String × Array String := Id.run do
  let mut above : Array (Nat × String) := #[]
  let mut others := #[]
  for (member?, comment) in comments do
    match member?.bind lineOf? with
    | some line => above := above.push (line, comment)
    | none => others := others.push comment
  let placed := lines.zipIdx.flatMap fun (line, i) =>
    let indent := (line.takeWhile (· == ' ')).toString
    (above.filter (·.1 == i)).map (fun (_, comment) => indent ++ comment) |>.push line
  return (placed, others)

private partial def isAdmitted (step : ExtractedStep) : Bool :=
  step.hasSorry || (step.children ++ step.parts ++ step.nested).any isAdmitted

/-- Informalize one `ExtractedDecl` into its `InteractiveDecl`, with canonical formalizable
`Distill.English` source text. With `isOnlyChecked`, a theorem has nothing to read in it: only what it means, and whether it is proved. -/
def informalizeDecl (d : ExtractedDecl) (hasErrors : Bool := false) (isOnlyChecked : Bool := false)
    (extraNotations : Array NotationEntry := #[]) (before? : Option Environment := none)
    (group? : Option Group := none) (below? : Option Environment := none) : IO InteractiveDecl := do
  let attached :=
    Id.run do
      let mut out := d.attachedNotations
      for n in extraNotations do
        if !out.any (fun e => e.symbol == n.symbol && e.latex == n.latex) then
          out := out.push n
      return out
  let isNonProof :=
    d.role == "definition" || d.role == "structure" || d.role == "inductive" ||
    d.role == "axiom" || d.role == "opaque" || d.role == "instance"
  if isNonProof then
    -- "We may also say that …" is in the definition itself, and so are its words in their order.
    let words? := if d.headerOrigin != .english then none else
      let own := (getConcepts d.ctx.env).byHead.getD d.declName #[] |>.filterMap (getConcepts d.ctx.env).byId.get? |>.filter (·.decl? == some d.declName)
      if own.size > 1 then some own else none
    let (stmtUi, engSource, leanSource?, sentenceLines) ←
      try
        d.ctx.runMetaM {} do
          renderNonProofDecl d.declName d.role d.declType d.title? attached
            d.leanText? d.declBodyText? d.ctx.currNamespace
            (below?.map fun env => { env, words?, operation? := (Core.getUnfoldAliases env d.declName)[0]? <|> attached.findSome? fun n => n.headConst?.bind fun c => if c == toString d.declName then none else some c.toName })
      catch _ =>
        pure (
          #[.text (toString d.declName)],
          s!"distill def {d.declName}",
          d.leanText?, #[]
        )
    let read (text : String) : IO Core.Sentences := do
      let (modifiers, aboves) ← linesAbove d
      English.readDeclarationAgain d.ctx before? d.declName modifiers aboves text
    -- A definition is written as a textbook has it if the text makes the same declaration.
    let sayMembers : IO (Option (String × Array MemberLine × Core.Sentences)) := do
      if d.headerOrigin == .english then return none
      if d.role == "instance" then
        let some said ← try d.ctx.runMetaM {} (sayInstance? d.declName) catch _ => pure none | return none
        let lines := said.mapIdx fun i s => { line := i + 1, text := s.text : MemberLine }
        -- Lean makes a name if there is none, and otherwise the name has to be said.
        for name in ["", s!" {d.declName.replacePrefix d.ctx.currNamespace .anonymous}"] do
          let text := "\n".intercalate (s!"distill instance{name}" :: said.toList.map ("  " ++ ·.source))
          let header ← read text
          if header matches .exact .. then return some (text, lines, header)
        return none
      if let some said ← try d.ctx.runMetaM {} (sayTextbook? d.declName (group?.map (·.operations))) catch _ => pure none then
        let text := "\n".intercalate (s!"distill def {said.title}" :: said.lines.toList.map fun (space, line) => space ++ line.source)
        let (modifiers, _) ← linesAbove d
        let name := (privateToUserName d.declName).replacePrefix d.ctx.currNamespace .anonymous
        let signature := s!"distill_signature {name}{said.signature}"
        let short (n : Name) := toString ((privateToUserName n).replacePrefix d.ctx.currNamespace .anonymous)
        let aboves := match group? with
          -- Without the name, what the rules make can be used by its short name, and in the Lean it cannot.
          | none => if d.role == "inductive" then [#[signature]] else [#[], #[signature]]
          | some { operations, .. } =>
            let names (ns : Array Name) := s!"\{{" ".intercalate (ns.toList.map short)}}"
            -- Lean makes up names for the instances, or the author has.
            [names operations.fields, s!"{names operations.fields} {names operations.instances}"].map fun ns =>
              #[s!"distill_operations {short operations.name} {ns}", signature]
        let aboves := aboves.map fun lines => (modifiers.show lines).trimAsciiEnd.toString
        let header ← English.readDeclarationAgain d.ctx (match group? with | some g => some g.before | none => before?) d.declName modifiers
          aboves text (group?.elim #[] (·.others))
        if header matches .exact .. then
          return some (text, said.lines.mapIdx fun i (_, line) => { line := i + 1, text := line.text }, header)
      return none
    let sentences? ← sayMembers
    -- What is spread over several classes in Lean is one definition for a reader. This is only to read, and not to edit.
    let inFull? ← if sentences?.isSome || d.headerOrigin == .english || d.role != "structure" then pure none else sayAgainInFull? d.ctx d.declName
    let sentences? := sentences? <|> inFull?.map fun (said, header, _) =>
      (header.text, said.lines.mapIdx fun i (_, line) => { line := i + 1, text := line.text }, header)
    let engSource := (sentences?.map (·.1)).getD engSource
    let lineIn? (source : Array String) (word : String) : Option Nat := source.findIdx? fun line =>
      (line.splitOn " ").filter (!["", "|"].contains ·) |>.head? |>.any (· == word)
    -- A comment stays with what it is about, if the lines still say the same with it.
    let (engSource, comments, header?) ← do
      let all := d.headerComments.map (·.2)
      if sentences?.isSome || d.headerComments.all (·.1.isNone) then pure (engSource, all, none) else
        let lines := (engSource.splitOn "\n").toArray
        let (lines, others) := placeComments d.headerComments lines (lineIn? lines)
        let text := "\n".intercalate lines.toList
        let header ← read text
        if header matches .exact .. then pure (text, others, some header) else pure (engSource, all, none)
    let source := (engSource.splitOn "\n").toArray
    -- In a header that Lean wrote, each member starts its own line.
    let lineOf? (word : String) : Option Nat :=
      if d.headerOrigin == .english then (d.memberLines.find? (·.1 == word)).map (·.2)
      else lineIn? source word
    let members ← match sentences? with
      | some (_, members, _) => pure members
      | none => if header?.isNone && !sentenceLines.isEmpty then pure (sentenceLines.map fun (line, text) => { line, text, isSentence := true }) else try d.ctx.runMetaM {} (do
          if d.role != "instance" then return ← memberLines d.declName lineOf?
          -- Its lines are the sentences, unless the author has put them in lines of their own.
          let said := (← sayInstance? d.declName).getD #[]
          if d.span.endLine - d.span.startLine != said.size then return #[]
          return said.mapIdx fun i s => { line := i + 1, text := s.text }) catch _ => pure #[]
    let verification := VerificationSummary.fromCheck
      (stmtOk := !hasErrors)
      (proofOk := !hasErrors)
      (hasSorry := d.hasSorry)
      (hasGaps := d.hasCitationWarning)
      (hasDisallowedAxiom := !d.disallowedAxioms.isEmpty)
      (disallowedAxioms := d.disallowedAxioms)
    let englishHeader? ← if d.headerOrigin == .english then pure none else match sentences? with
      | some (_, _, header) => pure (some header)
      | none => some <$> header?.getDM (read engSource)
    return {
      id := makeDocumentId (toString d.declName) []
      declName := toString d.declName
      title? := d.title?
      -- Whether Lean has a structure or an inductive type is no news for a reader.
      role := if engSource.startsWith "distill def " then "definition" else d.role
      span := d.span
      headerSpan? := d.headerSpan?
      bodySpan? := none
      headerOrigin := d.headerOrigin
      isTermProof := true
      meaning? := meaningOf? d.ctx.env d.declName d.declType
      statement? := some stmtUi
      englishHeader?
      leanHeader? := leanSource?
      leanDetails? := withComments comments <| englishHeader?.bind (·.above?) <|> inFull?.bind fun (_, _, computed) => if computed.isEmpty then none else
        some s!"-- Lean also has {" and ".intercalate (computed.toList.map toString)}, which the text determines."
      fullEnglish? := some <| if d.headerOrigin != .english then engSource else
        -- What the author has written
        let lines := d.ctx.fileMap.source.splitOn "\n"
        ("\n".intercalate (lines.extract d.span.startLine (d.span.endLine + 1))).trimAscii.toString
      attachedNotations := attached
      verification
      members
      steps := #[]
    }
  else if isOnlyChecked then
    return {
      id := makeDocumentId (toString d.declName) [], declName := toString d.declName, title? := d.title?, role := d.role, span := d.span
      headerOrigin := d.headerOrigin, isTermProof := d.isTermProof, endsUnfinished := d.endsUnfinished
      meaning? := meaningOf? d.ctx.env d.declName d.declType
      statement? := none, leanHeader? := none, fullEnglish? := none, steps := #[]
      verification := VerificationSummary.fromCheck (stmtOk := !hasErrors) (proofOk := !hasErrors)
        (hasSorry := d.hasSorry || d.steps.any isAdmitted) (hasGaps := d.hasOpenGoals || d.hasCitationWarning)
        (hasDisallowedAxiom := !d.disallowedAxioms.isEmpty) (disallowedAxioms := d.disallowedAxioms) }
  else
    let statement (areMembers : Bool) : IO (Phrase × String) := do
      try d.ctx.runMetaM {} (withPrintingLimit <| renderStatement d.declName d.declType d.role d.ctx.currNamespace d.binderCount? areMembers)
      catch _ => pure ({ text := #[.code (toString d.declName), .text " (Distill cannot show this statement.)"] }, s!"distill {d.role} {d.declName}")
    let leanHeader? ←
      try
        d.ctx.runMetaM {} <| withPrintingLimit do
          renderLeanHeader d.declName d.declType d.title? d.role d.ctx.currNamespace
            (d.arity? <|> if d.headerOrigin == .english then d.binderCount? else none) d.modifiers
      catch _ => pure none
    let readAgain (header : String) := do
      if d.headerOrigin == .english then return none
      let (modifiers, aboves) ← linesAbove d
      English.readStatementAgain d.ctx d.declType modifiers aboves header
    let (stmtUi, engHeader) ← statement (areMembers := true)
    let english? ← readAgain engHeader
    -- If the short way to say it leaves something out, there is the long one.
    let (stmtUi, engHeader, english?) ← if d.headerOrigin == .english || english? matches some (.exact ..) then pure (stmtUi, engHeader, english?) else do
      let (longUi, long) ← statement (areMembers := false)
      if long == engHeader then pure (stmtUi, engHeader, english?) else pure (longUi, long, ← readAgain long)
    -- Sentences that say something else are not shown to anyone.
    let isAnother := d.headerOrigin != .english && english?.isNone
    let stmtUi : Phrase := if isAnother then { text := #[.code ((leanHeader?.map (·.source)).getD (toString d.declName))] } else stmtUi
    let planned ← planDecl d
    let mut rawSteps : Array InteractiveStep := #[]
    let mut seenBr := false
    for ps in planned do
      let isBr :=
        match ps.action with
        | .branch _ | .move (.case ..) => true
        | _ => false
      let rendered ← renderOrShowAsLean d ps (isBr && !seenBr)
      if !rendered.isNews rawSteps then continue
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
    let parts ← partsOfProof d.declName d.ctx planned
    let proof ← collectEngStepPairs "  " (planned.toList.zip steps.toList)
    let fullEnglish? := if isAnother then none else some (s!"{engHeader}\nproof\n" ++ "\n".intercalate proof)
    return {
      id := makeDocumentId (toString d.declName) []
      declName := toString d.declName
      title? := d.title?
      role := d.role
      span := d.span
      headerSpan? := d.headerSpan?
      bodySpan? := d.bodySpan?
      stepStarts := d.stepStarts
      comments := d.comments
      headerOrigin := d.headerOrigin
      isTermProof := d.isTermProof
      endsUnfinished := d.endsUnfinished
      meaning? := meaningOf? d.ctx.env d.declName d.declType
      statement? := some stmtUi.text
      statementSource? := d.writtenStatement? <|> stmtUi.sourceText?
      englishHeader? := english?
      leanHeader?
      leanDetails? := withComments (d.headerComments.map (·.2)) (english?.bind (·.above?))
      fullEnglish?
      attachedNotations := attached
      verification
      steps
      parts
    }

/-- A definition with the notation and the words that the commands below it give to it, as the one definition that a textbook has: "We say that A is a proper subset of B, and
write A ⊊ B, if …. We may also say that A is a strict subset of B, or that A is strictly contained in B." `after` is the environment below all of them, and `words` are the words in
their order. Distill reads the text, which has to define the same. It is only to read, since there can be more in the commands, such as how strongly a symbol binds. -/
def sayAsOne? (d : ExtractedDecl) (said : InteractiveDecl) (before? : Option Environment) (after : Environment) (words : Array Concept) (operation? : Option Name) :
    IO (Option InteractiveDecl) := do
  if d.role != "definition" || d.headerOrigin == .english then return none
  let some (.defnInfo info) := after.find? d.declName | return none
  let ctx := { d.ctx with env := after }
  let below : Below := { env := after, operation?, words? := words }
  let name := (privateToUserName d.declName).replacePrefix d.ctx.currNamespace .anonymous
  let some (sentences, _, _) ← (try ctx.runMetaM {} (sayDefinition? d.declName name.toString info.value below) catch _ => return none) | return none
  if sentences.any (·.source.contains '\n') then return none
  let title := said.title?.getD ((words[0]?.map (·.words)).getD name.toString)
  let text := "\n".intercalate (s!"distill def {title}" :: sentences.toList.map ("  " ++ ·.source))
  let (modifiers, aboves) ← linesAbove d
  let header := match ← English.readDeclarationAgain ctx before? d.declName modifiers aboves text with
    | .exact _ text => .same text
    | other => other
  return some { said with
    title? := some title, englishHeader? := some header, fullEnglish? := some text, statement? := some (joinSentences sentences.toList).text, leanDetails? := none
    attachedNotations := #[], members := sentences.mapIdx fun i sentence => { line := i + 1, text := sentence.text, isSentence := true } }

end Distill.Informalize
