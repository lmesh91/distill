import Lean
import Distill.Core.DetailsOnDemand
import Distill.Core.Registry
import Distill.Core.Methods
import Distill.Core.Document
import Distill.Core.Formula
import Distill.Core.LeanForms
import Distill.Informalize.Rounding
import Distill.Informalize.ShownLean

/-!
# Distill.Informalize.Extract

Direct `InfoTree` + `MetavarContext` extraction for both Lean-authored and English-authored
(`distill theorem` / mixed-language) proofs.

Uses `InfoTree` traversal with container-kind recursion (including `cdot`, `case`, `cases`,
`induction`, `match`) and atomic-step pruning to avoid duplicate macro-expanded tactic nodes,
and inspects both `eAssignment` and `dAssignment` (`DelayedMetavarAssignment`) in `MetavarContext`
to recover the exact proof term, recorded Lean tactics (`RecordedLeanTactic`), and declaration
structure spans (`DistillDeclMeta` / `byTactic`) for every command.
-/

namespace Distill.Informalize

open Lean Meta Elab Distill.Core

/-- What Code view has in the place of a step that has no Lean -/
def unsaidStep : String := "-- Distill cannot say this step in Lean: "

/-- A single atomic proof step extracted from a command's `InfoTree`. -/
structure ExtractedStep where
  idx : Nat
  rawSource : String
  /-- An English step as it was written, with its formulas marked. -/
  written : RichText := #[]
  stxKind : Name
  /-- The tactic, or the sentence, as Lean has parsed it -/
  stx : Syntax := .missing
  span : RpcSpan
  sourceMode : StepSourceMode
  ctx : ContextInfo
  mctxBefore : MetavarContext
  mctxAfter : MetavarContext
  goalsBefore : List MVarId
  goalsAfter : List MVarId
  /-- Proof term assigned to `goalsBefore.head?` (if closed or partially assigned by this step). -/
  assignedExpr? : Option Expr := none
  /-- Constants referenced in the proof term constructed by this step. -/
  usedConstants : Array Name := #[]
  /-- Whether this step contains `sorry` / `admit`. -/
  hasSorry : Bool := false
  /-- Nested child steps for branching (`·`, `case`) or sub-proof (`have ... := by`) blocks. -/
  children : Array ExtractedStep := #[]
  /-- `t <;> s`: the step `t`, and then `s` once for each goal that `t` leaves. -/
  parts : Array ExtractedStep := #[]
  /-- The steps of each `by` in a term, one after the other, if they are not in `children`. -/
  nested : Array ExtractedStep := #[]
  /-- Implicit automation steps recorded via `CustomInfo` inside this step's `InfoTree` subtree. -/
  generatedChildren : Array InteractiveStep := #[]
  /-- There are some, and nobody has asked for them: see `DetailsOnDemand`. Then `generatedChildren` is empty. -/
  detailsOnDemand? : Option (IO FoundDetails) := none
  /-- What is known of each of them: see `DetailsOnDemand.about?`. -/
  detailsAbout : Array (Option (Expr × Array Expr)) := #[]
  /-- The proofs of those of them that Lean has read as sentences. -/
  generatedProofs : Array DetailProof := #[]
  /-- What those claim that are no sentences for Lean -/
  generatedClaims : Array Expr := #[]
  /-- What the sentence claims, if it does nothing else -/
  onlyClaims? : Option (Array Expr) := none
  /-- Exact Lean tactic syntax recorded during elaboration of an English step (`RecordedLeanTactic`). -/
  recordedLeanTactics : Array String := #[]
  /-- What to show instead if a later step names one of these facts: see `ShownLean`. -/
  keepingAll? : Option (Array Name × String) := none
  /-- The Lean around the steps of an indented English section. -/
  leanFrame? : Option SectionFrame := none
  admittedDeps : Array Nat := #[]
  /-- The sentence says which case comes next. -/
  isCaseHeading : Bool := false
  /-- What the sentence supposes of the case that is left, if the split says it in another way. -/
  caseSaidAs? : Option Expr := none
  hasTermInfo : Bool := false
  hasNestedTactic : Bool := false
  /-- `cases … with`: `goalsAfter` are the goals of the alternatives, which are the next steps. -/
  hasAlternatives : Bool := false

/-- What comes after the `have` or `replace` of a tactic: a name or a pattern, its binders, its type and its proof -/
def ExtractedStep.haveDecl? (step : ExtractedStep) : Option Syntax :=
  if #[``Parser.Tactic.tacticHave__, ``Parser.Tactic.tacticHaveI__].contains step.stx.getKind then some step.stx[2][0]
  else if step.stx.isOfKind ``Parser.Tactic.replace then some step.stx[1][0]
  else none

/-- What a tactic states before its proof, as in `have h : P := …`, `show P` and `calc a = b` -/
def ExtractedStep.states? (step : ExtractedStep) : Option Syntax :=
  let stx := step.stx
  if stx.isOfKind ``Parser.Tactic.show then some stx[1]
  else if stx.isOfKind ``Parser.Tactic.tacticSuffices_ then some stx[1][1]
  else if stx.isOfKind ``Lean.calcTactic then some stx[1]
  else if stx.isOfKind ``Parser.Tactic.obtain then if stx[2].isNone then none else some stx[2][1]
  else step.haveDecl?.bind fun decl =>
    if (decl.isOfKind ``Parser.Term.letIdDecl || decl.isOfKind ``Parser.Term.letPatDecl) && !decl[2].isNone then some decl[2][0][1] else none

/-- The steps of the `by` in this step that proves `goal`. -/
def ExtractedStep.stepsFor (step : ExtractedStep) (goal : MVarId) : Array ExtractedStep := Id.run do
  let steps := if step.nested.isEmpty then step.children else step.nested
  let some start := steps.findIdx? (·.goalsBefore == [goal]) | return #[]
  let rest := steps.extract start
  let some last := rest.findIdx? (·.goalsAfter.isEmpty) | return #[]
  return rest.extract 0 (last + 1)

/-- `first` and the step after it, `last`, as one step: from the goals before the one to the goals after the other. -/
def ExtractedStep.andThen (first last : ExtractedStep) : ExtractedStep :=
  { last with
    ctx := first.ctx, mctxBefore := first.mctxBefore, goalsBefore := first.goalsBefore
    assignedExpr? := none, usedConstants := first.usedConstants ++ last.usedConstants
    hasSorry := first.hasSorry || last.hasSorry }

/-- A single theorem/lemma/example extracted from a command's `InfoTree`. -/
structure ExtractedDecl where
  declName : Name
  title? : Option String
  role : String
  span : RpcSpan
  headerSpan? : Option RpcSpan := none
  bodySpan? : Option RpcSpan := none
  stepStarts : Array SourcePlace := #[]
  comments : Array SourcePlace := #[]
  /-- The comments inside of the header, as they are written, with the field or rule that they stand at. If English takes the place of the header,
  they go above the line of that, or above everything. -/
  headerComments : Array (Option String × String) := #[]
  headerOrigin : StepSourceMode := .lean
  isTermProof : Bool := false
  endsUnfinished : Bool := false
  ctx : ContextInfo
  declType : Expr
  proofTerm? : Option Expr := none
  /-- The theorem in the same command that this one was made from, as by `@[to_additive]`. -/
  madeFrom? : Option Name := none
  steps : Array ExtractedStep
  hasSorry : Bool
  hasOpenGoals : Bool
  hasCitationWarning : Bool := false
  disallowedAxioms : Array String := #[]
  /-- Every axiom it depends on, or `none` if they could not be found. -/
  axioms? : Option (Array Name) := none
  attachedNotations : Array NotationEntry := #[]
  leanText? : Option Faithful := none
  /-- What is before its keyword. -/
  modifiers : WrittenModifiers := {}
  /-- Its name and its variables, as they are written in Lean. -/
  signature : String × Array String := ("", #[])
  /-- Source slice after the declaration identifier (`declId`), extracted purely from Lean syntax spans. -/
  declBodyText? : Option String := none
  /-- For a structure or an inductive type in English: where `where` and the members are, counted in
  lines from its first one. -/
  memberLines : Array (String × Nat) := #[]
  /-- The statement as the author wrote it in English, a sentence on each line, with its formulas marked. -/
  writtenStatement? : Option RichText := none

/-- How many variables and assumptions the proof begins with, if it is made of steps. -/
def ExtractedDecl.binderCount? (d : ExtractedDecl) : Option Nat := do
  let first ← d.steps[0]?
  let goal ← first.mctxBefore.findDecl? (← first.goalsBefore.head?)
  return goal.lctx.foldl (init := 0) fun n x => if x.isImplementationDetail then n else n + 1

/-- The same for a proof in English, which begins with all of them. -/
def ExtractedDecl.arity? (d : ExtractedDecl) : Option Nat := do
  guard ((← d.steps[0]?).sourceMode == .english)
  d.binderCount?

/-- When Lean gives up on a hole in a statement (`∃ x, True`), the hole stays in the declaration
after everything known about it is gone, and looking it up panics. The same happens to universes.
Show them as `_` instead. -/
private def withoutLostHoles (ctx : ContextInfo) (e : Expr) : Expr :=
  if !e.hasMVar then e else
    let known (u : Level) : Level := u.replace fun
      | .mvar id => if (ctx.mctx.findLevelDepth? id).isSome then none else some (.param `_)
      | _ => none
    e.replace fun
      | .mvar id =>
        if (ctx.mctx.findDecl? id).isSome || ctx.mctx.eAssignment.contains id then none
        else some (mkConst `_)
      | .const c us => some (.const c (us.map known))
      | .sort u => some (.sort (known u))
      | _ => none

/-- Extract the top-level `ContextInfo` of a command `InfoTree`. -/
partial def commandContext? : InfoTree → Option ContextInfo
  | .context (.commandCtx info) _ => PartialContextInfo.mergeIntoOuter? (.commandCtx info) none
  | .context (.parentDeclCtx _) t => commandContext? t
  | .context _ t => commandContext? t
  | .node _ cs => cs.toList.findSome? commandContext?
  | .hole _ => none

/-- `text` without blank lines and lines of `-- …` at its beginning and end -/
private def withoutEdges (text : String) : String :=
  let isSkip (line : String) := line.trimAscii.isEmpty || line.trimAscii.startsWith "--"
  let lines := text.trimAscii.toString.splitOn "\n" |>.dropWhile isSkip |>.reverse |>.dropWhile isSkip |>.reverse
  (String.intercalate "\n" lines).trimAscii.toString

/-- The source of a syntax node, for one that has no place in a file. Lean does not print all that it has read: the `;` of `subst n; rfl` can be gone. -/
def syntaxSourceString (stx : Syntax) : String := withoutEdges (stx.unsetTrailing.reprint.getD "")

/-- Determine whether a tactic `Syntax` node is a Distill English tactic (`Distill.English.dt*`). -/
def isEnglishTacticKind (k : Name) : Bool :=
  let s := toString k
  (s.startsWith "Distill.English.dt") ||
  s.startsWith "Distill.English.dsSentence"

/-- True if `stx` contains a sentence-level parse-recovery node (`Distill.English.dsbError`). -/
private partial def syntaxHasParseError (stx : Syntax) : Bool :=
  stx.getKind == `Distill.English.dsbError || stx.getArgs.any syntaxHasParseError

/-- Whether every word of `stx` is what stands at its place in the file `source`. What Distill writes for a sentence has the place of the sentence, or a
place in a text of its own, and `proof` is read as `by`. -/
private partial def isAllWritten (source : String) : Syntax → Bool
  | .atom info word => stands info word
  | .ident info word .. => stands info word.toString
  | .node _ _ args => args.all (isAllWritten source)
  | .missing => false
where
  stands (info : SourceInfo) (word : String) : Bool := match info with
    | .original leading start _ stop => leading.str == source && String.Pos.Raw.extract source start stop == word.trimAscii.toString
    | _ => false

/-- The source of `stx`, as it is in the file if that is what it is. It is empty for Lean that cannot be printed, which only holds other steps. -/
private def syntaxSourceStringWithFile (fm : FileMap) (stx : Syntax) : String :=
  let printed := syntaxSourceString stx
  let isEnglish := (stx.find? (isEnglishTacticKind ·.getKind)).isSome || syntaxHasParseError stx
  if !isEnglish && (printed.isEmpty || !isAllWritten fm.source stx) then printed else
  match stx.getPos? (canonicalOnly := true), stx.getTailPos? (canonicalOnly := true) with
  | some s, some e => if s < e then withoutEdges (String.Pos.Raw.extract fm.source s e) else printed
  | _, _ => printed

/-- The text `raw` of an English step with its formulas marked. A step that has comments between its
lines is left as plain text. -/
private def writtenText (env : Environment) (fm : FileMap) (stx : Syntax) (raw : String) : RichText :=
  let text := markFormulas env fm.source stx
  if String.join (text.toList.map (·.plain)) == raw then text else #[.text raw]

/-- Find the tail byte position of the first `declId` syntax node inside a declaration command. -/
partial def findDeclIdTailPos? (stx : Syntax) : Option String.Pos.Raw :=
  if stx.getKind == ``Lean.Parser.Command.declId then
    stx.getTailPos? (canonicalOnly := true)
  else
    stx.getArgs.findSome? findDeclIdTailPos?

/-- Extract the declaration body text (signature + value/equations) directly from syntax spans
after `declId`, avoiding any keyword/name substring matching. -/
def extractDeclBodyText? (fm : FileMap) (stx : Syntax) : Option String := do
  let afterId ← findDeclIdTailPos? stx
  let endPos ← stx.getTailPos? (canonicalOnly := true)
  if afterId < endPos then
    let slice := String.Pos.Raw.extract fm.source afterId endPos
    let trimmed := slice.trimAscii.toString
    if trimmed.isEmpty then none else some trimmed
  else
    none

/-- Branching container kinds (`·`, `case`, `case'`) emitted as collapsible parent steps
whose sub-steps populate `ExtractedStep.children`. -/
def isBranchContainerKind (k : Name) : Bool :=
  k == `Lean.cdot || k == `cdot || k == `Lean.Parser.Tactic.cdot ||
  k == ``Lean.Parser.Tactic.case || k == ``Lean.Parser.Tactic.case'

/-- Wrapper/structuring tactic container kinds that should be recursed into rather than emitted
as opaque atomic steps. -/
def isContainerTacticKind (k : Name) : Bool :=
  k == ``Lean.Parser.Tactic.tacticSeq ||
  k == ``Lean.Parser.Tactic.tacticSeq1Indented ||
  k == ``Lean.Parser.Tactic.tacticSeqBracketed ||
  k == `Lean.Parser.Term.byTactic ||
  k == `null || k == `«;» || k == `Lean.cdotTk ||
  k == ``Lean.Parser.Tactic.paren ||
  k == ``Lean.Parser.Tactic.focus ||
  k == `Lean.cdot || k == `cdot || k == `Lean.Parser.Tactic.cdot ||
  k == ``Lean.Parser.Tactic.case ||
  k == ``Lean.Parser.Tactic.case'

private def spanKey (sp : RpcSpan) : Nat × Nat × Nat × Nat :=
  (sp.startLine, sp.startChar, sp.endLine, sp.endChar)

/-- Collect the `CustomInfo` that `read?` can read and that belongs to a step itself, stopping at any
nested child step boundary whose canonical span is in `stopSpans`. -/
private partial def collectOwnCustomInfoTree
    {α : Type} (read? : Dynamic → Option α) (fm : FileMap) (stopSpans : Std.HashSet (Nat × Nat × Nat × Nat))
    (t : InfoTree) (acc : Array α := #[]) : Array α :=
  match t with
  | .context _ inner => collectOwnCustomInfoTree read? fm stopSpans inner acc
  | .node info cs =>
    let isChildBoundary :=
      !stopSpans.isEmpty &&
      match info with
      | .ofTacticInfo ti => (syntaxRpcSpan? fm ti.stx).any (stopSpans.contains ∘ spanKey)
      | _ => false
    if isChildBoundary then acc
    else
      let acc :=
        match info with
        | .ofCustomInfo ci => match read? ci.value with | some v => acc.push v | none => acc
        | _ => acc
      cs.foldl (init := acc) fun a c => collectOwnCustomInfoTree read? fm stopSpans c a
  | .hole _ => acc

private def collectOwnCustomInfo
    (α : Type) [TypeName α] (fm : FileMap) (stopSpans : Std.HashSet (Nat × Nat × Nat × Nat))
    (trees : PersistentArray InfoTree) : Array α :=
  trees.foldl (init := #[]) fun a c => collectOwnCustomInfoTree (·.get? α) fm stopSpans c a

private def collectCustomInfoTree (α : Type) [TypeName α] (t : InfoTree) : Array α :=
  collectOwnCustomInfoTree (·.get? α) (FileMap.ofString "") {} t

private def collectCustomInfo
    (α : Type) [TypeName α] (trees : PersistentArray InfoTree) : Array α :=
  collectOwnCustomInfo α (FileMap.ofString "") {} trees

/-- The details recorded on this step itself, each once, and whether some of them are only found now, with what is known of each of these. -/
private def collectDetails
    (fm : FileMap) (stopSpans : Std.HashSet (Nat × Nat × Nat × Nat))
    (trees : PersistentArray InfoTree) : Option (Array (Option (Expr × Array Expr))) × IO FoundDetails :=
  let read? (value : Dynamic) : Option (FoundDetails ⊕ DetailsOnDemand) :=
    ((fun step => .inl { steps := #[step] }) <$> value.get? InteractiveStep) <|> ((fun proof => .inl { proofs := #[proof] }) <$> value.get? DetailProof) <|>
      ((fun said => .inl { claims := #[said] }) <$> value.get? SaidClaims) <|>
      (.inr <$> value.get? DetailsOnDemand)
  let recorded := trees.foldl (init := #[]) fun a c => collectOwnCustomInfoTree read? fm stopSpans c a
  let find := do
    let found ← recorded.mapM fun
      | .inl known => return known
      | .inr later => later.find
    let steps := found.flatMap (·.steps) |>.foldl (init := #[]) fun a d =>
      let dup := a.any fun x =>
        x.kind == d.kind && x.englishSource? == d.englishSource? && x.leanSource? == d.leanSource?
      if dup then a else a.push d
    return { steps, proofs := found.flatMap (·.proofs), claims := found.flatMap (·.claims) }
  -- What the page shows without being asked, such as what several cases rest on, has to be known at once, and then everything is.
  let isShown := recorded.any fun | .inl known => !known.steps.isEmpty | .inr _ => false
  let later := recorded.filterMap fun | .inr later => some later.about? | .inl _ => none
  (if isShown || later.isEmpty then none else some later, find)

/-- Collect recorded Lean tactics for this step, assembling a compound `·` or `have ... := by`
block from its children's per-step tactics when a `RecordedSectionWrapper` is present. Also returns
what is around the children in that block. -/
private def collectRecordedLeanTactics
    (env : Environment) (fm : FileMap) (stopSpans : Std.HashSet (Nat × Nat × Nat × Nat))
    (nestedChildren : Array ExtractedStep) (trees : PersistentArray InfoTree) :
    Array String × Option SectionFrame :=
  let own := collectOwnCustomInfo RecordedLeanTactic fm stopSpans trees
  match (collectOwnCustomInfo RecordedSectionWrapper fm stopSpans trees).back? with
  | none => (own.flatMap (·.tactics), none)
  | some wrapper =>
    let childTacs := nestedChildren.foldl (init := #[]) fun acc c =>
      if !c.recordedLeanTactics.isEmpty then acc ++ c.recordedLeanTactics
      else if c.sourceMode == .lean && !c.rawSource.isEmpty then acc.push c.rawSource
      else acc
    let at_ (place : TacticPlace) := (own.filter (·.place == place)).flatMap (·.tactics)
    let (above, first, last, below) := (at_ .above, at_ .first, at_ .last, at_ .below)
    let frame? := (wrapper.frame? env first last).map fun frame =>
      { frame with opener := above ++ frame.opener, closer := frame.closer ++ below }
    (above ++ wrapper.wrap env (joinIntros (first ++ childTacs ++ last)).toList ++ below, frame?)

private def collectDistillDeclMetas (tree : InfoTree) : Array DistillDeclMeta :=
  collectCustomInfoTree DistillDeclMeta tree

/-- Find the outermost `byTactic` syntax span in `tree` (for regular Lean `:= by` proofs),
returning `(byKeywordEndSpan, tacticSeqBodySpan)`. -/
private def findOuterByTacticSpan? (tree : InfoTree) (fm : FileMap) : Option (RpcSpan × RpcSpan) :=
  let hits := tree.collectNodesBottomUp fun _ info _ acc =>
    match info with
    | .ofTacticInfo ti =>
      if ti.stx.getKind == `Lean.Parser.Term.byTactic then
        match syntaxRpcSpan? fm ti.stx[0], syntaxRpcSpan? fm ti.stx[1] with
        | some bySp, some seqSp => (bySp, seqSp) :: acc
        | some bySp, none => (bySp, bySp) :: acc
        | _, _ => acc
      else acc
    | _ => acc
  hits.head?

/-- Which kind of tactic closed each goal of a `by` inside a step. A goal that took several tactics
counts as closed by `by`. -/
private abbrev ClosedBy := Std.HashMap MVarId Name

/-- Tactics that only run other ones, which are what closes a goal. -/
private def runsOthers (k : Name) : Bool :=
  isContainerTacticKind k || [``Lean.Parser.Tactic.allGoals, ``Lean.Parser.Tactic.anyGoals,
    ``Lean.Parser.Tactic.tacticTry_, ``Lean.Parser.Tactic.first, ``Lean.Parser.Tactic.withAnnotateState].contains k

private partial def closedBy (trees : PersistentArray InfoTree) (found : ClosedBy := {})
    (inBy := false) : ClosedBy :=
  trees.foldl (init := found) fun found t =>
    match t with
    | .context _ t => closedBy (PersistentArray.empty.push t) found inBy
    | .hole _ => found
    | .node info children =>
      let isBy := match info with
        | .ofTacticInfo { stx, .. } => stx.isOfKind ``Lean.Parser.Term.byTactic || stx.isToken "by"
        | _ => false
      let found := match info with
        | .ofTacticInfo { stx, goalsBefore := g :: rest, goalsAfter, .. } =>
          -- The outermost tactic comes first, before what it expands to.
          -- One that leaves the goal as it was, such as the `rfl` that `rw` tries, does not count.
          if isBy || !inBy || runsOthers stx.getKind || found.contains g || goalsAfter.contains g then found
          else found.insert g <|
            if goalsAfter.length ≤ rest.length && !stx.isOfKind ``Lean.Parser.Tactic.«tactic_<;>_» then stx.getKind
            else ``Lean.Parser.Term.byTactic
        | _ => found
      closedBy children found (inBy || isBy)

/-- Recursively instantiate intermediate metavariables in `mctxAfter` up to the `goalsAfter` frontier,
so multi-hop tactic elaborations (`intro ⟨...⟩`, `obtain`, `rcases`, `subst`, `have`) expose their
actual proof-term constructors and eliminators. Proofs by tactics are marked with their kind. -/
private partial def expandStepMVar (mctx : MetavarContext) (stopAt : Std.HashSet MVarId)
    (tactics : ClosedBy) (e : Expr) : Expr :=
  let expand := expandStepMVar mctx stopAt tactics
  let mark (m : MVarId) (value : Expr) := match tactics[m]? with
    | some kind => markMethod kind value m
    | none => value
  if !e.hasExprMVar then e else e.replace fun e => do
    let .mvar m := e.getAppFn | none
    if stopAt.contains m then none
    let args := e.getAppArgs
    if let some value := mctx.eAssignment.find? m then
      return mkAppN (mark m (expand value)) (args.map expand)
    -- The proof of a goal with more variables, which stand for the first arguments.
    let da ← mctx.dAssignment.find? m
    guard (!stopAt.contains da.mvarIdPending && args.size ≥ da.fvars.size)
    let value := mark da.mvarIdPending (expand (← mctx.eAssignment.find? da.mvarIdPending))
    let args := args.map expand
    let n := da.fvars.size
    return mkAppRange ((value.abstract da.fvars).instantiateRev (args.extract 0 n)) n args.size args

/-! ## Proofs under binders

In `fun x => by simp`, the goal of `by` has a free variable for `x`. In the finished proof that is a bound
variable, so the proof of the goal is found there by its shape. -/

/-- A goal that tactics proved, with the kind of the tactic and the proof. -/
private structure ProvedGoal where
  goal : MVarId
  kind : Name
  proof : Expr

/-- Whether `e` is `proof` with bound variables, of binders around `e`, in place of free variables. -/
private partial def isUnderBinders (e proof : Expr) : Bool :=
  ((go 0 e proof).run {}).isSome
where
  go (depth : Nat) (e proof : Expr) : StateT (Std.HashMap Nat FVarId) Option Unit := do
    match e, proof with
    | .mdata _ e, p | e, .mdata _ p => go depth e p
    | .bvar i, .bvar j => guard (i == j)
    | .bvar i, .fvar x =>
      guard (i ≥ depth)
      match (← get)[i - depth]? with
      | some y => guard (x == y)
      | none => modify (·.insert (i - depth) x)
    | .app f a, .app g b => go depth f g; go depth a b
    | .lam _ t b _, .lam _ t' b' _ | .forallE _ t b _, .forallE _ t' b' _ => go depth t t'; go (depth + 1) b b'
    | .letE _ t v b _, .letE _ t' v' b' _ => go depth t t'; go depth v v'; go (depth + 1) b b'
    | .proj s i a, .proj s' i' b => do guard (s == s' && i == i'); go depth a b
    | e, p => guard (e == p)

/-- The shape of an expression, which forgets which variable is where, and the expression itself with the
`proved` parts marked. They are looked up by their shape. -/
private partial def markUnderBinders (proved : Std.HashMap Expr (Array ProvedGoal)) (e : Expr) :
    StateM (Std.HashMap Expr (Expr × Expr)) (Expr × Expr) := do
  if let some known := (← get)[e]? then return known
  let visit := markUnderBinders proved
  let (shape, marked) ← match e with
    | .bvar _ | .fvar _ => pure (.bvar 0, e)
    | .mdata data b => do let (s, m) ← visit b; pure (s, .mdata data m)
    | .app f a => do let ((s, m), (s', m')) := (← visit f, ← visit a); pure (.app s s', .app m m')
    | .lam n t b i => do let ((s, _), (s', m')) := (← visit t, ← visit b); pure (.lam .anonymous s s' .default, .lam n t m' i)
    | .forallE _ t b _ => do let ((s, _), (s', _)) := (← visit t, ← visit b); pure (.forallE .anonymous s s' .default, e)
    | .letE n t v b nonDep => do
      let ((s, _), (s', m'), (s'', m'')) := (← visit t, ← visit v, ← visit b)
      pure (.letE .anonymous s s' s'' false, .letE n t m' m'' nonDep)
    | .proj t i a => do let (s, m) ← visit a; pure (.proj t i s, .proj t i m)
    | _ => pure (e, e)
  let found := if isTacticProof e then #[] else
    (proved[shape]?.getD #[]).filter (isUnderBinders e ·.proof)
  let marked := match found with
    | #[one] => markMethod one.kind marked one.goal
    -- Nobody can tell which of them this is, only how it was proved.
    | _ => match found[0]? with
      | some one => if found.all (·.kind == one.kind) then markMethod one.kind marked else marked
      | none => marked
  modify (·.insert e (shape, marked))
  return (shape, marked)

/-- Expand a proof and mark every part that a tactic proved. `calc` puts the proofs of its steps in
place itself, so those are found by what they are. -/
private partial def expandProof (mctx : MetavarContext) (stopAt : Std.HashSet MVarId)
    (tactics : ClosedBy) (e : Expr) : Expr := Id.run do
  let e := expandStepMVar mctx stopAt tactics e
  let mut byTactic : Std.HashMap Expr (Name × MVarId) := {}
  for (goal, kind) in tactics do
    let some value := mctx.eAssignment.find? goal | continue
    let value := (instantiateMVarsCore mctx value).1
    if value.isApp && !value.hasExprMVar then byTactic := byTactic.insert value (kind, goal)
  let e := if byTactic.isEmpty then e else mark byTactic e
  let mut proved : Std.HashMap Expr (Array ProvedGoal) := {}
  for (goal, kind) in tactics do
    let some value := mctx.eAssignment.find? goal | continue
    let proof := (instantiateMVarsCore mctx value).1
    if !(proof.isApp || proof.isLambda) || proof.hasExprMVar || !proof.hasFVar then continue
    if (e.find? (goalOfProof? · == some goal)).isSome then continue
    let ((shape, _), _) := (markUnderBinders {} proof).run {}
    proved := proved.insert shape ((proved[shape]?.getD #[]).push { goal, kind, proof })
  if proved.isEmpty then return e
  return ((markUnderBinders proved e).run {}).1.2
where
  /-- What several tactics proved has more parts by tactics inside. -/
  mark (byTactic : Std.HashMap Expr (Name × MVarId)) (e : Expr) : Expr := e.replace fun e =>
    match tacticOfProof? e, byTactic[e]? with
    | some kind, _ => if kind != ``Lean.Parser.Term.byTactic then some e else
      some (markMethod kind (inside byTactic e.consumeMData) (goalOfProof? e))
    | none, some (kind, goal) => some <| markMethod kind (goal? := goal) <|
      if kind == ``Lean.Parser.Term.byTactic then inside byTactic e else e
    | none, none => none
  inside (byTactic : Std.HashMap Expr (Name × MVarId)) (e : Expr) : Expr :=
    mkAppN e.getAppFn (e.getAppArgs.map (mark byTactic))

/-- Whether all that has been done for `g` is to leave it as one of the goals `left`. -/
private partial def isLeftAs (mctx : MetavarContext) (left : List MVarId) (g : MVarId) : Bool :=
  left.contains g || match mctx.eAssignment.find? g, mctx.dAssignment.find? g with
    | some e, _ => match e.consumeMData.getAppFn with
      | .mvar h => isLeftAs mctx left h
      | _ => false
    | none, some d => isLeftAs mctx left d.mvarIdPending
    | none, none => false

/-- Inspect `mctxAfter` for any assignment to `mvarId` expanded to the `goalsAfter` frontier. -/
private def inspectStepAssignment (mctxAfter : MetavarContext) (mvarId : MVarId)
    (goalsAfter : List MVarId := []) (tactics : ClosedBy := {}) : Option Expr × Array Name × Bool :=
  let stopAt : Std.HashSet MVarId := goalsAfter.foldl (init := {}) fun acc g => acc.insert g
  let raw? :=
    match mctxAfter.eAssignment.find? mvarId with
    | some e => some e
    | none =>
      (mctxAfter.dAssignment.find? mvarId).bind fun da =>
        mctxAfter.eAssignment.find? da.mvarIdPending
  match raw? with
  | some e =>
    let exp := expandProof mctxAfter stopAt (tactics.erase mvarId) e
    let consts := exp.getUsedConstants
    (some exp, consts, exp.hasSorry || consts.contains ``sorryAx)
  | none => (none, #[], false)

/-- Find the declaration names introduced by a command `InfoTree`. -/
def findCommandDeclNames (tree : InfoTree) (env : Environment) : Array Name :=
  let raw := tree.collectNodesBottomUp fun _ info _ acc =>
    match info with
    | .ofTermInfo ti =>
      if ti.isBinder then
        match ti.expr.consumeMData with
        | .const c _ =>
          if env.contains c && !acc.contains c then c :: acc else acc
        | _ => acc
      else acc
    | _ => acc
  raw.reverse.toArray

private def collectAdmittedDeps (children : PersistentArray InfoTree) : Array Nat :=
  let merged := (collectCustomInfo AdmittedDependency children).foldl (init := #[]) fun a dep =>
    dep.stepIndices.foldl (init := a) fun b n => if b.contains n then b else b.push n
  merged.qsort (· < ·)

private def treeHasOpenByGoals (tree : InfoTree) : Bool :=
  let openList := tree.collectNodesBottomUp fun _ info _ acc =>
    match info with
    | .ofTacticInfo ti =>
      if ti.stx.getKind == `Lean.Parser.Term.byTactic && !ti.goalsAfter.isEmpty then
        true :: acc
      else acc
    | _ => acc
  !openList.isEmpty

private def sortAndIndexSteps' (steps : Array ExtractedStep) : Array ExtractedStep :=
  let sorted := (steps.toList.mergeSort fun a b =>
    a.span.startLine < b.span.startLine ||
    (a.span.startLine == b.span.startLine && a.span.startChar ≤ b.span.startChar)).toArray
  sorted.mapIdx fun i s => { s with idx := i }

/-- The steps of a proof or of a section, in order. A fact that is used up in one of them stays if a later one names it. -/
private def sortAndIndexSteps (steps : Array ExtractedStep) : Array ExtractedStep :=
  let steps := sortAndIndexSteps' steps
  steps.mapIdx fun i step => match step.keepingAll? with
    | none => step
    | some (names, keepingAll) =>
      let words := (steps.extract (i + 1)).flatMap fun later =>
        (later.recordedLeanTactics.push later.rawSource).flatMap fun text => ((text.split fun c => !isIdRest c).toStringList.toArray)
      if names.any fun x => words.contains x.toString then { step with recordedLeanTactics := #[keepingAll], keepingAll? := none } else step

private partial def treeHasInfo (pred : Info → Bool) (trees : PersistentArray InfoTree) : Bool :=
  trees.any fun t =>
    match t with
    | .context _ c => treeHasInfo pred (PersistentArray.empty.push c)
    | .node info cs => pred info || treeHasInfo pred cs
    | .hole _ => false

/-- Kind of the check appended to every English proof block; it is not a step of its own. -/
private def endOfProofCheckKind : SyntaxNodeKind := `Distill.English.dtEndOfProofCheck

/-- The checks at the end of the English proofs in `tree`: for each, whether it left a goal open. -/
private def endsOfProof (tree : InfoTree) : List Bool :=
  tree.collectNodesBottomUp fun _ info _ acc => match info with
    -- What is routine at the end is proved there, and what is not is left out with `sorry`.
    | .ofTacticInfo ti =>
      if !ti.stx.isOfKind endOfProofCheckKind then acc else
        (ti.goalsBefore.any fun g =>
          let pf := (instantiateMVarsCore ti.mctxAfter (.mvar g)).1
          pf.hasSorry || pf.hasExprMVar) :: acc
    | _ => acc

/-- The end-of-proof check as a step, standing in for the proof of an `example` with no steps so
that it is still reported (as unfinished) rather than silently dropped. -/
private def endOfProofAsStep? (tree : InfoTree) : Option ExtractedStep :=
  (tree.collectNodesBottomUp fun ctx info _ acc =>
    match info with
    | .ofTacticInfo ti =>
      if !ti.stx.isOfKind endOfProofCheckKind then acc
      else
        let span := (syntaxRpcSpan? ctx.fileMap ti.stx).getD
          { startLine := 0, startChar := 0, endLine := 0, endChar := 0 }
        { idx := 0, rawSource := "", stxKind := endOfProofCheckKind, span, sourceMode := .english
          ctx, mctxBefore := ti.mctxBefore, mctxAfter := ti.mctxAfter
          goalsBefore := ti.goalsBefore, goalsAfter := ti.goalsAfter } :: acc
    | _ => acc).head?

/-- `| succ n ih =>` in `induction … with`. -/
private def isAlternative (stx : Syntax) : Bool :=
  stx.isOfKind nullKind && stx[0].getArgs.any (·.isOfKind ``Lean.Parser.Tactic.inductionAltLHS)

/-- The goals of the alternatives after `with`, and the part of the tactic before them. -/
private partial def alternativesIn (children : PersistentArray InfoTree) :
    Array MVarId × Option Syntax :=
  children.foldl (init := (#[], none)) fun (goals, head?) t => match t with
    | .context _ t => join (goals, head?) (alternativesIn (PersistentArray.empty.push t))
    | .hole _ => (goals, head?)
    | .node info inner => match info with
      | .ofTacticInfo ti =>
        if isAlternative ti.stx then (goals ++ (ti.goalsBefore.head?.toArray), head?)
        else if ti.stx.isOfKind nullKind then
          join (goals, head? <|> some ti.stx) (alternativesIn inner)
        else (goals, head?)
      | _ => join (goals, head?) (alternativesIn inner)
where join (a b : Array MVarId × Option Syntax) := (a.1 ++ b.1, a.2 <|> b.2)

/-- The Lean of a block such as `· Let x ∈ A. …`, which is itself Lean, if there is English in it. -/
private def leanOfBlock (fm : FileMap) (block : Syntax) (steps : Array ExtractedStep) : Array String := Id.run do
  if !steps.any (!·.recordedLeanTactics.isEmpty) then return #[]
  let (some start, some first) := (block.getPos? (canonicalOnly := true), steps[0]?) | return #[]
  let inside := fm.ofPosition { line := first.span.startLine + 1, column := first.span.startChar }
  let opener := (String.Pos.Raw.extract fm.source start inside).trimAscii.toString
  -- What was written for an English step can be two tactics, one below the other. Lean that somebody wrote is one.
  let lines := steps.flatMap fun s => if !s.recordedLeanTactics.isEmpty then s.recordedLeanTactics else
    if s.sourceMode == .lean && !s.rawSource.isEmpty then #[s.rawSource.replace "\n" "\n  "] else #[]
  let body := "\n".intercalate lines.toList
  let body := body.replace "\n" "\n  "
  return #[if opener == "·" then s!"· {body}" else s!"{opener}\n  {body}"]

/-- Collect all atomic `ExtractedStep`s from an `InfoTree` using container recursion and
atomic-tactic pruning so internal macro expansions are not duplicated. -/
partial def extractAtomicSteps (tree : InfoTree) (fm : FileMap) (unconfirmed? : Option (IO.Ref Bool) := none) (details : Details := .ofAll) : IO (Array ExtractedStep) := do
  -- What is elaborated twice counts once, except in the parts of `t <;> s`: there `s` runs on every goal.
  let seenRef ← IO.mkRef ({} : Std.HashSet ((Nat × Nat × Nat × Nat) × List MVarId))
  let inPartsRef ← IO.mkRef false
  let rec visitInto
      (outRef : IO.Ref (Array ExtractedStep))
      (ctx? : Option ContextInfo) (t : InfoTree) : IO Unit := do
    match t with
    | .context pci child =>
      visitInto outRef (pci.mergeIntoOuter? ctx?) child
    | .hole _ => pure ()
    | .node info children =>
      match info, ctx? with
      | .ofTacticInfo ti, some ctx =>
        let k := ti.stx.getKind
        let isAltBranch := isAlternative ti.stx || k == `null && (syntaxSourceString ti.stx).startsWith "| "
        if isBranchContainerKind k || isAltBranch then
          let span? := syntaxRpcSpan? fm ti.stx
          if let some span := span? then
            let key := (spanKey span, if ← inPartsRef.get then ti.goalsBefore else [])
            let seen ← seenRef.get
            if !seen.contains key then
              seenRef.set (seen.insert key)
              let childRef ← IO.mkRef (#[] : Array ExtractedStep)
              for c in children do visitInto childRef ctx? c
              let childSteps := sortAndIndexSteps (← childRef.get)
              if !childSteps.isEmpty then
                let raw := syntaxSourceStringWithFile fm ti.stx
                let cur ← outRef.get
                outRef.set (cur.push {
                  idx := cur.size
                  rawSource := raw
                  stxKind := if isAltBranch then ``Lean.Parser.Tactic.case else k
                  stx := ti.stx
                  span
                  sourceMode := .lean
                  ctx
                  mctxBefore := ti.mctxBefore
                  mctxAfter := ti.mctxAfter
                  goalsBefore := ti.goalsBefore
                  goalsAfter := ti.goalsAfter
                  hasSorry := childSteps.any (·.hasSorry)
                  children := childSteps
                  recordedLeanTactics := leanOfBlock fm ti.stx childSteps
                })
            else
              for c in children do visitInto outRef ctx? c
          else
            for c in children do visitInto outRef ctx? c
        else if isContainerTacticKind k ||
          (k.toString.endsWith "dtSentence" && children.any fun c =>
            match c with
            | .node (.ofTacticInfo cti) _ => isEnglishTacticKind cti.stx.getKind
            | .context _ (.node (.ofTacticInfo cti) _) => isEnglishTacticKind cti.stx.getKind
            | _ => false) then
          for c in children do visitInto outRef ctx? c
        else if k == endOfProofCheckKind then
          -- What the end of a proof adds, such as why a counterexample is one, belongs to the last step.
          let more := (collectOwnCustomInfo RecordedLeanTactic fm {} children).flatMap (·.tactics)
          -- Whether there are any decides what the last step is, so nobody has to ask for them.
          let { steps := own, .. } ← (collectDetails fm {} children).2
          unless more.isEmpty && own.isEmpty do
            outRef.modify fun steps => match steps.back? with
              | some last => steps.pop.push { last with
                  recordedLeanTactics := last.recordedLeanTactics ++ more
                  -- Code view shows the steps of a section and this around them.
                  leanFrame? := last.leanFrame?.map fun frame => { frame with closer := frame.closer ++ more.flatMap fun line => (line.splitOn "\n").toArray }
                  generatedChildren := if last.detailsOnDemand?.isSome then #[] else last.generatedChildren ++ own
                  detailsOnDemand? := last.detailsOnDemand?.map fun find => return { ← find with steps := (← find).steps ++ own }
                  mctxAfter := ti.mctxAfter, goalsAfter := ti.goalsAfter }
              | none => steps
        else if let some span := syntaxRpcSpan? fm ti.stx then
          let raw := syntaxSourceStringWithFile fm ti.stx
          let isByWrapper :=
            k == ``Lean.Parser.Term.byTactic || raw.isEmpty || raw == "by" ||
            raw.startsWith "by " || raw.startsWith "by\n" || raw.startsWith "by\t"
          if isByWrapper then
            for c in children do visitInto outRef ctx? c
          -- A symbol alone, such as `<;>` or the end of `rw […] at h ⊢`, is no step.
          else if !ti.stx.isAtom then
            let key := (spanKey span, if ← inPartsRef.get then ti.goalsBefore else [])
            let seen ← seenRef.get
            if !seen.contains key then
              seenRef.set (seen.insert key)
              let mode : StepSourceMode := if isEnglishTacticKind k then .english else .lean
              -- The step of `cases … with` is only to consider them. Each is a step of its own.
              let (alternatives, head?) :=
                if mode == .lean then alternativesIn children else (#[], none)
              let hasAlternatives := !alternatives.isEmpty
              -- `| zero => ?_` leaves its case for later, and then the hole is the case. If all of them do, they are part of this step.
              let begun := alternatives.toList.filter (!isLeftAs ti.mctxAfter ti.goalsAfter ·)
              let goalsAfter := begun ++ ti.goalsAfter
              let raw := match head? with
                | some head => if !begun.isEmpty then syntaxSourceStringWithFile fm head else raw
                | none => raw
              let span := match head?.bind (syntaxRpcSpan? fm) with
                | some s => if !begun.isEmpty then s else span
                | none => span
              let (assigned?, consts, assignSorry) :=
                match ti.goalsBefore.head? with
                | some g => inspectStepAssignment ti.mctxAfter g goalsAfter (closedBy children)
                | none => (none, #[], false)
              -- For `have ... := by ...` and English goal steps, also collect nested sub-tactics
              -- into `children`.
              let mut nestedChildren : Array ExtractedStep := #[]
              -- The header of an indented section owns its steps, even when all of them are Lean.
              let hasNestedEnglish :=
                mode == .english && (k == `Distill.English.dsSentence ||
                treeHasInfo (fun
                  | .ofTacticInfo cti => isEnglishTacticKind cti.stx.getKind
                  | _ => false) children)
              let hasNestedTac := treeHasInfo (fun
                | .ofTacticInfo cti => cti.stx.getKind == `Lean.Parser.Term.byTactic
                | _ => false) children
              let hasSubTacticSeq :=
                hasNestedTac ||
                treeHasInfo (fun
                  | .ofTacticInfo cti =>
                    cti.stx.getKind == ``Lean.Parser.Tactic.tacticSeq ||
                    cti.stx.getKind == ``Lean.Parser.Tactic.tacticSeq1Indented
                  | _ => false) children
              let hasTerm := treeHasInfo (fun
                | .ofTermInfo tmi => (tmi.stx.getPos? (canonicalOnly := true)).isSome
                | _ => false) children
              let isHaveOrLetAssign :=
                (assigned?.map fun e =>
                  match e.consumeMData with
                  | .app (.lam _ _ _ _) _ | .letE _ _ _ _ _ => true
                  | _ => false).getD false
              if hasNestedEnglish || (mode == .lean && hasSubTacticSeq && isHaveOrLetAssign && !hasAlternatives) then
                let childRef ← IO.mkRef (#[] : Array ExtractedStep)
                for c in children do visitInto childRef ctx? c
                nestedChildren := sortAndIndexSteps (← childRef.get)
              let isCombined := k == ``Lean.Parser.Tactic.«tactic_<;>_»
              let mut inside : Array ExtractedStep := #[]
              if mode == .lean && nestedChildren.isEmpty && (hasNestedTac || isCombined) then
                let (seen, inParts) := (← seenRef.get, ← inPartsRef.get)
                let insideRef ← IO.mkRef (#[] : Array ExtractedStep)
                inPartsRef.set (inParts || isCombined)
                for c in children do visitInto insideRef ctx? c
                inPartsRef.set inParts
                seenRef.set seen
                inside ← insideRef.get
              let hasSorry :=
                assignSorry || raw == "sorry" || raw == "admit" ||
                raw.startsWith "sorry " || nestedChildren.any (·.hasSorry)
              let childSpans := nestedChildren.foldl
                (init := ({} : Std.HashSet (Nat × Nat × Nat × Nat))) fun acc c =>
                  acc.insert (c.span.startLine, c.span.startChar, c.span.endLine, c.span.endChar)
              let (recTactics, leanFrame?) :=
                if mode == .english then
                  collectRecordedLeanTactics ctx.env fm childSpans nestedChildren children
                else (#[], none)
              let isWhole := nestedChildren.isEmpty && leanFrame?.isNone && !hasSorry && !recTactics.isEmpty
              let (recTactics, keepingAll?) ← if !isWhole then pure (recTactics, none) else do
                let text := "\n".intercalate recTactics.toList
                if (text.splitOn "sorry").length > 1 then pure (recTactics, none) else
                  let shown? ← shownLean? ctx ti.mctxBefore ti.mctxAfter ti.goalsBefore goalsAfter text unconfirmed? (isRead := !(details matches .ofNone))
                  -- Nothing is left out in silence.
                  let some shown := shown? | pure (#[s!"{unsaidStep}{" ".intercalate ((raw.split Char.isWhitespace).toStringList.filter (!·.isEmpty))}"], none)
                  pure (if shown.text == text then recTactics else #[shown.text], shown.keepingAll?.map (shown.usedUp, ·))
              let (later?, find) := collectDetails fm childSpans children
              -- A detail that says the sentence again explains nothing.
              let isNews (detail : InteractiveStep) := onlyWords (detail.englishSource?.getD "") != onlyWords raw
              let find := (fun found => { found with steps := found.steps.filter isNews }) <$> find
              let isLater := later?.isSome && mode == .english && !details.areOf span (!nestedChildren.isEmpty)
              let { steps := generatedChildren, proofs := generatedProofs, claims } ← if isLater then pure {} else find
              let cur ← outRef.get
              outRef.set (cur.push {
                idx := cur.size
                rawSource := raw
                written := if mode == .english then writtenText ctx.env fm ti.stx raw else #[]
                stxKind := k
                stx := ti.stx
                span
                sourceMode := mode
                ctx
                mctxBefore := ti.mctxBefore
                mctxAfter := ti.mctxAfter
                goalsBefore := ti.goalsBefore
                goalsAfter
                hasAlternatives
                assignedExpr? := assigned?
                usedConstants := consts
                hasSorry
                children := nestedChildren
                parts := if isCombined then inside else #[]
                nested := if isCombined then #[] else inside
                generatedChildren
                detailsOnDemand? := if isLater then some find else none
                detailsAbout := if isLater then later?.getD #[] else #[]
                generatedProofs
                generatedClaims := claims.flatMap (·.claims)
                onlyClaims? := (collectOwnCustomInfo OnlyClaims fm childSpans children).back?.map (·.claims)
                recordedLeanTactics := recTactics
                keepingAll?
                leanFrame?
                admittedDeps := collectAdmittedDeps children
                isCaseHeading := !(collectOwnCustomInfo CaseHeading fm childSpans children).isEmpty
                caseSaidAs? := (collectOwnCustomInfo CaseInOtherWords fm childSpans children)[0]?.map (·.said)
                hasTermInfo := hasTerm
                hasNestedTactic := hasNestedTac
              })
              if hasAlternatives then for c in children do visitInto outRef ctx? c
            pure ()
        else
          for c in children do visitInto outRef ctx? c
      | _, _ =>
        for c in children do visitInto outRef ctx? c
  let rootRef ← IO.mkRef (#[] : Array ExtractedStep)
  visitInto rootRef none tree
  return sortAndIndexSteps (← rootRef.get)

/-- The proofs in a command that are not a single `by`, such as `⟨by omega, h⟩`, the fields after
`where`, or one proof for each pattern. -/
private partial def termProofs (stx : Syntax) : Array Syntax :=
  if stx.isOfKind ``Lean.Parser.Command.declValSimple then
    if stx[1].isOfKind ``Lean.Parser.Term.byTactic then #[] else #[stx[1]]
  else if stx.isOfKind ``Lean.Parser.Command.whereStructInst ||
    stx.isOfKind ``Lean.Parser.Command.declValEqns then #[stx]
  else stx.getArgs.flatMap termProofs

/-- The goal of `termAsStep?`. -/
def termGoal : MVarId := ⟨`_distill_term⟩

/-- A term with tactics inside, as the step `exact term`. The tactics alone are not the proof.
`steps` are the places of the tactics. -/
private def termAsStep? (tree : InfoTree) (fm : FileMap) (term : Syntax) (steps : Array RpcSpan) :
    Option ExtractedStep := do
  let span ← syntaxRpcSpan? fm term
  let isInside (stx : Syntax) := (syntaxRpcSpan? fm stx).any (RpcSpan.contains span)
  -- Tactics run last, so only the last of them knows every proof.
  let after := tree.collectNodesBottomUp fun _ info _ acc => match info with
    | .ofTacticInfo ti => if isInside ti.stx then (((ti.stx.getPos?.getD 0).byteIdx, ti.mctxAfter) :: acc) else acc
    | _ => acc
  let states := (after.toArray.qsort (·.1 > ·.1)).map (·.2) ++ (commandContext? tree).toArray.map (·.mctx)
  -- The outermost term that has all of them inside.
  let (ctx, info) ← (tree.collectNodesBottomUp fun ctx info _ acc => match info with
    | .ofTermInfo ti =>
      -- One proof for each pattern becomes a `fun` that has no place in the file.
      let isWhole := if steps.isEmpty || term.isOfKind ``Lean.Parser.Command.declValEqns then
          ti.lctx.any (·.isAuxDecl) else
        (syntaxRpcSpan? fm ti.stx).any (fun s => steps.all (RpcSpan.contains s))
      if !ti.isBinder && ti.expectedType?.isSome && isWhole then (ctx, ti) :: acc else acc
    | _ => acc).head?
  let type ← info.expectedType?
  let closed := closedBy (PersistentArray.empty.push tree)
  -- A hole is not a proof of what it stands for.
  let (mctx, proof) ← (states.push ctx.mctx).findSome? fun mctx => do
    let proof := expandProof mctx {} closed info.expr
    guard !proof.hasExprMVar
    return (mctx, proof)
  let goal := termGoal
  let mctx := mctx.addExprMVarDecl goal .anonymous info.lctx #[] (instantiateMVarsCore mctx type).1
  return {
    idx := 0, rawSource := syntaxSourceStringWithFile fm term, stxKind := term.getKind, span
    sourceMode := .lean, ctx, mctxBefore := mctx, mctxAfter := { mctx with eAssignment := mctx.eAssignment.insert goal proof }
    goalsBefore := [goal], goalsAfter := [], assignedExpr? := some proof
    hasSorry := proof.hasSorry, hasTermInfo := true }

/-- The `example` that a command is, and its proof if that is a term. An `example` has no name in the environment,
so what was written is the only way to know where it is and what proves it. -/
private def writtenExample? (tree : InfoTree) (fm : FileMap) : Option (RpcSpan × Option Syntax) := do
  let command ← (tree.collectNodesBottomUp fun _ info _ acc => match info with
    | .ofCommandInfo ci => ci.stx :: acc
    | _ => acc).findSome? findExample?
  return (← syntaxRpcSpan? fm command, (termProofs command)[0]?)
where
  findExample? (stx : Syntax) : Option Syntax :=
    stx.find? fun stx => stx.isOfKind ``Parser.Command.declaration && stx[1].isOfKind ``Parser.Command.example

/-- Put each term proof that has tactics inside in the place of their steps. -/
private def withTermProofs (tree : InfoTree) (fm : FileMap) (steps : Array ExtractedStep) :
    Array ExtractedStep := Id.run do
  let some command := (tree.collectNodesBottomUp fun _ info _ acc => match info with
    | .ofCommandInfo ci => ci.stx :: acc
    | _ => acc).head? | return steps
  let mut steps := steps
  for term in termProofs command do
    let some span := syntaxRpcSpan? fm term | continue
    let (inside, others) := steps.partition (RpcSpan.contains span ·.span)
    let some first := inside[0]? | do
      -- Lean compiles a proof by recursion to something else. This is what was written.
      let some whole := termAsStep? tree fm term #[] | continue
      let some goal := whole.mctxBefore.findDecl? termGoal | continue
      let isRecursive := whole.assignedExpr?.any fun e => (e.find? fun e =>
        e.isFVar && (goal.lctx.find? e.fvarId!).any (·.isAuxDecl)).isSome
      if isRecursive then steps := sortAndIndexSteps (others.push whole)
    -- If the whole cannot be found, say so: what the tactics prove is not what is claimed.
    let whole := (termAsStep? tree fm term (inside.map (·.span))).getD { first with
      rawSource := syntaxSourceStringWithFile fm term, stxKind := term.getKind, span
      goalsBefore := [], goalsAfter := [], assignedExpr? := none, children := #[]
      hasTermInfo := false }
    steps := sortAndIndexSteps (others.push { whole with hasSorry := inside.any (·.hasSorry), nested := inside })
  return steps

/-- Compute the 0-based `RpcSpan` of a declaration from `declRangeExt` or fallback to steps. -/
private def declRpcSpan
    (env : Environment) (declName : Name) (steps : Array ExtractedStep) : RpcSpan :=
  match declRangeExt.find? (asyncMode := .local) env declName with
  | some r =>
    { startLine := r.range.pos.line - 1
      startChar := r.range.charUtf16
      endLine := r.range.endPos.line - 1
      endChar := r.range.endCharUtf16 }
  | none =>
    match steps[0]? with
    | some first =>
      let last := steps.back?.getD first
      { startLine := first.span.startLine
        startChar := first.span.startChar
        endLine := last.span.endLine
        endChar := last.span.endChar }
    | none => { startLine := 0, startChar := 0, endLine := 0, endChar := 0 }

/-- Determine whether a declaration name is a compiler-generated auxiliary/projection/instance
that should not be emitted as a standalone user declaration. -/
private def isAuxiliaryDeclName (env : Environment) (declName : Name) : Bool :=
  let s := declName.toString
  let last := match declName with | .str _ str => str | _ => ""
  let isDerivedInst :=
    last.startsWith "instDecidable" || last.startsWith "instBEq" ||
    last.startsWith "instRepr" || last.startsWith "instInhabited"
  let isMacroDef :=
    match env.find? declName with
    | some (.defnInfo _) =>
      -- Skip `@[app_unexpander]` / `Macro` / `TermElab` / `CommandElab` helper defs
      let tyStr := toString (env.find? declName |>.map (·.type) |>.getD (mkSort Level.zero))
      (tyStr.splitOn "Unexpander").length > 1 ||
      (tyStr.splitOn "Macro").length > 1 ||
      (tyStr.splitOn "ParserDescr").length > 1 ||
      last.startsWith "unexpand" ||
      Meta.isInstanceCore env declName
    | _ => false
  s.startsWith "_" || last.startsWith "_" ||
  last == "mk" || last == "rec" || last == "recOn" || last == "casesOn" ||
  last == "noConfusion" || last == "noConfusionType" || last == "brecOn" ||
  last == "below" || last == "ibelow" || last == "binductionOn" ||
  last == "sizeOf_spec" || last == "inj" || last == "injEq" ||
  -- `instance : IsTrans α r` is a theorem, although nobody has given it a name.
  (Meta.isInstanceCore env declName && !(env.find? declName matches some (.thmInfo _))) ||
  isDerivedInst ||
  env.isProjectionFn declName ||
  isMacroDef

/-- The text of a command, without the comments below it, which are not part of it. -/
private def commandText (stx : Syntax) : String :=
  (stx.unsetTrailing.reprint.getD "").trimAscii.toString

/-- Detect notations declared via standalone `notation`/`infix`/`infixl`/`infixr`/`prefix`/`postfix`
commands or typeclass `instance` declarations in a command `InfoTree`. -/
def extractFileNotations (tree : InfoTree) : Array (Name × NotationEntry) := Id.run do
  let some ctx := commandContext? tree | return #[]
  let env := ctx.env
  let mut out : Array (Name × NotationEntry) := #[]
  -- (a) Typeclass instances implementing notation classes (e.g. `instance : Inter (Set α)`)
  let declNames := findCommandDeclNames tree env
  for dn in declNames do
    if let some hit := detectInstanceNotation? env dn then
      out := out.push hit
  -- (b) Standalone `infix`/`infixl`/`infixr`/`prefix`/`postfix`/`notation` commands
  let cmdNodes := tree.collectNodesBottomUp fun _ info _ acc =>
    match info with
    | .ofCommandInfo ci => ci.stx :: acc
    | _ => acc
  for stx in cmdNodes do
    let raw := commandText stx
    let fixity? : Option String :=
      if raw.startsWith "infixl" || raw.startsWith "infixr" || raw.startsWith "infix " ||
         raw.startsWith "scoped infix" || raw.startsWith "local infix" then
        some "infix"
      else if raw.startsWith "prefix" || raw.startsWith "scoped prefix" ||
              raw.startsWith "local prefix" then
        some "prefix"
      else if raw.startsWith "postfix" || raw.startsWith "scoped postfix" ||
              raw.startsWith "local postfix" then
        some "postfix"
      else if raw.startsWith "notation" || raw.startsWith "scoped notation" ||
              raw.startsWith "local notation" then
        some "constant"
      else none
    if let some fixity := fixity? then
      -- Extract first quoted string literal as symbol and target constant after `=>`
      let qParts := raw.splitOn "\""
      if qParts.length >= 3 then
        let sym := qParts[1]!.trimAscii.toString
        let arrowParts := raw.splitOn "=>"
        if arrowParts.length >= 2 && !sym.isEmpty then
          let rhs := (arrowParts.getLast!).trimAscii.toString
          let rhsHead := (rhs.splitOn " ").headD ""
          let targetName := rhsHead.toName
          if !targetName.isAnonymous then
            let latex := (getLatexOverride? env targetName).getD (deriveDefaultLatex sym)
            out := out.push (targetName, {
              declName := targetName.toString
              symbol := sym
              latex
              fixity
              precedence := 65
              headConst? := some targetName.toString
              isTemplate := hasTemplatePlaceholder latex
            })
  return out

/-- Combine `DistillDeclMeta` spans with `declRangeExt` fallback to obtain a declaration's full
0-based `RpcSpan`. -/
private def resolveDeclSpan
    (meta? : Option DistillDeclMeta) (baseSpan : RpcSpan) (minStart : Bool) : RpcSpan :=
  match meta? with
  | some m =>
    let endL :=
      match m.bodySpan? with
      | some bs => max m.headerSpan.endLine bs.endLine
      | none => max baseSpan.endLine m.headerSpan.endLine
    let endC :=
      match m.bodySpan? with
      | some bs => bs.endChar
      | none => baseSpan.endChar
    let startL :=
      if minStart then min baseSpan.startLine m.headerSpan.startLine else m.headerSpan.startLine
    { startLine := startL
      startChar := m.headerSpan.startChar
      endLine := endL
      endChar := endC }
  | none => baseSpan

/-- Whether a proof ends with something still to show. After the last sentence of an English proof comes a check that shows what
is routine, so what is open after the sentence itself does not matter there. -/
private def endsUnfinished (tree : InfoTree) (outerOpenGoals : Bool) (steps : Array ExtractedStep) : Bool :=
  let ends := endsOfProof tree
  outerOpenGoals || ends.any id || (ends.isEmpty && steps.back?.any (!·.goalsAfter.isEmpty))

/-- Where `:=` is and the term after it, for a declaration in `span` that a term proves. A term can have `by` in
it, and is still not a proof with steps. A header, its proof and other
commands can be on one line, so whoever edits the header has to know where it ends. -/
private partial def termProofSpans? (tree : InfoTree) (fm : FileMap) (span : RpcSpan) : Option (RpcSpan × RpcSpan) := do
  let commands := tree.collectNodesBottomUp fun _ info _ acc => match info with
    | .ofCommandInfo ci => ci.stx :: acc
    | _ => acc
  commands.firstM find
where
  find (stx : Syntax) : Option (RpcSpan × RpcSpan) := do
    if stx.isOfKind ``Parser.Command.declValSimple then
      guard !(stx[1].isOfKind ``Parser.Term.byTactic)
      let assign ← syntaxRpcSpan? fm stx[0]
      let term ← syntaxRpcSpan? fm stx[1]
      guard (RpcSpan.contains span assign && RpcSpan.contains span term)
      return (assign, term)
    stx.getArgs.firstM find

/-- The syntax of the declaration in `span`. -/
private partial def declarationAt (tree : InfoTree) (fm : FileMap) (span : RpcSpan) : Array Syntax :=
  let commands := tree.collectNodesBottomUp fun _ info _ acc => match info with
    | .ofCommandInfo ci => ci.stx :: acc
    | _ => acc
  commands.toArray.flatMap find
where
  find (stx : Syntax) : Array Syntax :=
    if stx.isOfKind ``Parser.Command.declaration then
      if (syntaxRpcSpan? fm stx).any (RpcSpan.contains · span) then #[stx] else #[]
    else stx.getArgs.flatMap find

private def placesOf (fm : FileMap) (at_ : Array String.Pos.Raw) : Array SourcePlace :=
  (at_.map fun p => let p := fm.utf8PosToLspPos p; { line := p.line, character := p.character : SourcePlace }).foldl
    (init := #[]) fun out p => if out.contains p then out else out.push p

/-- The documentation, attributes and modifiers of a declaration in Lean, and its name and variables, as written. -/
private def writtenDetails (tree : InfoTree) (fm : FileMap) (span : RpcSpan) : WrittenModifiers × String × Array String :=
  match (declarationAt tree fm span)[0]? with
  | none => ({}, "", #[])
  | some stx =>
    let text (s : Syntax) := ((s.unsetTrailing.reprint).getD "").trimAscii.toString
    let oneLine (s : String) := " ".intercalate ((s.split Char.isWhitespace).toStringList.filter (!·.isEmpty))
    let attributes := stx[0][1][0][1].getSepArgs.map (oneLine <| text ·)
    -- The English says its title.
    let attributes := attributes.filter (!·.startsWith "distill_name ")
    let keywords := (stx[0].getArgs.extract 2 7).map text |>.filter (!·.isEmpty)
    let id? := stx[1].find? (·.isOfKind ``Parser.Command.declId)
    let binders := (stx[1].find? fun s => s.isOfKind ``Parser.Command.declSig || s.isOfKind ``Parser.Command.optDeclSig).map (·[0].getArgs)
    let doc := text stx[0][0]
    ({ doc? := if doc.isEmpty then none else some doc, attributes, keywords }, (id?.map (text ·[0])).getD "", (binders.getD #[]).map (oneLine <| text ·))

/-- What follows a word on its line and is no word of Lean: a comment. -/
private def commentsAfter (tree : InfoTree) (fm : FileMap) (span : RpcSpan) : Array SourcePlace :=
  placesOf fm <| (declarationAt tree fm span).flatMap fun stx => Id.run do
    let mut found := #[]
    for part in stx.topDown do
      let info := match part with | .atom info _ | .ident info .. => info | _ => .none
      let .original _ _ trailing _ := info | continue
      let rest := trailing.toString.toList.takeWhile (· != '\n')
      let blank := rest.takeWhile Char.isWhitespace
      if blank.length < rest.length then
        found := found.push <| blank.foldl (init := trailing.startPos) fun p c => p + c
    return found

/-- The comments in the text between two words of Lean -/
private partial def commentsIn (text : String) : List String := go text.toList []
where
  go : List Char → List String → List String
    | '-' :: '-' :: rest, found =>
      go (rest.dropWhile (· != '\n')) ((String.ofList ('-' :: '-' :: rest.takeWhile (· != '\n'))).trimAsciiEnd.toString :: found)
    | '/' :: '-' :: rest, found =>
      let (inside, rest) := block rest 1 ['-', '/']
      go rest (String.ofList inside.reverse :: found)
    | _ :: rest, found => go rest found
    | [], found => found.reverse
  /-- Up to the end of the comment. There can be comments in it. -/
  block : List Char → Nat → List Char → List Char × List Char
    | '-' :: '/' :: rest, depth, seen => if depth == 1 then ('/' :: '-' :: seen, rest) else block rest (depth - 1) ('/' :: '-' :: seen)
    | '/' :: '-' :: rest, depth, seen => block rest (depth + 1) ('-' :: '/' :: seen)
    | c :: rest, depth, seen => block rest depth (c :: seen)
    | [], _, seen => (seen, [])

/-- Where the fields of a structure or the rules of an inductive type start, with their names. -/
private def startsOfMembers (stx : Syntax) : Array (String.Pos.Raw × String) := Id.run do
  let kinds := [``Parser.Command.structSimpleBinder, ``Parser.Command.structExplicitBinder, ``Parser.Command.structImplicitBinder,
    ``Parser.Command.structInstBinder, ``Parser.Command.ctor]
  let mut out := #[]
  for part in stx.topDown do
    if !kinds.contains part.getKind then continue
    if let (some start, some name) := (part.getPos?, part.find? (·.isIdent)) then
      out := out.push (start, toString name.getId.eraseMacroScopes)
  return out

/-- The comments between the first word of the declaration in `span` and the end of its `header`. One that ends a line is about that line, and
one in a line of its own is about what comes next. -/
private def commentsOfHeader (tree : InfoTree) (fm : FileMap) (span header : RpcSpan) : Array (Option String × String) :=
  (declarationAt tree fm span).flatMap fun stx => Id.run do
    let members := startsOfMembers stx
    let mut found := #[]
    let stop? := stx.getTailPos?
    for part in stx.topDown do
      let info := match part with | .atom info _ | .ident info .. => info | _ => .none
      let .original _ _ trailing stop := info | continue
      let place := fm.utf8PosToLspPos stop
      if place.line > header.endLine || (place.line == header.endLine && place.character > header.endChar) then continue
      -- What comes after the header is not in it, and the page keeps it.
      if some stop == stop? || (place.line == header.endLine && place.character == header.endChar) then continue
      let line := (trailing.toString.toList.takeWhile (· != '\n')).length
      let onLine := (commentsIn (String.ofList (trailing.toString.toList.take line))).length
      for (comment, i) in (commentsIn trailing.toString).toArray.zipIdx do
        let isHere := i < onLine
        let before := (members.filter (·.1 < stop)).back?
        let after := members.find? (stop ≤ ·.1)
        let member? := if isHere then before else after <|> before
        found := found.push (member?.map (·.2), comment)
    return found

/-- Whether the command is in English and Lean could not read all of it. -/
private def hasUnreadEnglish (tree : InfoTree) : Bool :=
  (tree.collectNodesBottomUp fun _ info _ acc => match info with
    | .ofCommandInfo ci => ci.stx :: acc
    | _ => acc).any fun stx => (`Distill.English).isPrefixOf stx.getKind && stx.hasMissing

/-- The steps in `span` that can start a line of their own: those of a sequence, and the alternatives of a
case split. Something after the sequence, such as a closing parenthesis, would be left behind, so then its
steps are not among them. The first step after a `·` belongs to it. -/
private partial def stepStarts (tree : InfoTree) (fm : FileMap) (span : RpcSpan) : Array SourcePlace :=
  placesOf fm <| (declarationAt tree fm span).flatMap fun stx => walk stx stx.getTailPos?
where
  walk (stx : Syntax) (ends : Option String.Pos.Raw) (afterBullet := false) : Array String.Pos.Raw :=
    if stx.isOfKind ``Parser.Tactic.tacticSeq1Indented then
      if stx.getTailPos? != ends then #[] else
      stx[0].getSepArgs.zipIdx.flatMap fun (step, i) =>
        (if afterBullet && i == 0 then #[] else step.getPos?.toArray) ++ walk step step.getTailPos?
    else if stx.isOfKind ``Parser.Tactic.inductionAlt then
      stx.getPos?.toArray ++ stx.getArgs.flatMap (walk · stx.getTailPos?)
    else
      let afterBullet := afterBullet || stx.isOfKind ``Lean.cdot
      stx.getArgs.flatMap (walk · ends afterBullet)

/-- Determine header origin, header span, body span, and `isTermProof` flag for a declaration. -/
private def resolveHeaderLayout (meta? : Option DistillDeclMeta)
    (outerBySpan? termSpans? : Option (RpcSpan × RpcSpan)) (span : RpcSpan)
    (defaultTerm : Bool) : StepSourceMode × Option RpcSpan × Option RpcSpan × Bool :=
  match meta? with
  | some m => (.english, some m.headerSpan, m.bodySpan?, defaultTerm)
  | none =>
    match termSpans?, outerBySpan? with
    | some (assign, term), _ =>
      (.lean, some { span with endLine := assign.endLine, endChar := assign.endChar }, some term, true)
    | none, some (bySp, seqSp) =>
      (.lean, some { span with endLine := bySp.endLine, endChar := bySp.endChar }, some seqSp, false)
    | none, none => (.lean, some span, none, defaultTerm)

/-- `intro; rename_i n` introduces `n`: a variable without a name of its own has the first one that a
later step gives it, from the start. -/
private partial def withLaterNames (steps : Array ExtractedStep) : Array ExtractedStep :=
  let names := steps.foldl named {}
  if names.isEmpty then steps else steps.map (rename names)
where
  /-- The variables that have no name in one goal of a step, and have one in another. -/
  named (names : Std.HashMap FVarId Name) (s : ExtractedStep) : Std.HashMap FVarId Name := Id.run do
    let mut names := s.children.foldl named names
    if s.sourceMode == .english then return names
    let some before := s.goalsBefore.head?.bind s.mctxBefore.findDecl? | return names
    for g in s.goalsAfter do
      let some after := s.mctxAfter.findDecl? g | continue
      -- Only a step that adds nothing gives names, and most add something.
      if after.lctx.numIndices != before.lctx.numIndices then continue
      for d in before.lctx do
        if !hasMadeUpName d || names.contains d.fvarId then continue
        if let some d' := after.lctx.find? d.fvarId then
          if !hasMadeUpName d' then names := names.insert d.fvarId d'.userName
    return names
  rename (names : Std.HashMap FVarId Name) (s : ExtractedStep) : ExtractedStep :=
    let fix (goals : List MVarId) (mctx : MetavarContext) : MetavarContext := goals.foldl (init := mctx) fun mctx g =>
      match mctx.findDecl? g with
      | none => mctx
      | some goal =>
        let lctx := names.fold (init := goal.lctx) fun lctx x name =>
          if (lctx.find? x).any hasMadeUpName then lctx.setUserName x name else lctx
        { mctx with decls := mctx.decls.insert g { goal with lctx } }
    { s with
      mctxBefore := fix s.goalsBefore s.mctxBefore, mctxAfter := fix (s.goalsBefore ++ s.goalsAfter) s.mctxAfter
      children := s.children.map (rename names) }

/-- The sentences of a statement that is written in English, with their formulas marked. -/
private partial def writtenStatement? (tree : InfoTree) (fm : FileMap) (env : Environment) : Option RichText := do
  let commands := tree.collectNodesBottomUp fun _ info _ acc => match info with
    | .ofCommandInfo ci => ci.stx :: acc
    | _ => acc
  let categories := (Parser.parserExtension.getState env).categories
  let isSentence (stx : Syntax) := [`distill_stmt_line, `distill_claim_line].any fun category =>
    (categories.find? category).any (·.kinds.contains stx.getKind)
  let rec sentences (stx : Syntax) : Array Syntax :=
    if isSentence stx then #[stx] else match stx with
      | .node _ kind args => (if kind == choiceKind then args.extract 0 1 else args).flatMap sentences
      | _ => #[]
  let first :: more := (sentences (← commands.head?)).toList | none
  let marked (stx : Syntax) := markFormulas env fm.source stx
  return more.foldl (init := marked first) fun out stx => out.push (.text "\n") ++ marked stx

/-- The line where each of `words` first is in a command, counted from the first line of the command. A
member can only be mentioned after it has been declared. Only a command that lists its members has such
lines: in any other definition, a word such as "distinct" can be the name of a law and is part of a sentence. -/
private def linesOfWords (tree : InfoTree) (fm : FileMap) (words : Array String) : Array (String × Nat) :=
  let commands := tree.collectNodesBottomUp fun _ info _ acc => match info with
    | .ofCommandInfo ci => ci.stx :: acc
    | _ => acc
  let found := do
    let stx ← commands.head?
    let first := (editorPosition fm (← stx.getPos? (canonicalOnly := true))).line
    let _ ← stx.find? fun s => [`Distill.English.distillStructureCmd, `Distill.English.distillInductiveCmd].contains s.getKind
    return words.filterMap fun word => do
      let token ← stx.find? fun
        | .atom _ s => s.trimAscii.toString == word
        | .ident _ _ n _ => n.eraseMacroScopes.toString == word
        | _ => false
      return (word, (editorPosition fm (← token.getPos? (canonicalOnly := true))).line - first)
  found.getD #[]

/-- Extract all declarations (`theorem`, `lemma`, `example`, `def`, `structure`, `inductive`)
and their atomic proof steps from one command `InfoTree`. -/
def extractTree (tree : InfoTree) (unconfirmed? : Option (IO.Ref Bool) := none) (details : Details := .ofAll) : IO (Array ExtractedDecl) := do
  let some ctx := commandContext? tree | return #[]
  -- Lean goes on with half a sentence, and puts something in the place of the rest. The page has the author's text then, and nothing else.
  if hasUnreadEnglish tree then return #[]
  let env := ctx.env
  let fm := ctx.fileMap
  let steps := withLaterNames (withTermProofs tree fm (← extractAtomicSteps tree fm unconfirmed? details))
  let outerOpenGoals := treeHasOpenByGoals tree
  -- That a step cannot be written as Lean (`unsaidStep`) is no doubt about the proof, which Lean has checked. The Lean view says it at that step.
  let outerCitationWarn := (← doubtIn? tree).isSome
  let declNames := findCommandDeclNames tree env
  let provenHere := steps.filterMap (·.ctx.parentDecl?)
  let distillMetas := collectDistillDeclMetas tree
  let outerBySpan? := findOuterByTacticSpan? tree fm
  let mut out : Array ExtractedDecl := #[]
  -- An instance that somebody wrote, and that `deriving` or another command did not make.
  let isInstanceCommand := declNames.size == 1 && (tree.collectNodesBottomUp fun _ info _ acc => match info with
    | .ofCommandInfo ci => ci.stx :: acc
    | _ => acc).any fun stx => (stx.isOfKind ``Parser.Command.declaration && stx[1].isOfKind ``Parser.Command.instance) ||
      stx.isOfKind `Distill.English.distillInstanceCmd
  let isInstanceOfOne (name : Name) := isInstanceCommand && Meta.isInstanceCore env name && (env.find? name matches some (.defnInfo _))
  for declName in declNames do
    let isInstance := isInstanceOfOne declName
    if declName.isAnonymous || (isAuxiliaryDeclName env declName && !isInstance) then
      continue
    if let some cinfo := env.find? declName then
      let meta? := distillMetas.find? (·.declName == declName)
      -- What a definition in English needs beside itself, such as a class for its operations, is a part of it.
      if meta?.isNone && distillMetas.any (·.headerOrigin == .english) then continue
      let role? : Option String :=
        match meta?.bind (·.role?) with
        | some r => some r
        | none =>
          match cinfo with
          | .thmInfo _ => some "theorem"
          | .defnInfo _ => some (if isInstance then "instance" else "definition")
          | .inductInfo _ =>
            if isStructure env declName then some "structure" else some "inductive"
          | .axiomInfo _ => some "axiom"
          | .opaqueInfo _ => some "opaque"
          | _ => none
      if let some role := role? then
        -- A name that a macro makes has a mark that nobody wrote.
        let title? := (findByDecl? env declName).map (·.phrase) <|>
          (if declName.hasMacroScopes then some (toString declName.eraseMacroScopes) else none)
        let baseSpan := declRpcSpan env declName steps
        let span := resolveDeclSpan meta? baseSpan false
        let isProofRole := role == "theorem" || role == "lemma" || role == "example"
        -- `@[to_additive]` makes a theorem without a proof of its own: the steps are for another one.
        let isGenerated := !provenHere.isEmpty && !provenHere.any fun proven =>
          proven == declName || declName.isPrefixOf proven || proven.isPrefixOf declName
        let declSteps :=
          if isGenerated then #[]
          else if isProofRole || !steps.isEmpty then
            steps.filter fun s =>
              s.span.startLine ≥ span.startLine && s.span.endLine ≤ span.endLine + 1
          else #[]
        let activeSteps := if isProofRole && declSteps.isEmpty && !isGenerated then steps else declSteps
        let defaultTerm := if meta?.isSome then !isProofRole else activeSteps.isEmpty
        let (headerOrigin, headerSpan?, bodySpan?, isTermProof) :=
          resolveHeaderLayout meta? outerBySpan? (if isProofRole then termProofSpans? tree fm span else none) span defaultTerm
        let (axioms, axiomsFailed) ←
          try
            let ax ← ctx.runMetaM {} (Lean.collectAxioms declName)
            pure (ax, false)
          catch _ => pure (#[], true)
        let disallowedRaw := axioms.filter fun ax => ax != ``sorryAx && !isAllowedAxiom ax
        let disallowedRaw :=
          if (cinfo matches .axiomInfo _) && !isAllowedAxiom declName &&
             !disallowedRaw.contains declName then
            disallowedRaw.push declName
          else disallowedRaw
        let disallowedAxioms := disallowedRaw.map toString
        let (hasSorry, hasOpenGoals) ←
          if isProofRole then
            let hs := axiomsFailed || axioms.contains ``sorryAx || activeSteps.any (·.hasSorry)
            let ho := endsUnfinished tree outerOpenGoals activeSteps
            pure (hs, ho)
          else
            let valSorry :=
              match cinfo.value? (allowOpaque := true) with
              | some v => v.hasSorry
              | none => false
            let hs := axiomsFailed || axioms.contains ``sorryAx || valSorry
            pure (hs, false)
        let attachedNotations := getNotationsForDecl env declName
        out := out.push {
          declName
          title?
          role
          span
          headerSpan?
          bodySpan?
          stepStarts := stepStarts tree fm span
          comments := commentsAfter tree fm span
          headerComments := if headerOrigin == .lean then commentsOfHeader tree fm span (headerSpan?.getD span) else #[]
          headerOrigin
          modifiers := if headerOrigin == .lean then (writtenDetails tree fm span).1 else (meta?.bind (·.modifiers?)).getD {}
          signature := (writtenDetails tree fm span).2
          isTermProof
          endsUnfinished := isProofRole && (endsOfProof tree).any id
          ctx
          declType := withoutLostHoles ctx cinfo.type
          proofTerm? := (cinfo.value? (allowOpaque := true)).map (withoutLostHoles ctx)
          madeFrom? := if isGenerated then provenHere[0]? else none
          steps := activeSteps
          hasSorry
          hasOpenGoals
          hasCitationWarning := outerCitationWarn
          disallowedAxioms
          axioms? := if axiomsFailed then none else some axioms
          attachedNotations
          -- What was written in English and has no Lean that says the same is shown in English.
          leanText? := if headerOrigin == .english then meta?.bind (·.leanText.get) else (
            if !isProofRole then
              (tree.collectNodesBottomUp fun _ info _ acc => match info with
                | .ofCommandInfo ci =>
                  (Faithful.ofAuthor ci.stx).toList ++ acc
                | _ => acc).head?
            else none)
          declBodyText? :=
            if !isProofRole then
              (tree.collectNodesBottomUp fun _ info _ acc => match info with
                | .ofCommandInfo ci =>
                  match extractDeclBodyText? fm ci.stx with | some b => b :: acc | none => acc
                | _ => acc).head?
            else none
          writtenStatement? := if headerOrigin == .english then writtenStatement? tree fm env else none
          memberLines := match headerOrigin, cinfo with
            | .english, .inductInfo ind =>
              let members := if isStructure env declName then getStructureFields env declName else
                ind.ctors.toArray.map fun c => .mkSimple c.getString!
              linesOfWords tree fm (#["where"] ++ members.map toString)
            | _, _ => #[]
        }
  -- Fallback for `example` (which has steps but no named ConstantInfo in env)
  -- An instance that is not a theorem is not one either.
  if out.isEmpty && !declNames.any (Meta.isInstanceCore env) then
   let written? := writtenExample? tree fm
   -- A theorem in English that Lean did not accept, since something in its statement is not understood, is still that theorem.
   let exMeta? := distillMetas.find? (·.declName == `_example) <|>
      distillMetas.find? (·.role?.any (["theorem", "lemma"].contains ·))
   let isLean := exMeta?.isNone
   let whole? : Option ExtractedStep := do
     let term ← (← written?).2
     guard (isLean && steps.isEmpty)
     termAsStep? tree fm term (syntaxRpcSpan? fm term).toArray
   -- A number given as an example is not a proof.
   let whole? ← whole?.filterM fun whole => do
     let some goal := whole.mctxBefore.findDecl? termGoal | return false
     try ({ whole.ctx with mctx := whole.mctxBefore }).runMetaM goal.lctx (Meta.isProp goal.type) catch _ => pure false
   let steps := steps ++ whole?.toArray
   if let some first := steps[0]? <|> endOfProofAsStep? tree then
    let goalType ←
      match first.goalsBefore.head? with
      | some g =>
        match first.mctxBefore.findDecl? g with
        | some md =>
          try
            let hasUnknownMVar (e : Expr) : Bool :=
              (e.find? fun sub =>
                match sub with
                | .mvar id => !first.mctxBefore.decls.contains id
                | _ => false).isSome
            let lctxSafe := md.lctx.decls.toList.all fun d? =>
              match d? with
              | none => true
              | some ld => !hasUnknownMVar ld.type
            if hasUnknownMVar md.type || !lctxSafe then pure md.type
            else
              ({ first.ctx with mctx := first.mctxBefore }).runMetaM md.lctx do
                let mut fvs : Array Expr := #[]
                for ld in md.lctx do
                  if !ld.isImplementationDetail then
                    fvs := fvs.push (mkFVar ld.fvarId)
                mkForallFVars fvs (← instantiateMVars md.type)
          catch _ => pure md.type
        | none => pure (mkSort Level.zero)
      | none => pure (mkSort Level.zero)
    let baseSpan :=
      match exMeta?, steps with
      | some m, #[] => m.headerSpan
      | some _, _ => declRpcSpan env `_example steps
      | none, _ => written?.elim (declRpcSpan env `_example steps) (·.1)
    let span := resolveDeclSpan exMeta? baseSpan true
    let (headerOrigin, headerSpan?, bodySpan?, isTermProof) :=
      resolveHeaderLayout exMeta? outerBySpan? (termProofSpans? tree fm span) span false
    let (exDisallowed, exAxSorry) ← do
      let mut usedConsts : Std.HashSet Name := {}
      let lastMctx :=
        match steps.back? with
        | some last => last.mctxAfter
        | none => first.mctxAfter
      let addGoalConsts (ci : ContextInfo) (g : MVarId) (s : Std.HashSet Name) := do
        try
          let pf ← ci.runMetaM {} (instantiateMVars (mkMVar g))
          pure (pf.getUsedConstants.foldl (init := s) (·.insert ·))
        catch _ => pure s
      if let some g := first.goalsBefore.head? then
        usedConsts ← addGoalConsts { first.ctx with mctx := lastMctx } g usedConsts
      for st in steps do
        for g in st.goalsBefore do
          usedConsts ← addGoalConsts { st.ctx with mctx := st.mctxAfter } g usedConsts
      let mut disallowed : Array String := #[]
      let mut sawSorry : Bool := false
      for c in usedConsts do
        if c == ``sorryAx then
          sawSorry := true
        else
          try
            let axs ← ctx.runMetaM {} (Lean.collectAxioms c)
            for ax in axs do
              if ax == ``sorryAx then sawSorry := true
              else if !isAllowedAxiom ax then
                let axStr := toString ax
                if !disallowed.contains axStr then disallowed := disallowed.push axStr
          catch _ =>
            if let some (.axiomInfo _) := env.find? c then
              if !isAllowedAxiom c then
                let cStr := toString c
                if !disallowed.contains cStr then disallowed := disallowed.push cStr
      pure (disallowed, sawSorry)
    let hasSorry := exAxSorry || steps.any (·.hasSorry)
    let hasOpenGoals := endsUnfinished tree outerOpenGoals steps
    out := out.push {
      declName := (exMeta?.map (·.declName)).getD `_example
      title? := none
      role := (exMeta?.bind (·.role?)).getD "example"
      span
      headerSpan?
      bodySpan?
      stepStarts := stepStarts tree fm span
      comments := commentsAfter tree fm span
      headerOrigin
      modifiers := if headerOrigin == .lean then (writtenDetails tree fm span).1 else (exMeta?.bind (·.modifiers?)).getD {}
      signature := (writtenDetails tree fm span).2
      isTermProof
      endsUnfinished := (endsOfProof tree).any id
      ctx
      declType := withoutLostHoles ctx goalType
      steps
      hasSorry
      hasOpenGoals
      hasCitationWarning := outerCitationWarn
      disallowedAxioms := exDisallowed
    }
  return out

end Distill.Informalize
