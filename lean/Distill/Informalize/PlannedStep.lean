import Distill.Core.StepRender
import Distill.Informalize.Reasons
import Distill.Informalize.Extract

/-!
# Planned steps

What a step of a Lean proof becomes before it is rendered: a move with its formulas, or a step that
is shown as it is.
-/

namespace Distill.Informalize

open Lean Meta Elab Distill.Core

/-- What a step does: a move that Distill can explain, or something that it has to show as it is. -/
inductive PlannedAction where
  | move (m : Move Formula Reason)
  /-- An English sentence, as it was written. -/
  | english (raw : String)
  /-- The steps for one of several goals. -/
  | branch (goal? : Option Formula)
  /-- The proof was made from the one of another theorem, by exchanging words such as "≤" and "≥". -/
  | sameAs (theoremName : Name)
  /-- A step that Distill has no words for. What it is made of can still be said: the facts that it uses and the theorems in it, as in "Since P and Q, R by T".
  These are empty if that would say nothing, or leave out what the proof rests on. -/
  | opaque (isTerm : Bool) (goal? : Option Formula) (facts : Array Formula := #[]) (reason : Reason := {})

/-- The Lean source of a step. A step that Distill worked out itself has none, so it is described
here and written when it is rendered. -/
inductive StepSource where
  | written (text : String)
  | intro (names : Array Name)
  | «have» (name : String) (claim proof : Formula)
  | exact (proof : Formula)
  | term (proof : Formula)
  | both (first second : StepSource)
  deriving Inhabited

/-- Planned intermediate step produced by `planDecl` and consumed by `renderPlannedStep`. It holds
mathematics as `Formula`s: nothing is printed until it is rendered. -/
structure PlannedStep where
  idx : Nat
  action : PlannedAction
  sourceMode : StepSourceMode
  origin : StepOrigin := .authored
  folded : Bool := false
  spans : Array RpcSpan
  source : StepSource
  primaryStep? : Option ExtractedStep := none
  /-- The author says what the steps below it show, as in `show P` with a block under it. -/
  isAnnounced : Bool := false
  generatedChildren : Array InteractiveStep := #[]
  children : Array PlannedStep := #[]
  groupedChildren : Array PlannedStep := #[]
  /-- What a sentence leaves to the reader, from the proof that Distill has found for it. -/
  details : Array PlannedStep := #[]
  /-- The theorems in that proof, which a reader can ask about -/
  theorems : Array Name := #[]
  /-- The same for the sentences of an explanation, by what they say, and the theorems in their proofs -/
  why : Array (String × Array PlannedStep × Array Name) := #[]
  /-- What explains the sentence says all that the sentence says. See `InteractiveStep.isCovering`. -/
  isCovered : Bool := false
  /-- What automation did inside the step, for a reader who opens it. -/
  trace : Array (Move Formula Reason) := #[]
  /-- Why an English claim holds, if its author does not say. -/
  justification? : Option (Move Formula Reason) := none
  /-- The goals that a split leaves. -/
  branches : Array Branch := #[]
  /-- Only while planning: this stands for a proof of `block?` by tactics, whose term has no explanation.
  The tactics can have one. If not, `children` is what the term says. -/
  block? : Option MVarId := none
  admittedDeps : Array Nat := #[]
  concludes? : Option Expr := none
  isTrivialConclude : Bool := false
  isAdmitted : Bool := false

/-- What the goal `g` asks for. -/
def goalFormula? (mctx : MetavarContext) (g : MVarId) : Option Formula :=
  (mctx.findDecl? g).map fun md =>
    { expr := (instantiateMVarsCore mctx md.type).1, lctx := md.lctx, mctx }

partial def PlannedStep.isExplained (step : PlannedStep) : Bool :=
  !(step.action matches .opaque ..) && step.children.all (·.isExplained)

/-- How many steps have no explanation. -/
partial def countUnexplained (steps : Array PlannedStep) : Nat :=
  steps.foldl (init := 0) fun n s => n + countUnexplained s.children + if s.action matches .opaque .. then 1 else 0

def hasSorryExpr (e : Expr) : Bool :=
  e.hasSorry || e.getUsedConstants.contains ``sorryAx

def mkLeanStep (idx : Nat) (action : PlannedAction) (span : RpcSpan) (source : StepSource)
    (children : Array PlannedStep := #[]) (origin : StepOrigin := .authored)
    (folded : Bool := false) (admittedDeps : Array Nat := #[])
    (concludes? : Option Expr := none) (isTrivialConclude : Bool := false)
    (isAdmitted : Bool := false) : PlannedStep :=
  { idx, action, sourceMode := .lean, origin, folded, spans := #[span], source,
    children, admittedDeps, concludes?, isTrivialConclude, isAdmitted }

def buildIntroItems (decls : Array LocalDecl) : MetaM (Array (Intro Formula)) := do
  let mut items := #[]
  let mut object? : Option FVarId := none
  for d in decls do
    if d.type.isSort then continue
    if ← isProp d.type then
      let fact ← Formula.of d.type
      if object?.any (isMemOfFVar d.type) then items := items.pop.push (.member fact)
      else items := items.push (.fact fact)
      object? := none
    else
      items := items.push (.object (← Formula.of (mkFVar d.fvarId)))
      object? := some d.fvarId
  return items

def mergeNatDeps (a b : Array Nat) : Array Nat :=
  let dedup := (a ++ b).foldl (init := #[]) fun acc n =>
    if acc.contains n then acc else acc.push n
  dedup.qsort (· < ·)

/-- One explanation, `action`, for `first` and the step after it, `last`. Everything that says which part of the proof a step is
about has to be about both, or an explanation would be compared with a part of what it explains. -/
def PlannedStep.mergedWith (first last : PlannedStep) (action : Move Formula Reason) : PlannedStep :=
  { last with
    action := .move action, spans := first.spans ++ last.spans, source := .both first.source last.source
    primaryStep? := match first.primaryStep?, last.primaryStep? with
      | some a, some b => some (a.andThen b)
      | a?, b? => a? <|> b?
    generatedChildren := first.generatedChildren ++ last.generatedChildren
    isAdmitted := first.isAdmitted || last.isAdmitted, admittedDeps := mergeNatDeps first.admittedDeps last.admittedDeps }

/-- A step after which nothing is left to show. If that was a contradiction, it is one with `facts`. -/
def closingMove (goal : Formula) (facts : Array Formula) (reason : Reason) (manner : Manner := .plain) :
    Move Formula Reason :=
  if goal.expr.consumeMData.isFalse then .contradiction facts reason
  else .claim #[goal] facts reason manner (closes := true)

/-- The step that finishes a goal with a proof that uses `cited` and `reason`. -/
def concludeWith (goal : Formula) (cited : Array Expr) (reason : Reason)
    (isAssumption isProjection : Bool) : MetaM PlannedAction := do
  let manner := if !reason.isNone then .plain
    else if isAssumption then .known else if isProjection then .inParticular else .plain
  return .move (closingMove goal (← cited.mapM (Formula.of ·)) reason manner)

/-- Introduce `decls`. `towardsFalse` if a contradiction is all that is left to show: then the last
assumption is one that is refuted. -/
def introMoves (decls : Array LocalDecl) (towardsFalse : Bool) : MetaM (Array (Move Formula Reason)) := do
  let items ← buildIntroItems decls
  if items.isEmpty then return #[]
  if let (true, some (.fact contrary)) := (towardsFalse, items.back?) then
    let before := items.pop
    return (if before.isEmpty then #[] else #[.introduce before]).push (.suppose contrary)
  return #[.introduce items]

end Distill.Informalize
