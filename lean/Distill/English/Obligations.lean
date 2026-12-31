import Distill.English.Automation
import Distill.English.Tactics

/-!
# Obligations

A sentence can need something that the writer did not say: that an object exists, that the cases are
all of them, that the other case is symmetric. This is an `Obligation`, and every move treats it in
the same way.

1. Distill tries to prove it: from the facts in scope, then with what the move knows about it.
2. If that works, it is a detail of the step.
3. If not, the step is unfinished. It says what to show, and the writer shows it in indented steps
   under the sentence.

A claim with a proof under it is the simplest case. What it needs is the claim itself.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

/-- Something that a step needs. -/
structure Obligation where
  claim : Expr
  /-- What can be used for it, besides what is known already: names and statements. -/
  given : Array (Name × Expr) := #[]
  /-- What the writer said about why it holds. -/
  facts : Array ResolvedFact := #[]
  reason : ResolvedReason := .none
  /-- What the move knows about proving it. This closes the main goal. It returns the Lean that does
  the same, and how it goes in words. -/
  solver? : Option (TacticM (String × Phrase)) := none
  /-- The same, for the way that the writer describes. It is tried first. -/
  asSaid? : Option (TacticM (String × Phrase)) := none

/-- How an obligation was met, for writing it in Lean. -/
inductive Evidence where
  | term (lean : String)
  | tactic (lean : String)
  /-- By the steps under the sentence. -/
  | steps
  /-- Not at all. -/
  | missing

/-- The claim together with what is given for it. -/
def Obligation.statement (o : Obligation) : Expr :=
  o.given.foldr (init := o.claim) fun (name, type) rest => mkForall name .default type rest

/-- The tactic that introduces what is given, if anything is. -/
def Obligation.introduction (o : Obligation) : Array String :=
  if o.given.isEmpty then #[] else #[s!"intro {" ".intercalate (o.given.toList.map (toString ·.1))}"]

/-- Run `x` on a goal of its own that says `claim`. Returns its proof. -/
private def onOwnGoal (claim : Expr) (x : TacticM α) : TacticM (Expr × α) := do
  let goals ← getGoals
  let goal ← mkFreshExprSyntheticOpaqueMVar claim
  setGoals [goal.mvarId!]
  let a ← x
  if !(← getGoals).isEmpty then throwError "the proof does not finish"
  setGoals goals
  return (← instantiateMVars goal, a)

/-- Run a solver, or undo everything that it did. -/
private def solve? (claim : Expr) (solver : TacticM α) : TacticM (Option (Expr × α)) := do
  let saved ← saveState
  try
    let (pf, a) ← onOwnGoal claim <|
      Elab.withEnableInfoTree false <| Term.withoutErrToSorry <| withoutRecover solver
    if pf.hasExprMVar || pf.hasSorry then throwError "the proof does not finish"
    return some (pf, a)
  catch _ =>
    undo saved
    return none

/-- Whether what the move knows is enough. Changes nothing. -/
def Obligation.isKnown (o : Obligation) : TacticM Bool := withMainContext do
  let some solver := o.solver? | return false
  let before ← saveState
  let found ← solve? o.statement do
    let (_, g) ← (← getMainGoal).introNP o.given.size
    setGoals [g]
    solver
  before.restore (restoreInfo := true)
  return found.isSome

/-- The letter that "a = 2k and b = 2k for some integer k" uses for two objects, if there is a `k` for each, but nobody knows whether it is the same. -/
private partial def sameLetter? (claim : Expr) : MetaM (Option Name) := do
  let facts ← (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail) |>.mapM fun d => return (d.toExpr, toString d.userName)
  let rec go (claim : Expr) (xs : Array Expr) : MetaM (Option Name) := do
    if let (``Exists, #[T, .lam x _ body _]) := claim.consumeMData.getAppFnArgs then
      return ← withLocalDeclD x T fun h => go (body.instantiate1 h) (xs.push h)
    let parts := partsOf claim
    let shared := xs.filter fun x => (parts.filter (·.containsFVar x.fvarId!)).size > 1
    let some x := shared[0]? | return none
    for part in parts do
      let own ← (xs.filter fun x => part.containsFVar x.fvarId!).foldrM (init := part) fun x e => do mkAppM ``Exists #[← mkLambdaFVars #[x] e]
      if (← Logic.follows? own facts).isNone then return none
    return some (← x.fvarId!.getUserName).eraseMacroScopes
  go claim #[]

/-- What the writer still has to show. -/
private def Obligation.ask (o : Obligation) : MetaM MessageData := do
  if let some x ← sameLetter? o.claim then
    return m!"Each part of this follows, but perhaps not for the same '{x}'. Give the objects different names, as in \"a = 2k for some integer k, and b = 2m for some integer m\"."
  let say (e : Expr) := inWords e
  let given ← o.given.toList.mapM fun (_, type) => inWords type
  let given := if given.isEmpty then "" else s!", given that {" and that ".intercalate given}"
  let needed ← if o.claim.isConstOf ``False then pure "two facts that contradict each other"
    else pure s!"a proof that {← say o.claim}"
  return m!"This step needs {needed}{given}. Show this in indented steps under the sentence."

/-- Prove an obligation: with the `steps` under the sentence `ref` if there are any, and otherwise
without help. Whatever happens, the step goes on with a proof of `o.statement`, so that the rest is
still checked. -/
def Obligation.prove (o : Obligation) (ref : Syntax) (steps : Array Syntax) :
    TacticM (Expr × Evidence) := withMainContext do
  let (pf, evidence) ← onOwnGoal o.statement do
    let (given, g) ← (← getMainGoal).introNP o.given.size
    setGoals [g]
    g.withContext do
      for h in given do
        if (← h.getType).isForall then recordLocalLemma h
      meet g
  return (pf, evidence)
where
  meet (g : MVarId) : TacticM Evidence := do
    let finish (pf : Expr) (evidence : Evidence) := do
      g.assign pf
      setGoals []
      return evidence
    if !steps.isEmpty then
      let _ ← runBlockOrAdmit ref "This part is not finished" steps
      auditReason o.claim o.reason (← instantiateMVars (mkMVar g))
      return .steps
    if let some solver := o.asSaid? then
      if let some (pf, lean, how) ← solve? o.claim solver then
        recordImplicitDetail .justification how lean
        return ← finish pf (.tactic lean)
    let saved ← saveState
    try
      -- "This contradicts gcd(a, b) = 1", since 2 divides both.
      let numberFacts := if o.claim.isConstOf ``False then "free" else "cited"
      let found ← withOptions (distill.numberFacts.set · numberFacts) (proveClaimWithAudit o.claim o.facts o.reason)
      return ← finish found.pf <| match found.recordedLean with
        | .inl lean => .term lean
        | .inr lean => .tactic lean
    catch _ => undo saved
    if let some solver := o.solver? then
      if let some (pf, lean, how) ← solve? o.claim solver then
        recordImplicitDetail .justification how lean
        return ← finish pf (.tactic lean)
    -- What is needed is only known if the sentence makes sense, which has its own error.
    unless o.statement.hasSorry do logWarningAt ref (← o.ask)
    finish (← mkSorry o.claim true) .missing

/-- Record a Lean tactic such as `have h : P` or `obtain ⟨x, hx⟩ : ∃ x, P x` with its proof. -/
def Obligation.record (o : Obligation) (statement : String) (evidence : Evidence) : TacticM Unit := do
  if evidence matches .steps then
    return ← recordSectionWrapper (.custom `proved_below (#[statement] ++ o.introduction))
  let written (lean : String) := byBlock ("\n".intercalate (o.introduction.push lean).toList)
  recordLeanTactic (place := .above) <| statement ++ match evidence with
    | .term lean => if o.given.isEmpty then s!" := {lean}" else s!" := {written s!"exact {lean}"}"
    | .tactic lean => s!" := {written lean}"
    | _ => " := by sorry"

/-- A statement with its proof under it, which can start with an `intro`. -/
@[distill_section_extract proved_below]
def extractProvedBelow : SectionExtractFn := fun args lines =>
  let lines := (args.extract 1).toList ++ lines
  let lines := if lines.isEmpty then ["skip"] else lines
  let below := lines.map fun l => "  " ++ l.replace "\n" "\n  "
  #[s!"{args[0]!} := by\n" ++ "\n".intercalate below]

/-- Prove the goal, which is `o.claim`, or say what is still to be shown. -/
def Obligation.closeGoal (o : Obligation) (ref : Syntax) (steps : Array Syntax) : TacticM Unit := do
  let g ← getMainGoal
  let (pf, evidence) ← o.prove ref steps
  g.assign pf
  replaceMainGoal []
  if !pf.hasSorry then recordGoalClosed g
  match evidence with
  | .term lean => recordLeanTactic s!"exact {lean}"
  | .tactic lean => recordLeanTactic lean
  | .steps => recordSectionWrapper .cdot
  | .missing => recordLeanTactic "sorry"

/-- Remember that `h` was not proved, so that the steps that use it are marked. -/
def markUnproved (h : FVarId) : TacticM Unit := do
  let step := (← getGoalTracking).currentStepIdx
  modifyGoalTracking fun gt => { gt with admittedFVars := gt.admittedFVars.insert h step }

/-- Carries out a move that can have indented steps under it, which show what it needs. -/
abbrev AskingElab :=
  Syntax → Move Syntax SaidReason → ResolvedReason → (steps : Array Syntax) → TacticM Unit

/-- The move without steps under it. -/
def AskingElab.clause (run : AskingElab) : ClauseElab :=
  onMove fun ref move reason => run ref move reason #[]

/-- The move with steps under it. -/
def AskingElab.section (run : AskingElab) : IndentedBlockElab := fun ref steps => do
  let env ← getEnv
  let isAsking (c : Syntax) := !(distillIndentedSectionAttr.getValues env (clauseKey env c)).isEmpty
  let some move := ((extractHeaderClauses ref[0]).find? isAsking).bind (readMove? env)
    | throwUnsupportedSyntax
  introduceForSentence ref[0]
  run ref move .none steps

/-- The reason and the sources that a sentence gives, and the clauses in its remarks. -/
def readReason (sources : Array Syntax) (said : SaidReason) (prefixReason : ResolvedReason) :
    TacticM (Array ResolvedFact × ResolvedReason × Array Syntax) := withMainContext do
  let given ← match said.given? with
    | some given => match ← resolveReasonOpt (mkNullNode #[given]) with
      | .none => pure prefixReason
      | reason => pure reason
    | none => pure prefixReason
  let (reason, extra, followUps) ← inspectParens said.notes given
  return (← ((← chooseFacts sources) ++ extra).mapM resolveCitedFact, reason, followUps)

/-- Run the steps under a sentence that made several goals, such as the cases of a split. In Lean they
are not indented. -/
def runCases (steps : Array Syntax) : TacticM Unit := do
  for step in steps do evalStep step
  recordSectionWrapper (.custom .anonymous)

/-- Run tactics that were written as text, so that what is recorded is what happened. -/
def runWritten (ref : Syntax) (lean : String) : TacticM Unit := do
  match Parser.runParserCategory (← getEnv) `tactic s!"({lean})" with
  | .ok tactic => withEnableInfoTree false <| withoutRecover <| evalTactic tactic
  | .error e => throwErrorAt ref e

end Distill.English
