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
  /-- What the move knows about proving it. This closes the main goal and returns the Lean that
  does the same. -/
  solver? : Option (TacticM String) := none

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
private def solve? (claim : Expr) (solver : TacticM String) : TacticM (Option (Expr × String)) := do
  let saved ← saveState
  try
    let (pf, lean) ← onOwnGoal claim <|
      Elab.withEnableInfoTree false <| Term.withoutErrToSorry <| withoutRecover solver
    if pf.hasExprMVar || pf.hasSorry then throwError "the proof does not finish"
    return some (pf, lean)
  catch _ =>
    restoreState saved
    return none

/-- What the writer still has to show. -/
private def Obligation.ask (o : Obligation) : MetaM MessageData := do
  let say (e : Expr) := return (← (← Formula.of e).phrase).source
  let given ← o.given.toList.mapM fun (_, type) => say type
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
    given.forM recordLocalLemma
    g.withContext (meet g)
  return (pf, evidence)
where
  meet (g : MVarId) : TacticM Evidence := do
    let finish (pf : Expr) (evidence : Evidence) := do
      g.assign pf
      setGoals []
      return evidence
    if !steps.isEmpty then
      let _ ← runBlockOrAdmit ref "This section does not finish" steps
      auditReason o.claim o.reason (← instantiateMVars (mkMVar g))
      return .steps
    let saved ← saveState
    try
      let found ← proveClaimWithAudit o.claim o.facts o.reason
      return ← finish found.pf <| match found.recordedLean with
        | .inl lean => .term lean
        | .inr lean => .tactic lean
    catch _ => restoreState saved
    if let some solver := o.solver? then
      if let some (pf, lean) ← solve? o.claim solver then
        let said ← (← Formula.of o.claim).phrase
        recordImplicitDetail .justification (say "We have that {claim}." [("claim", said)]) lean
        return ← finish pf (.tactic lean)
    logWarningAt ref (← o.ask)
    finish (← mkSorry o.claim true) .missing

/-- Record a Lean tactic such as `have h : P` or `obtain ⟨x, hx⟩ : ∃ x, P x` with its proof, and
the tactics that come `after` it. -/
def Obligation.record (o : Obligation) (statement : String) (evidence : Evidence)
    (after : Array String := #[]) : TacticM Unit := do
  if evidence matches .steps then
    let args := #[statement, "\n".intercalate o.introduction.toList, "\n".intercalate after.toList]
    return ← recordSectionWrapper (.custom `proved_below args)
  let intros := String.join (o.introduction.toList.map (· ++ "; "))
  recordLeanTactic <| statement ++ match evidence with
    | .term lean =>
      if o.given.isEmpty then s!" := {lean}" else s!" := by {intros}exact {lean}"
    | .tactic lean => s!" := by {intros}{lean}"
    | _ => " := by sorry"
  for lean in after do recordLeanTactic lean

/-- A statement with its proof under it, and the tactics that come next. -/
@[distill_section_extract proved_below]
def extractProvedBelow : SectionExtractFn := fun args lines =>
  let lines := (args[1]?.getD "" :: lines).filter (!·.isEmpty)
  let lines := if lines.isEmpty then ["skip"] else lines
  let below := "\n".intercalate (lines.map fun l => "  " ++ l.replace "\n" "\n  ")
  #[s!"{args[0]!} := by\n{below}", args[2]?.getD ""].filter (!·.isEmpty)

/-- Run tactics that were written as text, so that what is recorded is what happened. -/
def runWritten (ref : Syntax) (lean : String) : TacticM Unit := do
  match Parser.runParserCategory (← getEnv) `tactic s!"({lean})" with
  | .ok tactic => withEnableInfoTree false <| withoutRecover <| evalTactic tactic
  | .error e => throwErrorAt ref e

end Distill.English
