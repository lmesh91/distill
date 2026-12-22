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

/-- Run a solver on a goal of its own, or undo everything it did. -/
private def solve? (claim : Expr) (solver : TacticM String) : TacticM (Option (Expr × String)) := do
  let saved ← saveState
  let goals ← getGoals
  try
    let goal ← mkFreshExprSyntheticOpaqueMVar claim
    setGoals [goal.mvarId!]
    let lean ← Elab.withEnableInfoTree false <| Term.withoutErrToSorry <| withoutRecover solver
    let proof ← instantiateMVars goal
    if !(← getGoals).isEmpty || proof.hasExprMVar || proof.hasSorry then
      restoreState saved
      return none
    setGoals goals
    return some (proof, lean)
  catch _ =>
    restoreState saved
    return none

/-- Prove an obligation: with the `steps` under the sentence `ref` if there are any, and otherwise
without help. Whatever happens, the step goes on with a proof, so that the rest is still checked. -/
def Obligation.prove (o : Obligation) (ref : Syntax) (steps : Array Syntax) :
    TacticM (Expr × Evidence) := withMainContext do
  if !steps.isEmpty then
    let goals ← getGoals
    let goal ← mkFreshExprSyntheticOpaqueMVar o.claim
    setGoals [goal.mvarId!]
    let _ ← runBlockOrAdmit ref "This section does not finish" steps
    let proof ← instantiateMVars goal
    setGoals goals
    auditReason o.claim o.reason proof
    return (proof, .steps)
  let saved ← saveState
  try
    let found ← proveClaimWithAudit o.claim o.facts o.reason
    return (found.pf, match found.recordedLean with | .inl t => .term t | .inr t => .tactic t)
  catch _ => restoreState saved
  let claim ← formatPropEnglish o.claim
  if let some solver := o.solver? then
    if let some (proof, lean) ← solve? o.claim solver then
      recordImplicitDetail .justification s!"We have that {claim}." lean
      return (proof, .tactic lean)
  logWarningAt ref
    m!"This step needs a proof that {claim}. Give it in indented steps under this sentence."
  return (← mkSorry o.claim true, .missing)

/-- Record a Lean tactic such as `have h : P` or `obtain ⟨x, hx⟩ : ∃ x, P x` with its proof. -/
def recordWithEvidence (statement : String) : Evidence → TacticM Unit
  | .term lean => recordLeanTactic s!"{statement} := {lean}"
  | .tactic lean => recordLeanTactic s!"{statement} := by {lean}"
  | .missing => recordLeanTactic s!"{statement} := by sorry"
  | .steps => recordSectionWrapper (.custom `proved_below #[statement])

/-- A statement with its proof under it. -/
@[distill_section_extract proved_below]
def extractProvedBelow : SectionExtractFn := fun args lines =>
  let proof := if lines.isEmpty then ["skip"] else lines
  #[s!"{args[0]!} := by\n" ++ "\n".intercalate (proof.map fun l => "  " ++ l.replace "\n" "\n  ")]

/-- A claim whose proof is under it. Its facts and its reason have to be right as well. -/
@[distill_indented_section Move.claim]
def elabClaimWithProof : IndentedBlockElab := fun ref steps => do
  let some (claim, facts, reason) := readHeader? (← getEnv) ref (fun
    | .claim #[claim] facts reason _ _ => some (claim, facts, reason)
    | _ => none) | return ()
  if (← getGoals).isEmpty then
    logWarningAt ref "This step has no effect because all goals are already closed."
    return ()
  for fact in facts do discard <| withMainContext <| resolveCitedFact fact
  if let some given := reason.given? then
    withMainContext <| discard <| resolveReasonOpt (mkNullNode #[given])
  elabIndentedSection ref claim steps

end Distill.English
