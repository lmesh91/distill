import Distill.English.Obligations

/-!
# Without loss of generality

`Without loss of generality, suppose that a ≤ b.` goes on with a proof for all `a` and `b` with
`a ≤ b`. That this is enough is an obligation: the goal has to follow when `a ≤ b` is false, from the
statement that the rest of the proof shows. Distill never assumes that the cases are symmetric. The
writer shows it under the sentence, usually by applying that statement to `b` and `a`.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

/-- The variables that something is said about: `a` and `b` in `f a ≤ f b`, but not `f`. -/
private partial def subjects (e : Expr) (found : FVarIdSet := {}) : FVarIdSet :=
  match e.consumeMData with
  | .fvar h => found.insert h
  | e@(.app ..) =>
    let found := if e.getAppFn.isFVar then found else subjects e.getAppFn found
    e.getAppArgs.foldl (init := found) fun found arg => subjects arg found
  | .lam _ d b _ | .forallE _ d b _ => subjects b (subjects d found)
  | .letE _ t v b _ => subjects b (subjects v (subjects t found))
  | .proj _ _ e => subjects e found
  | _ => found

/-- The objects that `fact` is about, and everything in scope that says something about them. -/
private def generalized (fact : Expr) : MetaM (Array FVarId) := do
  let subjects := subjects fact
  let mut found := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let isObject := subjects.contains d.fvarId && !(← whnf d.type).isSort &&
      !(← isProp d.type) && (← isClass? d.type).isNone
    if isObject || (← findLocalDeclDependsOn d (found.contains ·)) then
      found := found.push d.fvarId
  return found

private def withoutLoss : AskingElab := fun ref move _ steps => do
  let .wlog fact := move | throwUnsupportedSyntax
  let g ← getMainGoal
  g.withContext do
    let target ← instantiateMVars (← g.getType)
    let fact ← elabDistillProp fact
    let objects ← generalized fact
    if objects.isEmpty then throwErrorAt ref "This is not about any object that could be another one."
    let names ← objects.mapM fun h => return (← h.getUserName).eraseMacroScopes
    let h ← mkPropHypName fact
    let args := objects.map mkFVar
    let general ← mkForallFVars args (mkForall h .default fact target)
    let this ← mkFreshHypName "general"
    let needed : Obligation :=
      { claim := target, given := #[(this, general), (← mkPropHypName (mkNot fact), mkNot fact)] }
    let (pf, evidence) ← needed.prove ref steps
    let rest ← mkFreshExprSyntheticOpaqueMVar general
    g.assign (← mkAppOptM ``Classical.byCases
      #[fact, target, mkAppN rest args, mkApp pf rest])
    let (_, g) ← (← rest.mvarId!.tryClearMany objects).introN (names.size + 1) (names.push h).toList
    replaceMainGoal [g]
    let other ← mkFreshHypName "other"
    let listed := " ".intercalate (names.toList.map toString)
    needed.record s!"have {other} : {← ppExprOneLine needed.statement}" evidence
    for lean in [
      s!"suffices {this} : {← ppExprOneLine general} from " ++
        s!"Classical.byCases ({this} {listed}) ({other} {this})",
      s!"clear {other} {listed}", s!"intro {listed} {h}"] do
      recordLeanTactic lean (if steps.isEmpty then .above else .below)

@[distill_clause Move.wlog] def elabWithoutLoss := withoutLoss.clause
@[distill_indented_section Move.wlog] def elabWithoutLossWithSteps := withoutLoss.section

end Distill.English
