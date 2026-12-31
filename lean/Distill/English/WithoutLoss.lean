import Distill.English.Obligations

/-!
# Without loss of generality

`Without loss of generality, suppose that a ≤ b.` goes on with a proof for all `a` and `b` with
`a ≤ b`. "We may assume that a ≤ b" says the same. That this is enough is an obligation: the goal has to follow when `a ≤ b` is false, from the
statement that the rest of the proof shows. Distill never assumes that the cases are symmetric. The
writer shows it under the sentence, usually by applying that statement to `b` and `a`.

Some reductions are made in the same way each time, such as dividing by a common divisor. A library can know how, and says so with
`@[distill_reduction]`. Then Distill tries it, and what it finds is a detail of the step.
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

/-- The objects that `fact` is about, and everything in scope that says something about them. The second list is of facts that say nothing more, such as
"there are b and c such that P a b c", after these have got their names. -/
private def generalized (fact : Expr) : MetaM (Array FVarId × Array FVarId) := do
  let subjects := subjects fact
  let mut found := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let isObject := subjects.contains d.fvarId && !(← whnf d.type).isSort &&
      !(← isProp d.type) && (← isClass? d.type).isNone
    if isObject || (← findLocalDeclDependsOn d (found.contains ·)) then
      found := found.push d.fvarId
  let mut idle := #[]
  for h in found do
    unless (← instantiateMVars (← h.getType)).consumeMData.isAppOfArity ``Exists 2 do continue
    let others ← found.filterM fun x => return x != h && !idle.contains x && (← isProp (← x.getType))
    if (← Logic.follows? (← h.getType) (← others.mapM fun x => return (.fvar x, toString (← x.getUserName)))).isSome then idle := idle.push h
  return (found.filter (!idle.contains ·), idle)

/-- A way to reduce the goal to `general`, which says the same for all objects of which one thing more is known. Closes the goal, and returns the Lean for it and
how it goes in words. -/
abbrev Reduction := (general : LocalDecl) → TacticM (String × Phrase)

initialize reductionExt : SimplePersistentEnvExtension Name (Array Name) ← registerSimplePersistentEnvExtension {
  addEntryFn := Array.push
  addImportedFn := fun entries => entries.flatten }

initialize registerBuiltinAttribute {
  name := `distill_reduction
  descr := "a way to show that something can be assumed without loss of generality"
  add := fun decl _ _ => modifyEnv (reductionExt.addEntry · decl) }

private unsafe def reductionUnsafe (name : Name) : CoreM Reduction := evalConstCheck Reduction ``Reduction name
@[implemented_by reductionUnsafe] private opaque reductionNamed (name : Name) : CoreM Reduction

/-- What the libraries know about reducing a goal to the statement called `general`. -/
private def knownReductions (general : Name) : TacticM (String × Phrase) := withMainContext do
  let some d := (← getLCtx).findFromUserName? general | throwError "nothing to reduce this to"
  for name in reductionExt.getState (← getEnv) do
    let before ← saveState
    try
      let reduction ← reductionNamed name
      return ← reduction d
    catch _ => restoreState before
  throwError "no reduction is known"

private def withoutLoss : AskingElab := fun ref move _ steps => do
  let .wlog fact := move | throwUnsupportedSyntax
  let g ← getMainGoal
  g.withContext do
    let target ← instantiateMVars (← g.getType)
    let fact ← elabDistillProp fact
    let (objects, idle) ← generalized fact
    if objects.isEmpty then throwErrorAt ref "This is not about any object that could be another one."
    let names ← objects.mapM fun h => return (← h.getUserName).eraseMacroScopes
    let h ← mkPropHypName fact
    let args := objects.map mkFVar
    let general ← mkForallFVars args (mkForall h .default fact target)
    let this ← mkFreshHypName "general"
    let needed : Obligation :=
      { claim := target, given := #[(this, general), (← mkPropHypName (mkNot fact), mkNot fact)]
        solver? := some (knownReductions this) }
    let (pf, evidence) ← needed.prove ref steps
    let rest ← mkFreshExprSyntheticOpaqueMVar general
    g.assign (← mkAppOptM ``Classical.byCases
      #[fact, target, mkAppN rest args, mkApp pf rest])
    let (_, g) ← (← rest.mvarId!.tryClearMany (objects ++ idle)).introN (names.size + 1) (names.push h).toList
    replaceMainGoal [g]
    let other ← mkFreshHypName "other"
    let listed := " ".intercalate (names.toList.map toString)
    let unused := String.join (← idle.toList.mapM fun h => return s!" {← h.getUserName}")
    needed.record s!"have {other} : {← ppExprOneLine needed.statement}" evidence
    for lean in [
      s!"suffices {this} : {← ppExprOneLine general} from " ++
        s!"Classical.byCases ({this} {listed}) ({other} {this})",
      s!"clear {other} {listed}{unused}", s!"intro {listed} {h}"] do
      recordLeanTactic lean (if steps.isEmpty then .above else .below)

@[distill_clause Move.wlog] def elabWithoutLoss := withoutLoss.clause
@[distill_indented_section Move.wlog] def elabWithoutLossWithSteps := withoutLoss.section

end Distill.English
