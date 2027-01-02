import Distill.English.Automation
import Distill.English.Obligations
import Distill.English.Solutions

/-!
# Contradiction and contraposition

- `Suppose, for contradiction, that P.` assumes the opposite of the goal. If `P` says it in other
  words, that `P` follows from the opposite is an obligation.
- `This is a contradiction.` ends such a proof.
- `We prove the contrapositive.` turns "if P, then Q" around. The writer can say what that gives, and
  if it is said in other words, that it is enough is an obligation.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

private def suppose : AskingElab := fun ref move _ steps => do
  let .suppose contrary := move | throwUnsupportedSyntax
  let g ← getMainGoal
  g.withContext do
    let target ← instantiateMVars (← g.getType)
    let fact ← elabDistillProp contrary
    let isDirect ← withoutModifyingState do
      if ← isDefEq fact (mkNot target) then return true
      let some refuted ← negated? target | return false
      isDefEq fact refuted
    if isDirect && steps.isEmpty then return ← introduceFact contrary
    if isDirect then
      return ← elabStrayIndent ref steps
    let opposite ← opposite target
    let g ← supposeContrary g opposite
    replaceMainGoal [g]
    g.withContext do
      let needed : Obligation := { claim := fact }
      let some supposed := (← getLCtx).lastDecl | throwUnsupportedSyntax
      let (pf, evidence) ← needed.prove ref steps
      -- Something that holds anyway is no reason why the opposite cannot hold.
      unless pf.hasSorry || pf.containsFVar supposed.fvarId || (← instantiateMVars pf).containsFVar supposed.fvarId do
        throwErrorAt contrary "it holds anyway that {← inWords fact}, so this is not the opposite of what is to be shown"
      let h ← mkPropHypName fact
      let (fvar, g) ← (← g.assert h fact pf).intro1P
      replaceMainGoal [g]
      if pf.hasSorry then markUnproved fvar
      needed.record s!"have {h} : {← ppExprOneLine fact}" evidence

@[distill_clause Move.suppose] def elabSuppose := suppose.clause
@[distill_indented_section Move.suppose] def elabSupposeWithSteps := suppose.section

scoped syntax (name := dcByContradiction)
  ((&"We " distill_adverb* (&"argue " <|> &"proceed " <|> (&"prove " (&"this " <|> &"it ")))) <|> (&"The " &"proof " &"is "))
  &"by " &"contradiction" : distill_clause

/-- "We argue by contradiction." says what the next sentence does. -/
@[distill_clause dcByContradiction] def elabByContradiction : ClauseElab := fun ref _ => do
  if (← getGoals).isEmpty then throwErrorAt ref "nothing is left to show"
  recordLeanTactic "-- by contradiction"

/-- "Suppose not." assumes the opposite of the goal without saying what that is, and so does "Assume to the
contrary that such integers exist." -/
scoped syntax (name := dcSupposeNot)
  (&"Suppose " <|> &"suppose " <|> &"Assume " <|> &"assume ")
  (atomic((&"for " (&"a ")? &"contradiction ") <|> (&"to " &"the " &"contrary ")))? (&"that ")?
  (&"not" <|> &"otherwise" <|> (&"the " &"contrary")
    <|> (&"such " nounParser &"exist") <|> (&"such " (&"a " <|> &"an ") nounParser &"exists")
    <|> ((&"this " <|> &"it " <|> (&"the " (&"claim " <|> &"statement " <|> &"theorem " <|> &"result " <|> &"conclusion ")))
      &"is " (&"false" <|> (&"not " (&"true" <|> (&"the " &"case")))))) : distill_clause

@[distill_clause dcSupposeNot] def elabSupposeNot : ClauseElab := fun ref _ => do
  let g ← getMainGoal
  g.withContext do
    let target ← instantiateMVars (← g.getType)
    if (← whnfR target).isConstOf ``False then
      throwErrorAt ref "the goal is a contradiction already, so say what is supposed"
    let contrary ← opposite target
    if (ref.find? fun s => s matches .atom _ "such" | .atom _ "such ").isSome && !contrary.isAppOf ``Exists then
      throwErrorAt ref "nothing here says which objects these are"
    replaceMainGoal [← supposeContrary g contrary]

/-! ## Reaching a contradiction -/

/-- The two facts that contradict each other. -/
private def knownBoth (P Q : Expr) : MetaM Phrase := do
  return say "We know that {P} and that {Q}." [("P", ← (← Formula.of P).asClaim), ("Q", ← (← Formula.of Q).asClaim)]

/-- Two of the facts say opposite things: `P` and `¬P`, or what everybody knows to be so, as "n is even" and "n is odd". -/
private def byOppositeFacts : TacticM (String × InWords) := withMainContext do
  let parts ← knownParts
  for (type, pf, refutation) in parts do
    let some P ← negated? type | continue
    for (other, h, lean) in parts.reverse do
      unless ← withReducible (isDefEq other P) do continue
      (← getMainGoal).assign (mkApp pf h)
      warnOfFactsFromAbove (mkApp pf h)
      replaceMainGoal []
      return (s!"exact {refutation} {lean}", ← knownBoth P type)
  -- "n is even" and "n is odd"
  for (type, pf, lean) in parts.reverse do
    if (← negated? type).isSome then continue
    for fact in ← factsFor (mkNot type) do
      let found? ← withoutModifyingMCtx do
        let refuted ← mkFreshExprMVar (mkNot type)
        let asked ← try refuted.mvarId!.apply (← mkConstWithFreshMVarLevels fact) catch _ => return none
        let mut leans := #[]
        for g in asked do
          let some (_, h, name) ← parts.findM? fun (t, _, _) => do withReducible (isDefEq t (← g.getType)) | return none
          g.assign h
          leans := leans.push (name, h, ← instantiateMVars (← g.getType))
        return some (← instantiateMVars refuted, leans)
      let some (refuted, leans) := found? | continue
      (← getMainGoal).assign (mkApp refuted pf)
      warnOfFactsFromAbove (mkApp refuted pf)
      replaceMainGoal []
      let args := String.join (leans.toList.map fun (name, _) => s!" {name}")
      let other := (leans[0]?.map (·.2.2)).getD type
      return (s!"exact {← unresolveNameGlobal fact}{args} {lean}", ← knownBoth type other)
  throwError "no two facts say opposite things"

/-- A known fact says `¬P`, and `P` is also known or takes one step to show. -/
private def byContradictingFacts : TacticM (String × InWords) := withMainContext do
  for (type, pf, refutation) in ← knownParts do
    if !(type.isAppOf ``Not || type.isAppOf ``Ne) then continue
    let some P ← negated? type | continue
    let saved ← saveState
    try
      let found ← proveClaimWithAudit P #[] .none
      (← getMainGoal).assign (mkApp pf found.pf)
      replaceMainGoal []
      let lean := match found.recordedLean with
        | .inl lean => s!"exact {refutation} ({lean})"
        | .inr lean => s!"exact {refutation} ({byBlock lean 4})"
      return (lean, ← knownBoth P type)
    catch _ => undo saved
  evalTactic (← `(tactic| contradiction))
  return ("contradiction", "Two of the facts say opposite things.")

/-- "This is a contradiction, since 1 is not even": one of the facts refutes something that follows from what is known and
from the other facts. -/
private def byRefuting (facts : Array ResolvedFact) (reason : ResolvedReason) : TacticM (String × InWords) := withMainContext do
  for fact in facts, i in [0:facts.size] do
    let some P ← negated? fact.prop | continue
    let saved ← saveState
    try
      let found ← proveClaimWithAudit P (facts.eraseIdxIfInBounds i) reason
      (← getMainGoal).assign (mkApp fact.pf found.pf)
      replaceMainGoal []
      let known ← match fact.pf, fact.lean? with
        | .fvar h, _ => pure (toString (← h.getUserName))
        | _, some lean => pure s!"(show {← ppExprOneLine fact.prop} from {lean})"
        | pf, none => pure s!"({← ppExprOneLine pf})"
      let lean := match found.recordedLean with
        | .inl lean => s!"exact {known} ({lean})"
        | .inr lean => s!"exact {known} ({byBlock lean 4})"
      return (lean, ← knownBoth P fact.prop)
    catch _ => undo saved
  throwError "no fact refutes another one"

/-- "Then (x, y) is a smaller solution. This is a contradiction.": whoever has just said that something is smaller than the smallest one need not name the choice. -/
private def byOppositeFacts' : TacticM (String × InWords) := do
  let saysSmaller ← withMainContext do
    let (some (h, _), some last) := (← smallest?, (← getGoalTracking).lastClaim?) | return false
    let some last := (← getLCtx).find? last | return false
    withSmallest h.type fun _ _ least _ => do
      return ((← instantiateMVars last.type).find? fun e => e.isAppOfArity ``LT.lt 4 && e.appArg! == least).isSome
  if saysSmaller then byMinimality else byOppositeFacts

private def contradiction : AskingElab := fun ref move prefixReason steps => do
  let .contradiction facts said := move | throwUnsupportedSyntax
  if (← getGoals).isEmpty then
    -- `x ∈ ∅` is already a contradiction, and saying so is not a mistake.
    if let some closed := (← getGoalTracking).lastClosedGoal? then
      if (← closed.withContext do whnfR (← closed.getType)).isConstOf ``False then if (← isKnownHere closed) || (← wasShown (mkConst ``False)) then return ()
    return ← logWarningAt ref "The proof is complete before this sentence."
  let isOfMinimality := facts.any fun fact => (fact.find? (·.isOfKind ``minimalityTerm)).isSome
  let (facts, reason, followUps) ← readReason facts said prefixReason
  let g ← getMainGoal
  if !(← g.withContext do whnfR (← g.getType)).isConstOf ``False then
    replaceMainGoal [← g.exfalso]
    recordLeanTactic "exfalso" .above
  let needed : Obligation :=
    { claim := mkConst ``False, facts, reason, solver? := some byContradictingFacts
      asSaid? := some (if isOfMinimality then byMinimality else if facts.isEmpty then byOppositeFacts' else byRefuting facts reason) }
  needed.closeGoal ref steps
  followUps.forM elabClause

@[distill_clause Move.contradiction] def elabContradiction : ClauseElab := fun ref reason => do
  let before := (← getGoals).length
  contradiction.clause ref reason
  let goals ← getGoals
  if goals.length < before then modifyGoalTracking fun gt => { gt with afterContradiction? := goals.head? }
@[distill_indented_section Move.contradiction]
def elabContradictionWithSteps := contradiction.section

/-! ## Contraposition -/

/-- Introduce everything before the last implication `P → Q` of the goal. If the goal is not an
implication, `P` is a fact that is known already, and it is assumed again: the only one there is, or
the one that `goal?` is about. -/
private partial def exposeImplication (ref : Syntax) (goal? : Option Expr) :
    TacticM (Expr × Expr) := withMainContext do
  let g ← getMainGoal
  let target ← whnfR (← g.getType)
  let intro (name : Name) := do
    let (_, g) ← g.intro name
    replaceMainGoal [g]
    recordLeanTactic s!"intro {name}" .above
    exposeImplication ref goal?
  if let .forallE name P Q _ := target then
    if Q.hasLooseBVars || !(← isProp P) then return ← intro name.eraseMacroScopes
    if !(← whnfR Q).isConstOf ``False then
      if (← whnfR Q).isForall && (← negated? Q).isNone then return ← intro (← mkPropHypName P)
      return (P, Q)
  let mut candidates := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || !(← isProp d.type) then continue
    let isMeant ← match goal? with
      | some goal => do isDefEq goal (← mkArrow (← opposite target) (← opposite d.type))
      | none => pure true
    if isMeant then candidates := candidates.push d
  match candidates with
  | #[d] =>
    let (_, g) ← g.revert #[d.fvarId]
    replaceMainGoal [g]
    recordLeanTactic s!"revert {d.userName}" .above
    return (d.type, target)
  | _ => throwErrorAt ref ("It is not clear which assumption this is about. Say what the " ++
      "contrapositive is, as in \"We prove the contrapositive: if x ∉ B, then x ∉ A.\"" : String)

private def contraposition : AskingElab := fun ref move _ steps => do
  let .contrapose goal? := move | throwUnsupportedSyntax
  let said? ← goal?.mapM fun goal => withMainContext (elabDistillProp goal)
  let (P, Q) ← exposeImplication ref said?
  let g ← getMainGoal
  g.withContext do
    let exact ← mkArrow (← opposite Q) (← opposite P)
    let isExact ← match said? with
      | some said => isDefEq said exact
      | none => pure true
    if isExact then
      if !steps.isEmpty then
        return ← elabStrayIndent ref steps
      return ← replaceMainGoal [← contrapose g P Q]
    let some said := said? | return ()
    -- What the writer says is not the contrapositive word for word, so it has to be enough.
    let h ← mkPropHypName said
    let needed : Obligation := { claim := ← g.getType, given := #[(h, said)] }
    let (pf, evidence) ← needed.prove ref steps
    let rest ← mkFreshExprSyntheticOpaqueMVar said
    g.assign (mkApp pf rest)
    replaceMainGoal [rest.mvarId!]
    let enough ← mkFreshHypName "enough"
    needed.record s!"have {enough} : {← ppExprOneLine needed.statement}" evidence
    recordLeanTactic s!"refine {enough} ?_" .below

@[distill_clause Move.contrapose] def elabContrapose := contraposition.clause
@[distill_indented_section Move.contrapose] def elabContraposeWithSteps := contraposition.section

end Distill.English
