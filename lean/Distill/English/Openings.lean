import Distill.English.KnownGoals
import Distill.English.Claims
import Distill.English.Construct
import Distill.English.Values

/-!
# How a sentence opens, and what is in parentheses after it

"By definition, …", "To show that P, …", "Conversely, …" and "Symmetric: …" say where in the proof a sentence
belongs or why it is true. The parentheses after a clause add a reason, facts or further clauses.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

/-- "Symmetric: …" goes to the part of the goal that says that something is symmetric. -/
private def goToPart (name : Syntax) : TacticM Unit := do
  let word := name.getId.eraseMacroScopes.toString.decapitalize
  let env ← getEnv
  let adjectives := (word :: adjectivesOf word).flatMap fun a =>
    ((conceptsSaid env (nextWord WordClass.adjective.key a)).filterMap (·.decl?) ++
      (findByPhrase env a).map (·.declName)).toList
  if adjectives.isEmpty then throwErrorAt name "'{word}' is not a property that is known here"
  finishKnownGoal
  -- The word can name a part as it is stated, or what that part says.
  let isPart (g : MVarId) : TacticM Bool := g.withContext do
    let target ← instantiateMVars (← g.getType)
    if target.getAppFn.constName?.any adjectives.contains then return true
    let objects := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail)
    adjectives.anyM fun a => objects.anyM fun x => do
      let some said ← observing? (mkAppM a #[x.toExpr]) | return false
      withoutModifyingState (isDefEq said target)
  unless ← goToPartWhere isPart do
    -- "Injectivity: …"
    let said := (word :: adjectivesOf word).find? (fun a => !(conceptsSaid env (nextWord WordClass.adjective.key a)).isEmpty)
    throwErrorAt name "there is no part left that says that something is {said.getD word}"

partial def elabDiscourse (d : Syntax) : TacticM ResolvedReason := do
  if d.isOfKind ``ddByReason then
    -- "By contrapositive, suppose that n is odd" does something before what comes after it.
    if ["contrapositive", "the contrapositive", "contraposition"].contains (phraseNodeToString d[2]).trimAscii.toString.toLower then
      let sentence ← ofExcept (Parser.runParserCategory (← getEnv) `distill_clause "We prove the contrapositive")
      elabClause (sentence.rewriteBottomUp fun stx => stx.setInfo (.fromRef d))
      return .none
    resolveReasonPhrase d[2] (phraseNodeToString d[2]) (!d[1].isNone)
  else if d.isOfKind ``ddByDefinition then resolveReasonPhrase d[0] "definition" false
  else if d.isOfKind ``ddPart then
    goToPart d[0]
    return .none
  else if d.isOfKind ``ddLetting then
    let values := d[1].getSepArgs
    defineObjects (values.map (·[0])) (values.map (·[2]))
    return .none
  else if d.isOfKind ``ddToShow then
    if !(← getGoals).isEmpty then
      -- "To see that f is injective, …" goes to that part of the goal.
      if let some claim := d[2].getArgs.back? then if claim.isOfKind ``dpProposition then
        let isThis (g : MVarId) : TacticM Bool := g.withContext do
          let saved ← saveState
          try withReducible (isDefEq (← g.getType) (← elabProp g claim)) catch _ => restoreState saved; return false
        let goals := (← getGoals).length
        unless ← isThis (← getMainGoal) do finishKnownGoal
        if goals > 1 && (← getGoals).length < goals then if ← isThis (← getMainGoal) then return .none
        if (← getGoals).isEmpty then return .none
        if ← goToPartWhere isThis then return .none
      let g ← getMainGoal
      let tgtWhnf ← g.withContext (whnf (← g.getType))
      if tgtWhnf.isAppOfArity ``Eq 3 || tgtWhnf.isAppOfArity ``Iff 2 then
        let shouldSplit ← try
          pure !(← g.withContext (isDefEq tgtWhnf (← elabProp g (d[2].getArgs.back?.getD d[2]))))
        catch _ => pure true
        if shouldSplit then try splitGoalExtOrIff catch _ => pure ()
    return .none
  else if d.isOfKind ``ddInductionCase then
    elabClause d[2]
    return .none
  else if d.isOfKind ``ddCaseHeader then
    let hdr := d[0]
    if hdr.isOfKind ``dchUnique then
      finishKnownGoal
      return .none
    let isDir := hdr.isOfKind ``dchIffDir || hdr.isOfKind ``dchDir || hdr.isOfKind ``dchConverse
    let isSecond := hdr.isOfKind ``dchConverse || (hdr.find? fun
      | .atom _ w => ["other", "reverse", "opposite", "second", "⇐", "⊇", "←"].contains w.trimAscii.toString
      | _ => false).isSome
    if isDir && !(← getGoals).isEmpty then
      -- "Hence A ⊆ B. Conversely, …": what comes before can be known by now.
      let goals := (← getGoals).length
      if isSecond then finishKnownGoal (byParts := true)
      if (← getGoals).length < goals then return .none
      let tgtWhnf ← (← getMainGoal).withContext (whnf (← (← getMainGoal).getType))
      if tgtWhnf.isAppOfArity ``Iff 2 || tgtWhnf.isAppOfArity ``Eq 3 then
        try splitGoalExtOrIff catch _ => pure ()
        if isSecond then finishKnownGoal
    return .none
  else return .none
where
  elabProp (g : MVarId) (claim : Syntax) : TacticM Expr := do
    let goals ← getGoals
    setGoals [g]
    try elabDistillProp claim finally setGoals goals

/-- What the parentheses after a clause add: a reason, more facts, and further clauses. -/
def inspectParens (parens : Array Syntax) (baseReason : ResolvedReason) :
    TacticM (ResolvedReason × Array Syntax × Array Syntax) := do
  let mut effReason := baseReason
  let mut extraFacts : Array Syntax := #[]
  let mut followUps : Array Syntax := #[]
  for p in parens do
    if p.isOfKind ``dparenSince then
      extraFacts := extraFacts ++ extractFactList p[2]
    else if p.isOfKind ``dparenReason || p.isOfKind ``dparenReasonSince then
      if p.isOfKind ``dparenReasonSince then extraFacts := extraFacts ++ extractFactList p[4]
      match ← resolveReasonOpt (Syntax.node .none `null #[p[1]]) with
      | .none => pure () | r => effReason := r
    else if p.isOfKind ``dparenWhich && p.getNumArgs >= 3 then
      let body := p[2]
      if body.getNumArgs >= 3 then
        let last := body[body.getNumArgs - 1]
        if last.isOfKind ``dflFacts then
          extraFacts := extraFacts ++ extractFactList last
      else if body.getNumArgs == 2 && body[1].getNumArgs >= 1 then
        match ← resolveReasonOpt body[1] with | .none => pure () | r => effReason := r
    else if p.isOfKind ``dparenLink then followUps := followUps.push p[3]
    else if p.isOfKind ``dparenClause then followUps := followUps.push p[1]
  return (effReason, extraFacts, followUps)

end Distill.English
