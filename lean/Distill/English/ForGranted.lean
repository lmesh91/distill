import Distill.English.Introductions
import Distill.English.Otherwise

/-!
# What a sentence can take for granted

"There is an `x` such that P" and "If P, then Q" are facts, and a writer goes on as if `x` had been
chosen, or as if `P` were supposed. So if a sentence makes no sense or does not follow, it is read again
after that. What was done is a detail of the step.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

/-- The names in a sentence that nothing has. -/
private def unknownWords (body : Syntax) : TacticM (Array Name) := withMainContext do
  let lctx ← getLCtx
  let mut found := #[]
  for x in body.topDown do
    if !x.isIdent then continue
    -- `p.1` is about `p`.
    let name := x.getId.eraseMacroScopes.getRoot
    unless lctx.usesUserName name || found.contains name do found := found.push name
  return found

/-- Whether `type` says that there is an object with one of these names, alone or among other things: "m = 2 * k for some k, and n > 0". -/
private partial def namesOneOf (type : Expr) (names : Array Name) : Bool :=
  if let some (p, q) := type.and? then namesOneOf p.consumeMData names || namesOneOf q.consumeMData names else
  type.isAppOfArity ``Exists 2 && match type.appArg!.consumeMData with
    | .lam x _ body _ => names.contains x.eraseMacroScopes || namesOneOf body.consumeMData names
    | _ => false

private def takeApart (type : Expr) (lean : String) (ref : Syntax) : TacticM Unit := do
  let (pattern, _) ← withMainContext (patternOfFact type #[])
  let tactic := s!"have {pattern} := {lean}"
  let .ok stx := Parser.runParserCategory (← getEnv) `tactic tactic | throwErrorAt ref "cannot take this fact apart"
  -- Its objects have their own names as long as those are free.
  let fact ← withMainContext do (← Formula.of type).asFact (allInWords := true)
  withEnableInfoTree false <| withoutRecover <| evalTactic stx
  recordLeanTactic tactic
  recordImplicitDetail .unpack (say "Here we use that {fact}." [("fact", fact)]) tactic

/-- If the goal is about all objects, and a sentence mentions some of them by their names, introduce them. -/
private def introduceNamed (names : Array Name) : TacticM Bool := withMainContext do
  let rec isAbout : Expr → Bool
    | .forallE x _ body _ => names.contains x.eraseMacroScopes || isAbout body
    | _ => false
  unless isAbout (← whnfR (← getMainTarget)) do return false
  -- Without anything new, the sentence would fail in the same way again.
  let mut isNew := false
  repeat
    let .forallE x T .. ← withMainContext do whnfR (← getMainTarget) | break
    if ← withMainContext (isProp T) then break
    let x := x.eraseMacroScopes
    replaceMainGoal [(← (← getMainGoal).intro x).2]
    recordMove `intro [("names", toString x)] .above
    isNew := true
  return isNew

/-- Choose what a sentence mentions, or go to the case that it is about. Returns whether there was any. -/
private def takeForGranted (body : Syntax) : TacticM Bool := do
  if (← getGoals).isEmpty then return false
  let names ← unknownWords body
  if ← introduceNamed names then return true
  withMainContext do
    let facts ← (← getLCtx).decls.toArray.reverse.filterMap id |>.filterM fun d =>
      if d.isImplementationDetail then return false else isProp d.type
    for d in facts do
      let type := (← instantiateMVars d.type).consumeMData
      if namesOneOf type names then
        takeApart type (toString d.userName) body
        return true
    -- The last "If P, then Q", where P is one of the cases of a fact.
    for d in facts do
      let type := (← instantiateMVars d.type).consumeMData
      let some (P, Q) := type.arrow? | continue
      -- Each case is opened once.
      if ← facts.anyM fun fact => withReducible (isDefEq fact.type P) then continue
      -- In "if a is odd, then c is odd", nobody goes on with the case where `a` is even.
      let isInOther ← facts.anyM fun cases => do
        unless ← isCaseOf P cases.type do return false
        facts.anyM fun fact => do return fact.fvarId != cases.fvarId && (← isCaseOf fact.type cases.type)
      if isInOther then continue
      unless ← openCases P do continue
      for g in ← getGoals, i in [0:(← getGoals).length] do
        let some h ← g.withContext do (← getLCtx).findDeclRevM? fun h => do
            return if !h.isImplementationDetail && (← withReducible (isDefEq h.type P)) then some h.userName else none
          | continue
        goToGoal i
        let fact ← g.withContext do (← Formula.of P).asClaim
        recordImplicitDetail .split (say "Here we consider the case where {fact}." [("fact", fact)]) s!"-- {h}"
        takeApart Q s!"{d.userName} {h}" body
        return true
    -- "If n is even, then n = 2 * k for some k. Then …": the sentence is about that case.
    let conditionals := (← getGoalTracking).conditionals.map (·.1)
    for d in facts do
      unless conditionals.contains d.fvarId do continue
      let some (P, Q) := (← instantiateMVars d.type).consumeMData.arrow? | continue
      unless namesOneOf Q.consumeMData names do continue
      if ← facts.anyM fun fact => withReducible (isDefEq fact.type P) then continue
      let h ← openCaseWhere P
      takeApart Q s!"{d.userName} {h}" body
      return true
    return false

/-- Run `x` again, after what `body` takes for granted. Returns whether that worked. -/
partial def againForGranted (body : Syntax) (x : TacticM Unit) : TacticM Bool := do
  let saved ← saveState
  let known ← try withCurrHeartbeats (takeForGranted body) catch _ => pure false
  if known then
    try
      withCurrHeartbeats x
      return true
    catch _ =>
      if ← againForGranted body x then return true
  restoreState saved
  return false

end Distill.English
