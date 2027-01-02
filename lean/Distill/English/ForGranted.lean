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
  -- After "Suppose that there are integers a and b with …", a sentence about them leaves nothing to the reader.
  if type.consumeMData.isAppOfArity ``Exists 2 && !lean.contains ' ' then return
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

/-- "If x ∈ A, then x ∈ B. So x ∈ C.", where the goal is that every x ∈ A is in C: the first sentence has begun the proof as "Suppose that x ∈ A" does.
Introduce what `d` supposes, if the goal supposes the same, and go on with what `d` says then. For `A = B` and "P if and only if Q", that is one of the two parts. -/
private def supposeAsIn (d : LocalDecl) (body : Syntax) : TacticM Bool := do
  let before ← saveState
  -- The statement has supposed that `n` is even already: "If n is even, then n = 2k for some k. Then …"
  let mut known := (← instantiateMVars d.type).consumeMData
  let mut use := toString d.userName
  repeat
    let some (P, Q) := known.arrow? | break
    let some h ← (← getLCtx).findDeclRevM? fun h => do
        return if !h.isImplementationDetail && (← withReducible (isDefEq h.type P)) then some h.userName else none
      | break
    known := Q.consumeMData
    use := s!"{use} {h}"
  if !known.isForall then
    takeApart known use body
    return true
  let target ← withMainContext do instantiateMVars (← getMainTarget)
  if target.eq?.isSome || (← whnfR target).iff?.isSome then
    try splitGoalExtOrIff catch _ => undo before; return false
  let split ← saveState
  for i in [0:(← getGoals).length] do
    split.restore
    goToGoal i
    let mut said := d.type
    let mut lean := toString d.userName
    let mut names : Array String := #[]
    let mut hasSupposed := false
    repeat
      let g ← getMainGoal
      let next? ← g.withContext do
        let .forallE x T rest _ := (← instantiateMVars said).consumeMData | return none
        let .forallE _ T' _ _ ← whnf (← g.getType) | return none
        unless ← withReducible (isDefEq T T') do return none
        let isFact ← isProp T
        -- "For every x" by itself supposes nothing.
        let name ← if isFact then mkPropHypName T else pure x.eraseMacroScopes
        if !isFact && (← getLCtx).usesUserName name then return none
        return some (name, rest, isFact)
      let some (name, rest, isFact) := next? | break
      let (h, g) ← g.intro name
      replaceMainGoal [g]
      said := rest.instantiate1 (.fvar h)
      names := names.push (toString name)
      hasSupposed := hasSupposed || isFact
    unless hasSupposed && !said.consumeMData.isForall do continue
    recordMove `intro [("names", " ".intercalate names.toList)]
    takeApart said (lean ++ String.join (names.toList.map (s!" {·}"))) body
    return true
  undo before
  return false

/-- Whether `d`, which says "if P, then Q", is one of several such sentences, and `next` is about all of them: "If P, then Q. If R, then Q. Therefore, S". A proof of `S` for the
last one alone would show nothing of the others. In "If P, then Q. If R, then S. Hence Q", the last one goes on, since `S` is neither what is to be shown nor what the others
say. Then `next` has to be in the same line: a new one is about everything above it. `facts` begins with the newest. -/
private def isOneOfSeveral (d : LocalDecl) (facts : Array LocalDecl) (next : Syntax) : TacticM Bool := do
  let some (P, Q) := (← instantiateMVars d.type).consumeMData.arrow? | return false
  let before? := facts[(facts.findIdx (·.fvarId == d.fvarId)) + 1]?.map (·.fvarId)
  let isOver ← pure (startsLine (← getFileMap).source next) <||> withReducible (isDefEq Q (← getMainTarget))
  facts.anyM fun other => do
    if other.fvarId == d.fvarId then return false
    let some (P', Q') := (← instantiateMVars other.type).consumeMData.arrow? | return false
    -- What the statement supposes can say the same as the sentence.
    if !(← isProp P') || (← withReducible (isDefEq P' P)) then return false
    -- Its case is over, or the writer is in it.
    if ← facts.anyM fun fact => withReducible (isDefEq fact.type P' <||> isDefEq fact.type (mkNot P')) then return false
    if ← withReducible (isDefEq Q' Q) then return true
    unless isOver do return false
    if before? == some other.fvarId then return true
    facts.anyM fun cases => do
      let type ← asCases (isDeep := true) cases.type
      isCaseOf P type <&&> isCaseOf P' type

/-- Choose what a sentence mentions, or go to the case that it is about. Returns whether there was any. -/
def takeForGranted (body : Syntax) : TacticM Bool := do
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
    -- "In both cases, P" is never about one of them.
    if (← getGoalTracking).isAboutAllCases then return false
    -- The last sentence can have begun the proof.
    if let some d := facts[0]? then
      if (← getGoalTracking).lastClaim? == some d.fvarId then if ← supposeAsIn d body then return true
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
      if !namesOneOf Q.consumeMData names && (← isOneOfSeveral d facts body) then continue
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
    let last? := (← getGoalTracking).lastClaim?
    for d in facts do
      unless conditionals.contains d.fvarId || last? == some d.fvarId do continue
      let some (P, Q) := (← instantiateMVars d.type).consumeMData.arrow? | continue
      -- "If n ≥ 3, then 8 divides a^n. Hence …", right after it
      unless namesOneOf Q.consumeMData names || (last? == some d.fvarId && (← isProp P)) do continue
      if ← facts.anyM fun fact => withReducible (isDefEq fact.type P) then continue
      if !namesOneOf Q.consumeMData names && (← isOneOfSeveral d facts body) then continue
      let h ← openCaseWhere P
      takeApart Q s!"{d.userName} {h}" body
      return true
    return false

/-- Run `x` with the time of one sentence. If that is not enough, it is an error like any other, and what comes next has its own time. -/
def inOwnTime (x : TacticM α) : TacticM α := do
  let start ← IO.getNumHeartbeats
  tryCatchRuntimeEx (withCurrHeartbeats x) fun e => do
    IO.setNumHeartbeats start
    if e.isRuntime then throwError "this takes too long to see. Add a step before it, or say with 'since' which facts it follows from" else throw e

/-- Run `x` again, which has failed with `e`, after what `body` takes for granted. If that does not help, this is what is wrong: after "there are a and b with …",
"Then a > b" is a sentence about these two that cannot be seen, and not one where nobody knows what `b` is. -/
partial def againForGranted (body : Syntax) (x : TacticM Unit) (e : Exception) : TacticM (Option Exception) := do
  let saved ← saveState
  let known ← try inOwnTime (takeForGranted body) catch _ => pure false
  let mut e := e
  if known then
    try
      inOwnTime x
      return none
    catch later =>
      let some last ← againForGranted body x later | return none
      e := last
  undo saved
  return some e

end Distill.English
