import Distill.English.HypothesisNames

/-!
# Opening and splitting goals

Introducing what a goal is about before the first sentence, splitting `A = B` into two inclusions and `P ↔ Q`
into two directions, and going to another goal or to the part of a goal that a sentence is about.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

def membershipElemType? (ty : Expr) : MetaM (Option Expr) := do
  try
    let u ← mkFreshLevelMVar
    let elemM ← mkFreshExprMVar (some (mkSort (.succ u)))
    let _ ← synthInstance (← mkAppM ``Membership #[elemM, ty])
    let elemTy ← instantiateMVars elemM
    return if elemTy.hasExprMVar then none else some elemTy
  catch _ => return none

/-- Whether the sentence takes `X` for granted, as "Let x ∈ X" does. "Let X ∈ F" introduces it, and a sentence without an `X` may call it something else. -/
private partial def takesForGranted (sentence : Syntax) (x : Name) : Bool := !introduces sentence && (sentence.find? (·.getId == x)).isSome
where introduces (stx : Syntax) : Bool := (stx.isOfKind ``«term_∈_» && stx[0].getId == x) || stx.getArgs.any introduces

/-- What the goal is about before anything is said of it. `for?` is the sentence that comes next. -/
partial def introLeadingAmbientBinders (for? : Option Syntax := none) (isWanted : Name → Bool := fun _ => true) : TacticM Unit := do
  if (← getGoals).isEmpty then return ()
  let g ← getMainGoal
  let name? ← g.withContext do
    -- Only what the goal itself says "for all" about: `A ⊆ B` unfolds to a `∀` too.
    let tw ← whnfR (← g.getType)
    if tw.isForall && !tw.isArrow then
      let dom ← whnf tw.bindingDomain!
      let isAmbient := dom.isSort || (← membershipElemType? dom).isSome ||
        (dom.isForall && (dom.bindingBody!.isProp || dom.bindingBody!.isSort))
      -- "For all X ∈ A", where the elements of `A` are sets, too
      let isMember := for?.any (!takesForGranted · tw.bindingName!) && match tw.bindingBody!.consumeMData with
        | .forallE _ fact _ _ => fact.isAppOfArity ``Membership.mem 5 && fact.appArg! == .bvar 0
        | _ => false
      pure (if isAmbient && !isMember && isWanted tw.bindingName!.eraseMacroScopes then some tw.bindingName! else none)
    else pure none
  if let some nm := name? then
    let (_, g') ← g.intro nm
    replaceMainGoal [g']
    recordMove `intro [("names", toString nm)] .above
    introLeadingAmbientBinders for? isWanted

partial def introLeadingPropArrows : TacticM Unit := do
  if (← getGoals).isEmpty then return ()
  let g ← getMainGoal
  let dom? ← g.withContext do
    let tw ← whnf (← g.getType)
    if tw.isArrow then
      if !(← whnf tw.bindingBody!.consumeMData).isConstOf ``False then
        if ← isProp tw.bindingDomain! then pure (some tw.bindingDomain!) else pure none
      else pure none
    else pure none
  if let some dom := dom? then
    let hName ← g.withContext (mkPropHypName dom "h")
    let (_, g') ← g.intro hName
    replaceMainGoal [g']
    recordMove `intro [("names", toString hName)] .above
    introLeadingPropArrows

/-- "x ∈ A if and only if x ∈ B" is about every `x`. Whoever shows both directions of it does so for one of them. -/
partial def introForDirections : TacticM Unit := do
  let g ← getMainGoal
  let name? ← g.withContext do
    let .forallE name domain _ _ ← whnfR (← g.getType) | return none
    unless ← forallTelescopeReducing (← g.getType) fun _ claim => return claim.isAppOfArity ``Iff 2 do return none
    return some (if ← isProp domain then none else some name)
  let some name? := name? | return
  match name? with
  | some name =>
    replaceMainGoal [(← g.intro name).2]
    recordMove `intro [("names", toString name)] .above
  -- "For every m > 0, …"
  | none => introLeadingPropArrows
  if (← getMainGoal) != g then introForDirections

def introLeadingBindersAndArrows (for? : Option Syntax := none) : TacticM Unit := do
  introLeadingAmbientBinders for?; introLeadingPropArrows

def applyRegisteredExt (g : MVarId) : TacticM (Option (List MVarId)) := do
  let lemmas ← g.withContext do extLemmasFor (← whnf (← g.getType))
  for extName in lemmas do
    let s ← saveState
    try
      let subgoals ← g.apply (← mkConstWithFreshMVarLevels extName)
      recordSplitSubgoals subgoals
      recordMove `extensionality [("lemma", toString extName)]
      recordImplicitDetail .split "We apply extensionality." s!"apply {extName}"
      return some subgoals
    catch _ => restoreState s
  return none

def unfoldEqViaExt (g : MVarId) (targetWhnf : Expr) : TacticM (MVarId × Expr) := do
  if targetWhnf.isAppOfArity ``Eq 3 then
    if let some subgoals ← applyRegisteredExt g then
      replaceMainGoal subgoals
      let g0 ← getMainGoal
      return (g0, ← g0.withContext (whnf (← g0.getType)))
  return (g, targetWhnf)

def splitGoalExtOrIff : TacticM Unit := do
  introLeadingBindersAndArrows
  withMainContext do
    let g ← getMainGoal
    -- "Therefore A = B" can come after both parts.
    modifyGoalTracking fun gt => { gt with generalGoals := gt.generalGoals.push g }
    let tgtWhnf ← whnf (← g.getType)
    if tgtWhnf.isAppOfArity ``Eq 3 then
      match ← applyRegisteredExt g with
      | some subgoals => replaceMainGoal subgoals
      | none => throwError "no registered extensionality lemma applies to '{← ppExpr tgtWhnf}'"
    else if tgtWhnf.isAppOfArity ``Iff 2 then
      let subgoals ← g.apply (← mkConstWithFreshMVarLevels ``Iff.intro)
      recordMove `split
      recordImplicitDetail .split "We show both directions." "constructor"
      replaceMainGoal subgoals
    else
      throwError "cannot split goal '{← ppExpr tgtWhnf}' into mutual inclusions or directions"

/-- Go on with another goal. Those before it are left for later. -/
def goToGoal (i : Nat) : TacticM Unit := do
  if i == 0 then return
  setGoals ((← getGoals).rotateLeft i)
  recordLeanTactic (if i == 1 then "rotate_left" else s!"rotate_left {i}")

/-- Go on with the parts of the goal, one after another, if it is a statement with several of them. With
`unfolds`, that can be what a definition says: "bijective" is injective and surjective. -/
partial def splitIntoParts (unfolds := false) : TacticM Bool := do
  let g ← getMainGoal
  if unfolds then
    let some (name, meaning) ← g.withContext (partsByDefinition? g 3) | return false
    let whole := g
    let goal ← g.withContext (Formula.of meaning (inWords := true))
    if let some concept := findByDecl? (← getEnv) name then
      recordImplicitDetail .unfold (← (Move.reduce goal { definition? := some concept } : Move Formula Reason).say).oneLine
        s!"show {← g.withContext (ppExprOneLine meaning)}"
    let g ← g.replaceTargetDefEq meaning
    recordLeanTactic s!"show {← g.withContext (ppExprOneLine meaning)}"
    replaceMainGoal [g]
    let isSplit ← splitIntoParts
    modifyGoalTracking fun gt => { gt with generalGoals := gt.generalGoals.push whole }
    return isSplit
  let isSplit ← g.withContext do
    let target ← whnfR (← instantiateMVars (← g.getType))
    let some name := target.getAppFn.constName? | return false
    if name == ``Iff || name == ``Eq || name == ``Exists then return false
    return isStructure (← getEnv) name && (← isProp target)
  unless isSplit do return false
  let saved ← saveState
  try
    let parts ← g.constructor
    recordSplitSubgoals parts
    modifyGoalTracking fun gt => { gt with generalGoals := gt.generalGoals.push g }
    replaceMainGoal parts
    recordLeanTactic "constructor"
    return parts.length > 1
  catch _ =>
    undo saved
    return false
where
  /-- The definition that the goal is, and what it says, if that is "P and Q". -/
  partsByDefinition? (g : MVarId) (fuel : Nat) : MetaM (Option (Name × Expr)) := do
    let goal ← instantiateMVars (← g.getType)
    let mut e := goal
    for _ in [0:fuel] do
      let some next ← unfoldDefinition? e | return none
      e := next.headBeta
      if e.isAppOfArity ``And 2 then return goal.getAppFn.constName?.map (·, e)
    return none

/-- Go to the goal that `isIt` is true of. It can be a part of one of the goals. Returns whether there is one. -/
def goToPartWhere (isIt : MVarId → TacticM Bool) : TacticM Bool := do
  let saved ← saveState
  -- `P ∧ Q ∧ R` is taken apart in two steps.
  for _ in [0:4] do
    for g in ← getGoals, i in [0:(← getGoals).length] do
      if ← isIt g then
        goToGoal i
        return true
    let mut isSplit := false
    for _ in ← getGoals do
      if ← splitIntoParts then isSplit := true; break
      if (← getGoals).length > 1 then goToGoal 1
    unless isSplit do
      for _ in ← getGoals do
        if ← splitIntoParts (unfolds := true) then isSplit := true; break
        if (← getGoals).length > 1 then goToGoal 1
    unless isSplit do break
  undo saved
  return false

end Distill.English
