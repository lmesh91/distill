import Distill.Core.Connectives
import Distill.Core.Phrase
import Distill.English.Methods

/-!
# Routine steps

What a textbook leaves to the reader between two claims: unfold the definitions that they are about,
name the objects that a fact says exist, say which object shows that something exists, and do algebra.

    from `odd x` to `∃ a, x = 2 * a + 1`, or from `x * y = 2 * (2 * a * b + a + b) + 1` to `odd (x * y)`

The search is small and always the same: a definition is unfolded, a fact is taken apart, and an object
is one that the facts and the claim already mention. Each part is closed by a tactic of Lean. The result
is a script of ordinary tactics, for Code view.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

def expandUnfoldNames (env : Environment) (declName : Name) : List Name :=
  ((getUnfoldAliases env declName).toList ++ [declName]).eraseDups

/-- Run `dsimp` on the goal target and propositional hypotheses using registered definitions, returning unfolded names. -/
def dsimpGoalWithRegistryTracked (g : MVarId) : TacticM (MVarId × Array Name) := do
  let env ← getEnv
  let mentioned ← g.withContext do
    let facts ← (← getLCtx).decls.toArray.filterMapM fun d? => do
      let some d := d? | return none
      return if !d.isImplementationDetail && (← isProp d.type) then some d.type else none
    (facts.push (← g.getType)).mapM (instantiateMVars ·)
  let mut simpThms : SimpTheorems := {}
  let mut allUnfold : Array Name := #[]
  for concept in reachableConcepts env mentioned do
    for u in expandUnfoldNames env concept do
      if !allUnfold.contains u then
        allUnfold := allUnfold.push u
        try simpThms ← simpThms.addDeclToUnfold u catch _ => pure ()
  let ctx ← Simp.mkContext (config := {}) (simpTheorems := #[simpThms])
    (congrTheorems := ← getSimpCongrTheorems)
  let (tgt', stats0) ← g.withContext (Meta.dsimp (← g.getType) ctx)
  let mut stats := stats0
  let mut cur ← g.replaceTargetDefEq tgt'
  for decl in (← cur.withContext getLCtx).decls.toList.filterMap id do
    if !decl.isImplementationDetail && (← cur.withContext (isProp decl.type)) then
      let (ty', st') ← cur.withContext (Meta.dsimp decl.type ctx #[] stats)
      stats := st'
      try cur ← cur.replaceLocalDeclDefEq decl.fvarId ty' catch _ => pure ()
  let tgtWhnf ← cur.withContext (whnf (← cur.getType))
  if tgtWhnf.isAppOfArity ``And 2 || tgtWhnf.isAppOfArity ``Or 2 ||
     tgtWhnf.isAppOfArity ``Exists 2 || tgtWhnf.isForall || tgtWhnf.isConstOf ``False then
    try cur ← cur.replaceTargetDefEq tgtWhnf catch _ => pure ()
  let mut usedUnfolds : Array Name := #[]
  for orig in stats.usedTheorems.toArray do
    if let .decl d _ _ := orig then
      for u in allUnfold do
        if (d == u || d.getPrefix == u) && !usedUnfolds.contains u then
          usedUnfolds := usedUnfolds.push u
  return (cur, usedUnfolds)

/-! ## The search -/

/-- Run a tactic that is written as text, on `g` alone. `none` if it fails. -/
private def run? (g : MVarId) (lean : String) (heartbeats : Nat := 4000) : TacticM (Option (List MVarId)) := do
  let .ok stx := Parser.runParserCategory (← getEnv) `tactic lean | return none
  let saved ← saveState
  let goals ← getGoals
  let act : TacticM (Option (List MVarId)) := do
    setGoals [g]
    let messages ← Core.getMessageLog
    Term.withoutErrToSorry <| withoutRecover <| withEnableInfoTree false <| evalTactic stx
    Core.setMessageLog messages
    let left ← getGoals
    setGoals goals
    return some left
  let limited := withCurrHeartbeats <|
    withTheReader Core.Context (fun c => { c with maxHeartbeats := heartbeats * 1000 }) act
  let left? ← tryCatchRuntimeEx limited fun _ => return none
  if left?.isNone then restoreState saved
  return left?

private def closes (g : MVarId) (lean : String) : TacticM Bool := do
  let saved ← saveState
  let done := (← run? g lean) == some []
  if !done then restoreState saved
  return done

/-- `e`, where `a ∣ b` says that `b = a * k` for some `k`, and `y ∈ {f x | x ∈ A}` that there is such an `x`. -/
private def asExistence (e : Expr) : MetaM Expr := do
  let e := (← instantiateMVars e).consumeMData
  if !(e.isAppOf ``Dvd.dvd || e.isAppOf ``Membership.mem) then return e
  let e' ← whnf e
  return if e'.isAppOfArity ``Exists 2 then e' else e

/-- The facts that say that something exists, or say two things. -/
private def composite? (g : MVarId) : MetaM (Option LocalDecl) := g.withContext do
  (← getLCtx).decls.toArray.filterMap id |>.findM? fun d => do
    if d.isImplementationDetail || !(← isProp d.type) then return false
    let type ← asExistence d.type
    return type.isAppOfArity ``Exists 2 || type.isAppOfArity ``And 2

/-- Take apart what the facts say, as far as it goes without cases. Returns the script. -/
private partial def takeApart (g : MVarId) (fuel : Nat := 12) : TacticM (MVarId × Array String) := do
  let some d ← composite? g | return (g, #[])
  if fuel == 0 then return (g, #[])
  let fresh (base : String) : MetaM String := g.withContext do
    let lctx ← getLCtx
    return (((List.range 40).map fun i => if i == 0 then base else s!"{base}{i}").find? fun n =>
      !lctx.usesUserName (.mkSimple n)).getD base
  let type ← g.withContext (asExistence d.type)
  let pattern ← if type.isAppOfArity ``Exists 2 then do
      let x := match type.appArg! with
        | .lam x .. => cleanBinderName x false
        | _ => "x"
      pure s!"⟨{← fresh x}, {← fresh "h"}⟩"
    else pure s!"⟨{← fresh "h"}, {← fresh "k"}⟩"
  let lean := s!"obtain {pattern} := {d.userName}"
  let some [g'] ← run? g lean | return (g, #[])
  let (g', more) ← takeApart g' (fuel - 1)
  return (g', #[lean] ++ more)

/-- The terms of type `type` in `e` that could be the object that is asked for. -/
private partial def termsOf (type : Expr) (e : Expr) : MetaM (Array Expr) := do
  let mut found := #[]
  let mut left := #[e]
  repeat
    let some e := left.back? | break
    left := left.pop
    if found.size > 60 then break
    let e := e.consumeMData
    match e with
    | .app .. | .fvar _ =>
      if !e.hasLooseBVars && !found.contains e then
        if ← try withReducible (isDefEq (← inferType e) type) catch _ => pure false then
          if !e.isAppOf ``OfNat.ofNat then found := found.push e
      -- Instances and types are arguments too, but have no such terms.
      for a in e.getAppArgs do if a.isApp || a.isFVar then left := left.push a
    | .lam _ _ b _ | .forallE _ _ b _ => left := left.push b
    | _ => pure ()
  return found

/-- `(l - r) / c` for `l = c * k + r`, which is what `k` has to be if there is one. -/
private def solved? (x : Expr) (equation : Expr) : MetaM (Option Expr) := do
  let some (type, l, r) := equation.eq? | return none
  unless type.isConstOf ``Int || type.isConstOf ``Nat do return none
  let (l, r) := if l.containsFVar x.fvarId! then (r, l) else (l, r)
  if l.containsFVar x.fvarId! then return none
  let zero ← mkNumeral type 0
  let some product := r.find? fun s => s.isAppOfArity ``HMul.hMul 6 && (s.appArg! == x || s.appFn!.appArg! == x)
    | return none
  let c := if product.appArg! == x then product.appFn!.appArg! else product.appArg!
  if c.containsFVar x.fvarId! || c.nat?.isNone then return none
  let rest := r.replaceFVar x zero
  let top ← if ← withReducible (isDefEq rest zero) then pure l else mkAppM ``HSub.hSub #[l, rest]
  return some (← mkAppM ``HDiv.hDiv #[top, c])

/-- The products of two objects that facts name: `c = m * n * a` from `b = m * a` and `c = n * b`. -/
private def productsOf (type : Expr) (vars : Array Expr) : MetaM (Array Expr) := do
  unless type.isConstOf ``Int || type.isConstOf ``Nat do return #[]
  let vars := (vars.reverse.toList.take 4).toArray
  let mut found := #[]
  for a in vars, i in [0:vars.size] do
    for b in vars.extract (i + 1) vars.size do found := found.push (← mkAppM ``HMul.hMul #[a, b])
  return found

/-- The parts of "there are y and z such that P and Q", for any `y` and `z`. -/
private partial def partsOf (e : Expr) : MetaM (Array Expr) := do
  if e.isAppOfArity ``Exists 2 then
    return ← partsOf (mkApp e.appArg! (← mkFreshExprMVar e.appFn!.appArg!)).headBeta
  if let some (p, q) := e.and? then return (← partsOf p) ++ (← partsOf q)
  return #[e]

/-- What `x` could be, so that `body` holds: the likeliest first. -/
private def candidates (type : Expr) (body : Expr → MetaM Expr) : MetaM (Array Expr) := do
  let facts := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail)
  let mut found := #[]
  -- What makes a part of the claim one of the facts.
  let x ← mkFreshExprMVar type
  for part in ← partsOf (← body x) do
    -- A part that does not mention the object says nothing about what it is.
    if (part.find? (· == x)).isNone then continue
    for d in facts do
      let saved ← saveState
      if ← (withReducible (isDefEq part d.type)) then
        let v ← instantiateMVars x
        if !v.hasExprMVar then found := found.push v
      saved.restore
  let equation? ← withLocalDeclD `x type fun x => do
    let first := (ConnTree.ofVisible ``And (← body x)).leaves[0]!
    let some v ← solved? x first | return none
    return if v.containsFVar x.fvarId! then none else some v
  let mut others := #[]
  for d in facts.reverse do
    if ← isProp d.type then others := others ++ (← termsOf type (← instantiateMVars d.type))
    else if ← withReducible (isDefEq d.type type) then others := others.push d.toExpr
  let vars ← facts.filterM fun d => withReducible (isDefEq d.type type)
  others := others ++ (← termsOf type (← body x)) ++ (← productsOf type (vars.map (·.toExpr)))
  let all := found ++ equation?.toArray ++ others
  return (all.filter (!·.hasExprMVar)).foldl (init := #[]) fun out e => if out.contains e then out else out.push e

/-- The tactics that can close what is left of a routine step. -/
private def closers (goal : Expr) : MetaM (List String) := do
  let isEquation := goal.isAppOfArity ``Eq 3
  -- A general fact, such as `∀ x y, R x y → R y x`, for the facts that are known.
  let mut general := []
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← isProp d.type) then
      let type := (← instantiateMVars d.type).consumeMData
      if type.isForall && type.getForallBody.getAppFn == goal.getAppFn then
        general := s!"apply {d.userName} <;> first | assumption | (and_intros <;> assumption)" :: general
  -- Orders on other numbers than `omega` knows.
  let isOrder := [``LE.le, ``LT.lt, ``GE.ge, ``GT.gt].any goal.isAppOf
  return ["assumption", "rfl", "omega"] ++ (if isEquation then ["grobner"] else []) ++ general ++
    (if isOrder then ["grind"] else [])

/-- The facts that say what something means, as in `∀ x y, R x y ↔ P x y`, with their two sides. -/
private def equivalences : MetaM (Array (String × Expr × Expr)) := do
  let mut found := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || !(← isProp d.type) then continue
    let type := (← instantiateMVars d.type).consumeMData
    let some (p, q) := type.getForallBody.iff? | continue
    if type.isForall then
      found := found.push (s!"{d.userName}{String.join (List.replicate type.getForallBinderNames.length " _")}", p, q)
  return found

/-- Add what the facts mean by such an equivalence, if that names an object or says two things. -/
private def throughMeanings (g : MVarId) : TacticM (MVarId × Array String) := do
  let mut g := g
  let mut script := #[]
  let (meanings, decls) ← g.withContext do return (← equivalences, (← getLCtx).decls.toArray.filterMap id)
  for (meaning, p, q) in meanings do
    unless q.isAppOf ``Exists || q.isAppOf ``And do continue
    for d in decls do
      if d.isImplementationDetail || !(← g.withContext (isProp d.type)) then continue
      let type := (← instantiateMVars d.type).consumeMData
      unless type.getAppFn == p.getAppFn && type.getAppNumArgs == p.getAppNumArgs do continue
      let name ← g.withContext do return (← getLCtx).getUnusedName `h
      let lean := s!"have {name} := ({meaning}).1 {d.userName}"
      if let some [g'] ← run? g lean then g := g'; script := script.push lean
  return (g, script)

/-- Find a script that closes `g`. -/
private partial def close? (g : MVarId) (fuel : Nat) : TacticM (Option String) := g.withContext do
  let given ← g.getType
  let goal ← asExistence given
  if goal.isAppOfArity ``Exists 2 then
    if !given.isAppOf ``Exists then
      for lean in ["assumption", "omega"] do if ← closes g lean then return some lean
    if fuel == 0 then return none
    let type := goal.appFn!.appArg!
    let pred := goal.appArg!
    for w in (← candidates type fun x => return (mkApp pred x).headBeta).toList.take 24 do
      let saved ← saveState
      let rest ← mkFreshExprSyntheticOpaqueMVar (mkApp pred w).headBeta
      g.assign (mkApp4 (mkConst ``Exists.intro goal.getAppFn.constLevels!) type pred w rest)
      if let some more ← close? rest.mvarId! (fuel - 1) then
        return some s!"refine ⟨{← ppExprClean w}, ?_⟩; {more}"
      restoreState saved
    return none
  if goal.isAppOfArity ``And 2 then
    let saved ← saveState
    let (p, q) := (goal.appFn!.appArg!, goal.appArg!)
    let (left, right) := (← mkFreshExprSyntheticOpaqueMVar p, ← mkFreshExprSyntheticOpaqueMVar q)
    g.assign (mkApp4 (mkConst ``And.intro) p q left right)
    if let some first ← close? left.mvarId! fuel then
      if let some second ← close? right.mvarId! fuel then
        return some s!"refine ⟨?_, ?_⟩; ({first}); {second}"
    restoreState saved
    return none
  for lean in ← closers goal do
    if ← closes g lean then return some lean
  if fuel > 0 then
    for (meaning, p, _) in ← equivalences do
      unless p.getAppFn == goal.getAppFn && p.getAppNumArgs == goal.getAppNumArgs do continue
      let saved ← saveState
      let lean := s!"refine ({meaning}).2 ?_"
      if let some [g'] ← run? g lean then
        if let some more ← close? g' fuel then return some s!"{lean}; {more}"
      restoreState saved
  if goal.isAppOfArity ``Or 2 then
    for (side, tactic) in [(goal.appFn!.appArg!, "left"), (goal.appArg!, "right")] do
      let saved ← saveState
      if let some [g'] ← run? g tactic then
        if !(← instantiateMVars side).isAppOf ``Or || fuel > 0 then
          if let some more ← close? g' (fuel - 1) then return some s!"{tactic}; {more}"
      restoreState saved
  return none

/-- `close?`, or a proof for each case of a fact that says "P or Q". -/
private partial def closeInCases? (g : MVarId) (fuel : Nat) : TacticM (Option String) := do
  if let some lean ← close? g 3 then return some lean
  if fuel == 0 then return none
  let decls ← g.withContext do return (← getLCtx).decls.toArray.filterMap id |>.reverse
  for d in decls do
    if d.isImplementationDetail then continue
    if !(← g.withContext (instantiateMVars d.type)).consumeMData.isAppOfArity ``Or 2 then continue
    let saved ← saveState
    let split := s!"rcases {d.userName} with {d.userName} | {d.userName}"
    if let some [left, right] ← run? g split then
      if let some first ← closeInCases? left (fuel - 1) then
        if let some second ← closeInCases? right (fuel - 1) then
          return some s!"{split}; ({first}); {second}"
    restoreState saved
  return none

/-- Give each fact `¬ ∃ k, n = 2 * k` the only `k` that it could be, so that arithmetic can use it. -/
private def instantiateNegations (g : MVarId) : TacticM (MVarId × Array String) := do
  let mut g := g
  let mut script := #[]
  let decls ← g.withContext do return (← getLCtx).decls.toArray.filterMap id
  for d in decls do
    if d.isImplementationDetail then continue
    let type := (← g.withContext (instantiateMVars d.type)).consumeMData
    let .forallE _ dom (.app (.const ``Not _) equation) _ := type | continue
    let lean? ← g.withContext do
      withLocalDeclD `x dom fun x => do
        let some v ← solved? x (equation.instantiate1 x) | return none
        if v.containsFVar x.fvarId! then return none
        return some s!"have := {d.userName} ({← ppExprClean v})"
    if let some lean := lean? then
      if let some [g'] ← run? g lean then g := g'; script := script.push lean
  return (g, script)

/-- Close `g` by a routine step, and return the Lean for it. Definitions are unfolded only if it cannot
be done without. -/
def routine? (g : MVarId) : TacticM (Option String) := do
  let saved ← saveState
  let goals ← getGoals
  let g ← withoutAuxDecls g
  let close (g : MVarId) (script : Array String) : TacticM (Option String) := do
    let mut (g, script) := (g, script)
    -- "If P, then Q" and "every x ∈ A is in B" are shown for the objects and facts that they start with.
    while (← g.getType).consumeMData.isForall do
      let name ← g.withContext do
        let .forallE x T .. := (← g.getType).consumeMData | return `h
        let base := if ← isProp T then `h else x.eraseMacroScopes
        return (← getLCtx).getUnusedName base
      let some [g'] ← run? g s!"intro {name}" | break
      (g, script) := (g', script.push s!"intro {name}")
    let negations := "simp only [not_or, not_exists, not_and, Classical.not_not] at *"
    -- In the Lean that is shown, other facts can be in scope, and then this can have nothing to do.
    if let some [g'] ← run? g negations then (g, script) := (g', script.push s!"(try {negations})")
    let (g₀, meanings) ← throughMeanings g
    script := script ++ meanings
    let (g₁, parts) ← takeApart g₀
    let (g₂, more) ← instantiateNegations g₁
    let some last ← closeInCases? g₂ 2 | return none
    return some ("; ".intercalate (script ++ parts ++ more |>.push last).toList)
  try
    let before ← saveState
    let mut found? ← close g #[]
    if found?.isNone then
      restoreState before
      let (g, unfolded) ← dsimpGoalWithRegistryTracked g
      unless unfolded.isEmpty do
        found? ← close g #[s!"dsimp only [{", ".intercalate (unfolded.toList.map toString)}] at *"]
    if found?.isSome then setGoals goals else restoreState saved
    return found?
  catch _ =>
    restoreState saved
    return none

/-- `routine?` as a tactic. -/
@[tactic Distill.Core.routineTactic] def elabRoutine : Tactic := fun _ => do
  if (← routine? (← getMainGoal)).isNone then throwError "this is not a routine step"

/-- `routine?` as a run of the method that names it, if a library does. What is recorded are the tactics
that it found. -/
def runRoutine? (g : MVarId) : TacticM (Option MethodRun) := do
  let env ← getEnv
  let some method := (allMethods env).find? (·.tactics.any (·.isOfKind ``routineTactic)) | return none
  let some script ← routine? g | return none
  let .ok tactic := Parser.runParserCategory env `tactic s!"({script})" | return none
  return some { method, tactic }

end Distill.English
