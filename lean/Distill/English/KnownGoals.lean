import Distill.English.HypothesisNames

/-!
# Goals that the facts settle

The cases of a disjunction, and goals that are done because the facts say all of their parts or cases. A writer
goes on with something else and does not say again what has been shown.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

/-- Eliminate `h : tree.ty` in `g`, returning one goal per leaf with its hypothesis name.
Intermediate disjunction hypotheses are cleared so the context matches the recorded `rcases`. -/
private partial def elimDisjunction (g : MVarId) (h : Expr) (tree : ConnTree)
    (used : Array Name := #[]) : MetaM (Array (MVarId × Name)) := do
  let .node _ l r := tree | return #[(g, (← g.withContext h.fvarId!.getUserName))]
  let goalTy ← g.getType
  let mkBranch (side : ConnTree) (used : Array Name) : MetaM (Expr × Name) := g.withContext do
    let name ← mkPropHypName side.ty "h" used
    return (← mkFreshExprSyntheticOpaqueMVar (mkForall name .default side.ty goalTy), name)
  let intoLeaves (m : Expr) (side : ConnTree) (used : Array Name) := do
    let (fv, g') ← m.mvarId!.intro1P
    let out ← elimDisjunction g' (mkFVar fv) side used
    if side matches .leaf _ then return out
    out.mapM fun (g'', name) => return (← g''.tryClear fv, name)
  let (mLeft, _) ← mkBranch l used
  let outL ← intoLeaves mLeft l used
  let used := used ++ outL.map (·.2)
  let (mRight, _) ← mkBranch r used
  let outR ← intoLeaves mRight r used
  g.assign (mkAppN (mkConst ``Or.elim) #[l.ty, r.ty, goalTy, h, mLeft, mRight])
  return outL ++ outR

/-- Split the goal into the cases of `h : tree.ty`. -/
def splitDisjunction (h : Expr) (name : Name) (tree : ConnTree) (place : TacticPlace) : TacticM Unit := do
  let rest := (← getGoals).tail
  let branches ← elimDisjunction (← getMainGoal) h tree
  modifyGoalTracking fun st =>
    { st with caseBranchGoals := branches.foldl (·.insert ·.1) st.caseBranchGoals }
  setGoals ((branches.map (·.1)).toList ++ rest)
  let pattern := tree.pattern " | " "(" ")" (branches.map (·.2))
  recordMove `cases [("fact", toString name), ("pattern", pattern)] place

/-- `x ∈ A ∪ B` as `x ∈ A ∨ x ∈ B`, and with `isDeep` also `A` and `B`, if they are unions. -/
private partial def asCases (e : Expr) (isDeep : Bool) : MetaM Expr := do
  let some (p, q) := orOf? (← whnf e) | return e
  if isDeep then return mkOr (← asCases p isDeep) (← asCases q isDeep) else return mkOr p q
where orOf? (e : Expr) : Option (Expr × Expr) := match_expr e with | Or p q => some (p, q) | _ => none

/-- Whether `type` says that `claim` or something else holds. -/
def isCaseOf (claim type : Expr) : MetaM Bool := do
  let tree := ConnTree.ofVisible ``Or (← instantiateMVars type)
  if tree matches .leaf _ then return false
  tree.leaves.anyM fun leaf => withoutModifyingState (withReducible (isDefEq leaf claim))

/-- If a fact says that `claim` or something else holds, split the goal into these cases. The fact can also be that something is in a union,
which nobody has to say in other words before "Case 1: x ∈ A". -/
partial def openCases (claim : Expr) : TacticM Bool := withMainContext do
  -- After "Case 1: x ∈ B", the other case is that `x` is not in `B`, whatever it is called.
  let isOpen := (← getGoals).any (← getGoalTracking).caseBranchGoals.contains
  let facts ← (← getLCtx).decls.toArray.reverse.filterMap id |>.filterM fun d => return !d.isImplementationDetail && (← isProp d.type)
  for (look, isUnion) in [(pure, false), (asCases (isDeep := false), true), (asCases (isDeep := true), true)] do
    let trees ← facts.filterMapM fun d => do
      let tree := ConnTree.ofVisible ``Or (← look (← instantiateMVars d.type))
      if tree matches .leaf _ then return none
      return if ← tree.leaves.anyM fun leaf => withReducible (isDefEq leaf claim) then some (d, tree) else none
    -- If `x` is in several unions with `A`, only the cases after this one say which is meant. So this is not decided here.
    if isUnion && (isOpen || trees.size > 1) then return false
    for (d, tree) in trees do
        let count := tree.leaves.size
        if let some said := (← getGoalTracking).caseCount? then
          if said != count then throwError "there are {caseCountWord count} cases, not {caseCountWord said}"
        modifyGoalTracking fun gt => { gt with caseCount? := none }
        splitDisjunction d.toExpr d.userName tree .above
        return true
  -- To show that "P or Q" is false, suppose it, and then these are the cases.
  let g ← getMainGoal
  let some refuted ← negated? (← instantiateMVars (← g.getType)) | return false
  unless ← isCaseOf claim refuted do return false
  -- "Hence it is not true that …" says it again after the cases.
  modifyGoalTracking fun gt => { gt with generalGoals := gt.generalGoals.push g }
  let h ← mkPropHypName refuted
  let (_, g) ← g.intro h
  replaceMainGoal [g]
  recordMove `intro [("names", toString h)] .above
  openCases claim

/-- What the facts say, one part of "P and Q" at a time, with proofs and the Lean for them. -/
partial def factParts : MetaM (Array (Expr × Expr × String)) := do
  let mut parts := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← isProp d.type) then
      parts := parts ++ partsOf (← instantiateMVars d.type) d.toExpr (toString d.userName)
  return parts
where
  partsOf (type pf : Expr) (lean : String) : Array (Expr × Expr × String) :=
    match_expr type with
    | And P Q => partsOf P (mkApp3 (mkConst ``And.left) P Q pf) s!"{lean}.1" ++
        partsOf Q (mkApp3 (mkConst ``And.right) P Q pf) s!"{lean}.2"
    | _ => #[(type, pf, lean)]

/-- Close the main goal if a fact says it already, or if facts say both parts of `A = B` or `P ↔ Q`. The
writer goes on with something else, and does not say again what has been shown. With `byParts`, "So P. Similarly, Q." also finishes
the goal that P and Q. With `asSaid`, one fact has to say the goal by itself, and what is said after it can still use what was known. -/
partial def finishKnownGoal (byParts := false) (asSaid := false) : TacticM Unit := do
  let g ← getMainGoal
  -- "Thus the claim holds for every n" is known then, and is not the step that is missing.
  if ← isStepNotBegun g then return ()
  if asSaid then
    let next ← g.withContext do mkFreshExprSyntheticOpaqueMVar (← g.getType)
    let some lean ← fact? g | return ()
    replaceMainGoal []
    recordGoalClosed g
    modifyGoalTracking fun gt => { gt with afterClosed? := some next.mvarId! }
    return ← recordLeanTactic s!"exact {lean}"
  let known ← known? g
  let known ← if known.isNone && byParts then parts? g else pure known
  let some lean := known | return ()
  replaceMainGoal []
  recordGoalClosed g
  recordLeanTactic lean
where
  /-- Each part of the goal is a fact. -/
  parts? (g : MVarId) : TacticM (Option String) := g.withContext do
    let facts := (← factParts).reverse
    let rec prove? (goal : Expr) : MetaM (Option (Expr × String)) := do
      for (type, pf, lean) in facts do
        if ← withReducible (isDefEq type goal) then return some (pf, lean)
      let some (p, q) := goal.and? | return none
      let some (a, leanA) ← prove? p | return none
      let some (b, leanB) ← prove? q | return none
      return some (mkApp4 (mkConst ``And.intro) p q a b, s!"⟨{leanA}, {leanB}⟩")
    let some (pf, lean) ← prove? (← instantiateMVars (← g.getType)) | return none
    g.assign pf
    return some s!"exact {lean}"
  fact? (g : MVarId) : TacticM (Option String) := g.withContext do
    let target ← instantiateMVars (← g.getType)
    -- "If x ∈ A, then x ∈ B" says that `A ⊆ B`.
    let meaning ← if target.isForall || target.hasSorry then pure target else withReducibleAndInstances (whnfD target)
    for d in (← getLCtx).decls.toList.reverse.filterMap id do
      if d.isImplementationDetail then continue
      let saysMeaning ← pure (meaning.isForall && d.type.isForall) <&&> withReducibleAndInstances (isDefEq d.type meaning)
      if ← pure saysMeaning <||> withReducible (isDefEq d.type target) then
        g.assign (← if saysMeaning then mkExpectedTypeHint d.toExpr target else pure d.toExpr)
        return some (toString d.userName)
    return none
  /-- "If P, then G" and "if Q, then G" show `G`, when `P ∨ Q` is known. -/
  cases? (g : MVarId) : TacticM (Option String) := g.withContext do
    let target ← instantiateMVars (← g.getType)
    let facts ← (← getLCtx).decls.toArray.filterMap id |>.filterM fun d => do
      return !d.isImplementationDetail && (← isProp d.type)
    let rec fromCases (h : Expr) (lean : String) : ConnTree → TacticM (Option (Expr × String))
      | .leaf P => do
        for d in facts do
          let type := (← instantiateMVars d.type).consumeMData
          -- "If Q, this contradicts …" says that `Q` is false.
          let some (P', Q) := type.arrow? <|> type.not?.map (·, mkConst ``False) | continue
          if (← withReducible (isDefEq P' P)) && (← withReducible (isDefEq Q target)) then
            return some (mkApp d.toExpr h, s!"{d.userName} {lean}")
        return none
      | .node _ l r => do
        let side (part : ConnTree) : TacticM (Option (Expr × String)) :=
          withLocalDeclD `h part.ty fun x => do
            let some (pf, lean) ← fromCases x "h" part | return none
            return some (← mkLambdaFVars #[x] pf, s!"(fun h => {lean})")
        let some (left, leftLean) ← side l | return none
        let some (right, rightLean) ← side r | return none
        return some (mkAppN (mkConst ``Or.elim) #[l.ty, r.ty, target, h, left, right], s!"({lean}).elim {leftLean} {rightLean}")
    -- "If P, then G" and "if not P, then G"
    for d in facts do
      let some (P, Q) := (← instantiateMVars d.type).consumeMData.arrow? | continue
      if (← withReducible (isDefEq Q target)) && (← isProp P) then
        for d' in facts do
          let some (P', Q') := (← instantiateMVars d'.type).consumeMData.arrow? | continue
          if (← withReducible (isDefEq P' (mkNot P))) && (← withReducible (isDefEq Q' target)) then
            g.assign (← mkAppM ``Classical.byCases #[d.toExpr, d'.toExpr])
            return some s!"exact Classical.byCases {d.userName} {d'.userName}"
    for (type, h, name) in ← factParts do
      -- "x ∈ A ∪ B" is "x ∈ A or x ∈ B".
      let type ← if type.isAppOf ``Membership.mem then whnf type else pure type
      let tree := ConnTree.ofVisible ``Or type
      if tree matches .leaf _ then continue
      if let some (pf, lean) ← fromCases h name tree then
        g.assign pf
        return some s!"exact {lean}"
    return none
  /-- "Then f is a bijection", where the goal is that there is one. -/
  some? (g : MVarId) : TacticM (Option String) := g.withContext do
    let some h := (← getGoalTracking).lastClaim? | return none
    let some d := (← getLCtx).find? h | return none
    let goal ← whnf (← g.getType)
    unless goal.isAppOfArity ``Exists 2 do return none
    -- "Then p ∣ n", where `p` is known to be prime, and a prime divisor of `n` is asked for.
    let facts := (← factParts).reverse
    let last := (ConnTree.ofVisible ``And (← instantiateMVars d.type)).leaves
    let rec shown? : ConnTree → MetaM (Option (Expr × String))
      | .leaf type => do
        for (known, pf, lean) in facts do
          if ← withReducible (isDefEq type known) then return some (pf, lean)
        return none
      | .node _ l r => do
        let some (p, lean) ← shown? l | return none
        let some (q, lean') ← shown? r | return none
        return some (← mkAppM ``And.intro #[p, q], s!"⟨{lean}, {lean'}⟩")
    let x ← mkFreshExprMVar goal.appFn!.appArg!
    let tree := ConnTree.ofVisible ``And (mkApp goal.appArg! x).headBeta
    unless ← tree.leaves.anyM fun leaf => last.anyM fun said => withReducible (isDefEq leaf said) do return none
    let x ← instantiateMVars x
    if x.hasExprMVar then return none
    let some (pf, lean) ← shown? (.ofVisible ``And (mkApp goal.appArg! x).headBeta) | return none
    g.assign (mkApp4 (mkConst ``Exists.intro goal.getAppFn.constLevels!) goal.appFn!.appArg! goal.appArg! x pf)
    unless tree matches .leaf _ do
      recordImplicitDetail .detail (say "This is what was to be shown for {x}." [("x", ← (← Formula.of x).phrase)]) "-- found"
    return some s!"exact Exists.intro _ {lean}"
  known? (g : MVarId) : TacticM (Option String) := do
    if let some h ← fact? g then return some s!"exact {h}"
    if let some lean ← cases? g then return some lean
    let target ← g.withContext do whnfR (← instantiateMVars (← g.getType))
    if let some lean ← some? g then return some lean
    let lemmas ← if target.isAppOfArity ``Iff 2 then pure #[``Iff.intro]
      else if target.isAppOfArity ``Eq 3 then g.withContext (extLemmasFor target) else pure #[]
    for name in lemmas do
      let saved ← saveState
      try
        let parts ← g.apply (← mkConstWithFreshMVarLevels name)
        let proofs ← parts.mapM fact?
        if !proofs.isEmpty && proofs.all (·.isSome) then
          return some s!"exact {name} {" ".intercalate (proofs.map (·.getD ""))}"
      catch _ => pure ()
      undo saved
    return none

/-- If the goal is `P ∧ Q` and `P` has been shown, go on with `Q`. -/
def skipKnownPart : TacticM Unit := do
  let g ← getMainGoal
  let some (g', lean) ← g.withContext do
      let some (p, q) := (← instantiateMVars (← whnfR (← g.getType))).and? | return none
      let some d ← (← getLCtx).findDeclRevM? fun d => do
          return if !d.isImplementationDetail && (← withReducible (isDefEq d.type p)) then some d else none
        | return none
      let rest ← mkFreshExprSyntheticOpaqueMVar q
      g.assign (← mkAppM ``And.intro #[d.toExpr, rest])
      return some (rest.mvarId!, s!"refine ⟨{d.userName}, ?_⟩")
    | return ()
  replaceMainGoal [g']
  recordLeanTactic lean .above

end Distill.English
