import Distill.English.FalseFor
import Distill.English.Routine
import Distill.English.ProofState

/-!
# Solutions

"(x, y, z) is a solution with x + y + z < a + b + c, which contradicts the minimality of a + b + c." What a solution is, the proof has said before: it consists of
as many numbers as the ones that it is about, and everything holds for them that has been said of those. After "Choose one with a + b + c minimal", that is what
the smallest one is compared with. Before that, it is what the statement says exists or does not exist.

A solution is what the sentence means only if that is clear. If the statement is about two kinds of solutions, or about none, the author has to say it.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

/-- A property of some objects: `fun x y z => P` -/
structure Solutions where
  property : Expr
  count : Nat

private def Solutions.ofNumbers? (objects : Array Expr) (P : Expr) : MetaM (Option Solutions) := do
  if objects.isEmpty then return none
  let areNumbers ← objects.allM fun x => do
    let type ← whnfR (← inferType x)
    return [``Nat, ``Int, ``Rat].any type.isConstOf
  unless areNumbers do return none
  return some { property := ← mkLambdaFVars objects P, count := objects.size }

/-- Take "for all x, y, z, if P and Q, then m ≤ m'" apart. -/
def withSmallest (type : Expr) (k : (objects facts : Array Expr) → (least other : Expr) → MetaM α) : MetaM α := do
  forallTelescope (← instantiateMVars type) fun xs claim => do
    let facts ← xs.filterM fun x => do isProp (← inferType x)
    let (``LE.le, #[_, _, least, other]) := claim.getAppFnArgs | throwError "this does not say what is the smallest"
    k (xs.filter (!facts.contains ·)) facts least other

/-- What `e` says to exist or not to exist, wherever in it: `∃ x y z, P` in `(∃ x y z, P) ↔ n = 1` -/
private partial def existencesIn (e : Expr) : MetaM (Array Expr) := do
  let e := e.consumeMData
  if e.isAppOfArity ``Exists 2 then return #[e]
  match e.getAppFnArgs with
  | (``And, #[p, q]) | (``Or, #[p, q]) | (``Iff, #[p, q]) => return (← existencesIn p) ++ (← existencesIn q)
  | (``Not, #[p]) => existencesIn p
  | _ =>
    let .forallE x T body _ := e | return #[]
    if ← isProp T then
      if body.hasLooseBVars then return #[]
      return (← existencesIn T) ++ (← existencesIn body)
    -- "For every n, …": this `n` is the one that is known here by that name.
    let some d := (← getLCtx).findFromUserName? x.eraseMacroScopes | return #[]
    unless ← withReducible (isDefEq d.type T) do return #[]
    existencesIn (body.instantiate1 d.toExpr)

private partial def withExistence (e : Expr) (objects : Array Expr) (k : Array Expr → Expr → MetaM α) : MetaM α := do
  if let (``Exists, #[T, p]) := e.consumeMData.getAppFnArgs then
    let x := match p with | .lam x .. => x.eraseMacroScopes | _ => `x
    return ← withLocalDeclD x T fun v => do withExistence (mkApp p v).headBeta (objects.push v) k
  k objects e

/-- What the theorem says, and the goals that were about all objects, as far as what is known here can say it -/
private def statements : MetaM (Array Expr) := do
  let gt ← getGoalTracking
  let mctx ← getMCtx
  let lctx ← getLCtx
  let mut said : Array Expr := #[]
  for g in gt.rootGoal?.toArray ++ gt.generalGoals do
    let some d := mctx.findDecl? g | continue
    let type ← instantiateMVars d.type
    if (collectFVars {} type).fvarIds.all lctx.contains then said := said.push type
  return said

/-- These names in the order in which "there are positive integers a, b and c with …" has them, if something here says that: then `(x, y, z)` has `x` in the
place of `a`, whatever has been done with `a`, `b` and `c` since. -/
def inOrderOfStatement? (names : Array Name) : MetaM (Option (Array Name)) := do
  let facts ← (← getLCtx).decls.toArray.filterMap id |>.filterM fun d => return !d.isImplementationDetail && (← isProp d.type)
  for type in (← statements) ++ (← facts.mapM fun d => instantiateMVars d.type) do
    for e in ← existencesIn type do
      let found ← withExistence e #[] fun xs _ => xs.mapM fun x => x.fvarId!.getUserName
      if found.size == names.size && names.all found.contains then return some found
  return none

/-- The parts of `P ∧ Q` -/
private partial def partsOf (e : Expr) : Array Expr := match e.consumeMData.and? with
  | some (p, q) => partsOf p ++ partsOf q
  | none => #[e]

/-- Whether `s` says all that `t` does of the same numbers, in whatever order they have them: "Let (b, a) be a solution" has chosen another order than the statement,
and more can be known of the smallest one. -/
private def Solutions.isAlso (s t : Solutions) : MetaM Bool := do
  if s.count != t.count then return false
  lambdaBoundedTelescope s.property s.count fun xs P => do
    let P := partsOf P
    (if xs.size ≤ 4 then orders xs.toList else [xs.toList]).anyM fun ys => withoutModifyingState do
      let Q := partsOf (t.property.beta ys.toArray)
      try return (← Q.allM fun q => P.anyM fun p => withReducibleAndInstances do return (← isDefEq p q) || (← turned p q)) catch _ => return false
where
  turned (p q : Expr) : MetaM Bool := match p.eq?, q.eq? with
    | some (_, a, b), some (_, c, d) => isDefEq a d <&&> isDefEq b c
    | _, _ => return false
  orders : List Expr → List (List Expr)
    | [] => [[]]
    | x :: xs => (orders xs).flatMap fun p => (List.range (p.length + 1)).map fun i => p.take i ++ [x] ++ p.drop i

/-- What the proof speaks of besides the solution that was chosen: what the innermost claim with steps of its own says, or the last statement, and what is known to exist. In
"there is an integer m with n = 2m", `m` belongs to the chosen `n`, and that is no problem of its own. -/
private def otherExistences (h : LocalDecl) (chosen : Array FVarId) : MetaM (Array Expr) := do
  let lctx ← getLCtx
  let gt ← getGoalTracking
  let mut found := #[]
  let mut announced : Array Expr := #[]
  if let some d := gt.announced.back?.bind (← getMCtx).findDecl? then
    if d.lctx.contains h.fvarId then announced := #[← instantiateMVars d.type]
  for type in announced ++ (← statements).back?.toArray do found := found ++ (← existencesIn type)
  let supposed := lctx.foldl (init := #[]) fun out d => if d.index > h.index && !d.isImplementationDetail then out.push d.type else out
  let claimed := gt.existences.filterMap fun (e, last?) => if last?.all lctx.contains then some e else none
  for e in supposed ++ claimed do
    let e ← instantiateMVars e
    if e.consumeMData.isAppOf ``Exists && !chosen.any e.containsFVar && (collectFVars {} e).fvarIds.all lctx.contains then found := found.push e.consumeMData
  return found

/-- What a solution is here. If the sentence says of how many numbers, only that many can be meant. -/
def solutions (count? : Option Nat := none) : TermElabM Solutions := do
  if let some (h, chosen) ← smallest? then
    let found? ← withSmallest h.type fun objects facts _ _ => do
      Solutions.ofNumbers? objects (mkAndN (← facts.mapM (inferType ·)).toList)
    if let some found := found? then
      -- After that, somebody can have begun to speak of other numbers.
      for e in ← otherExistences h chosen do
        let some other ← withExistence e #[] Solutions.ofNumbers? | continue
        if count?.any (· != other.count) then continue
        unless ← found.isAlso other do throwError "it is not clear which solutions these are: the ones of which the smallest was chosen, or the ones that this is about now. Say what holds for these numbers"
      return found
  let mut found : Array Solutions := #[]
  for type in ← statements do
    for e in ← existencesIn type do
      let some s ← withExistence e #[] Solutions.ofNumbers? | continue
      unless ← found.anyM fun s' => withReducible (isDefEq s.property s'.property) do found := found.push s
  match found with
  | #[s] => return s
  | #[] => throwError "nothing before this says what a solution is. Say what holds for these numbers"
  | _ => throwError "it is not clear which solutions these are. Say what holds for these numbers"

/-- An equation between sums, products and powers of numbers. `gcd a b = 1` is another condition. -/
private partial def isEquation (e : Expr) : Bool := match e.consumeMData.eq? with
  | some (_, a, b) => isPlain a && isPlain b
  | none => false
where
  isPlain (e : Expr) : Bool :=
    let e := e.consumeMData
    if e.isFVar || e.isBVar || e.isRawNatLit then true else match e.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``HMul.hMul, #[_, _, _, _, a, b]) | (``HSub.hSub, #[_, _, _, _, a, b]) | (``HPow.hPow, #[_, _, _, _, a, b]) =>
      isPlain a && isPlain b
    | (``Neg.neg, #[_, _, a]) => isPlain a
    | (``OfNat.ofNat, _) => true
    | _ => false

/-- "There is no solution in integers" says of which numbers nobody solves it. What these have to solve is equations. If something else has to hold for a solution here, such
as that the numbers are odd, coprime, or not 0, the sentence does not say whether that is a part of the problem, and the claim could be false without it. What every number of
the kind satisfies can be left out. -/
private def checkNumbers (place : Syntax) (s : Solutions) : TermElabM Unit := do
  let numbers := place.getAtomVal
  if numbers.isEmpty then return
  lambdaBoundedTelescope s.property s.count fun xs P => do
    let known := partsOf P
    -- "No integer n with n^2 < 0": this is the problem.
    if known.size == 1 then return
    let isSaid (e : Expr) : TermElabM Bool := do
      let bounds ← xs.filterMapM fun x => do
        let zero ← mkNumeral (← whnfR (← inferType x)) 0
        if numbers.startsWith "positive" then some <$> mkAppM ``LT.lt #[zero, x]
        else if numbers.startsWith "nonnegative" || numbers == "natural numbers" then some <$> mkAppM ``LE.le #[zero, x] else return none
      let goal ← bounds.foldrM (init := e) fun b e => mkArrow b e
      -- Of all numbers, and not of those that something is known of here: after a contradiction, everything would hold.
      let lctx ← getLCtx
      let objects := (collectFVars {} goal).fvarIds.qsort fun x y => (lctx.find? x).elim 0 (·.index) < (lctx.find? y).elim 0 (·.index)
      let goal ← instantiateMVars (← mkForallFVars (objects.map mkFVar) goal)
      if goal.hasFVar || goal.hasMVar then return false
      try
        let m ← withLCtx {} #[] <| mkFreshExprSyntheticOpaqueMVar goal
        let left ← Tactic.run m.mvarId! do Tactic.evalTactic (← `(tactic| intros; omega))
        return left.isEmpty
      catch _ => return false
    -- `inNumbers` compares these with what the sentence says.
    let isBound (e : Expr) : MetaM Bool := xs.anyM fun x => do
      let zero ← mkNumeral (← whnfR (← inferType x)) 0
      withReducibleAndInstances do return (← isDefEq e (← mkAppM ``LT.lt #[zero, x])) || (← isDefEq e (← mkAppM ``LE.le #[zero, x]))
    for e in known do
      unless isEquation e || (← isBound e) || (← withoutModifyingState (isSaid e)) do
        throwErrorAt place m!"it is not clear whether '{← ppExprOneLine e}' has to hold for a solution in {numbers}. Say what there is none of, as in \"Hence there are no … with …\""

/-- `P`, and that these are numbers of the kind that is said, if `P` does not say it. That can only ask for more: where the statement is about positive integers,
"there is no solution in integers" claims more than anybody has shown, and `P` would hide that. What else says so: `checkNumbers`. -/
private def inNumbers (place : Syntax) (P : Expr) (objects : Array Expr) : TermElabM Expr := do
  let numbers := place.getAtomVal
  if numbers.isEmpty then return P
  let known := partsOf P
  let mut more := #[]
  for t in objects do
    let type ← whnfR (← inferType t)
    let isNat := type.isConstOf ``Nat
    unless isNat || type.isConstOf ``Int do throwErrorAt place "these are no integers"
    let zero ← mkNumeral type 0
    let isKnown (e : Expr) := known.anyM fun k => withReducibleAndInstances (isDefEq k e)
    let (isPositive, isNotNegative) := (← isKnown (← mkAppM ``LT.lt #[zero, t]), isNat || (← isKnown (← mkAppM ``LE.le #[zero, t])))
    let areAll := !(numbers.startsWith "positive" || numbers.startsWith "nonnegative" || numbers == "natural numbers")
    if (isPositive && !numbers.startsWith "positive") || (isNotNegative && areAll) then
      throwErrorAt place "a solution here consists of {if isPositive then "positive integers" else if isNat then "natural numbers" else "integers that are not negative"}, and nothing is known of other numbers"
    let said? ← if numbers.startsWith "positive" then some <$> mkAppM ``LT.lt #[zero, t]
      else if !isNat && (numbers.startsWith "nonnegative" || numbers == "natural numbers") then some <$> mkAppM ``LE.le #[zero, t]
      else pure none
    if let some said := said? then unless ← known.anyM fun e => withReducibleAndInstances (isDefEq e said) do more := more.push said
  return mkAndN (more.toList ++ known.toList)

/-- Read the numbers that a solution consists of. -/
private def readNumbers (place : Syntax) (numbers : Array Syntax) (s : Solutions) : TermElabM (Array Expr) := do
  unless numbers.size == s.count do
    throwErrorAt place "a solution consists of {if s.count == 1 then "one number" else s!"{s.count} numbers"} here, and this is {numbers.size}"
  let mut found := #[]
  for t in numbers do
    let type ← inferType (s.property.beta found)
    let .forallE _ T _ _ ← whnfR type | throwErrorAt t "this is one number too many"
    let v ← Term.elabTermEnsuringType t T
    Term.synthesizeSyntheticMVarsNoPostponing
    found := found.push (← instantiateMVars v)
  return found

/-- "A counterexample" can only be said where a solution is one: after a choice on the way to a contradiction. -/
private def checkWord (said : Syntax) : TermElabM Unit := do
  unless hasWord said ["counterexample", "counterexamples"] do return
  let some (h, _) ← smallest? | throwErrorAt said "nothing before this says what a counterexample is. Say what holds for it"
  unless (← getGoalTracking).refuting.contains h.fvarId do
    throwErrorAt said "the smallest solution was not chosen on the way to a contradiction, so a solution is no counterexample here. Say what holds for these numbers"
  -- In a claim with steps of its own, a counterexample is one to that claim.
  if let some d := (← getGoalTracking).announced.back?.bind (← getMCtx).findDecl? then
    if d.lctx.contains h.fvarId then
      throwErrorAt said "it is not clear to what this is a counterexample: to this claim, or to the statement for which the smallest solution was chosen. Say what holds for these numbers"

@[term_elab solutionTerm] def elabSolution : Term.TermElab := fun stx _ => withRef stx[1] do
  -- A counterexample is the opposite of what the statement says exists.
  checkWord stx[1]
  let s ← solutions stx[0].getNumArgs
  let numbers ← readNumbers stx[1] stx[0].getArgs s
  inNumbers stx[2] (s.property.beta numbers) numbers

@[term_elab someSolutionTerm] def elabSomeSolution : Term.TermElab := fun stx _ => withRef stx[0] do
  checkWord stx[0]
  let s ← solutions
  checkNumbers stx[1] s
  lambdaTelescope s.property fun xs P => do
    let xs := xs.extract 0 s.count
    let P ← inNumbers stx[1] P xs
    xs.foldrM (init := P) fun x e => do mkAppM ``Exists #[← mkLambdaFVars #[x] e]

@[term_elab smallerTerm] def elabSmaller : Term.TermElab := fun stx _ => withRef stx[0] do
  checkWord stx[0]
  let some (h, objects) ← smallest? | throwError "nothing before this says which one it is smaller than"
  let numbers ← readNumbers stx[0] stx[1].getArgs (← solutions stx[1].getNumArgs)
  if hasWord stx[0] ["sum"] then
    if numbers.size < 2 then throwError "there is only one number here, and no sum"
    let sum (xs : Array Expr) : MetaM Expr := (xs.extract 1 xs.size).foldlM (init := xs[0]!) fun a b => mkAppM ``HAdd.hAdd #[a, b]
    return ← mkAppM ``LT.lt #[← sum numbers, ← sum (objects.map mkFVar)]
  withSmallest h.type fun xs _ least other => do
    mkAppM ``LT.lt #[other.replaceFVars xs numbers, least]

/-- What is known to be the smallest, if the sentence is about that -/
@[term_elab minimalityTerm] def elabMinimality : Term.TermElab := fun stx _ => withRef stx[0] do
  let some (h, objects) ← smallest? | throwError "nothing before this was chosen to be as small as possible"
  let said := stx[1].getArgs
  if said.isEmpty then return ← instantiateMVars h.type
  let numbers ← said.mapM fun t => do instantiateMVars (← Term.withSynthesize <| Term.elabTerm t none)
  let least ← withSmallest h.type fun _ _ least _ => pure least
  let isMeasure ← match numbers with
    | #[m] => do
      let m := if m.isAppOfArity ``Nat.cast 3 then m.appArg! else m
      withReducible (isDefEq m least)
    | _ => pure false
  unless isMeasure || (numbers.size == objects.size && numbers.all fun x => objects.any (x == .fvar ·)) do
    throwError "what is as small as possible here is {← ppExpr least}"
  instantiateMVars h.type

/-- What is known, and the parts of it when it says "P and Q", with proofs and the Lean for them. -/
partial def knownParts : MetaM (Array (Expr × Expr × String)) := do
  let mut parts := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← isProp d.type) then
      parts := parts ++ partsOf (← instantiateMVars d.type) (mkFVar d.fvarId) (toString d.userName)
  return parts
where
  partsOf (type pf : Expr) (lean : String) : Array (Expr × Expr × String) :=
    match_expr type with
    | And P Q => partsOf P (mkApp3 (mkConst ``And.left) P Q pf) s!"{lean}.left" ++
        partsOf Q (mkApp3 (mkConst ``And.right) P Q pf) s!"{lean}.right"
    | _ => #[(type, pf, lean)]

/-- That some numbers are a solution, one part after the other: each is known, or is arithmetic, or is an equation of a solution that is divided by what all of
its numbers have in common. -/
partial def bySolution (claim : Expr) : TacticM (Option (Expr × String)) := withMainContext do
  let saved ← saveState
  let known ← knownParts
  let rec go (e : Expr) : TacticM (Option (Expr × String)) := do
    if let some (p, q) := e.consumeMData.and? then
      let some (first, one) ← go p | return none
      let some (second, two) ← go q | return none
      return some (← mkAppM ``And.intro #[first, second], s!"⟨{one}, {two}⟩")
    for (type, pf, lean) in known do
      if ← withReducible (isDefEq type e) then return some (pf, lean)
    for lean in "omega" :: (← powersOfMultiples e) ++ ["grobner"] do
      let new ← mkFreshExprSyntheticOpaqueMVar e
      if ← closes new.mvarId! lean then return some (← instantiateMVars new, s!"by {lean}")
    let new ← mkFreshExprSyntheticOpaqueMVar e
    let some run ← runRoutine? new.mvarId! | return none
    return some (← instantiateMVars new, byBlock (← run.print) 4)
  let found? ← go claim
  if found?.isNone then restoreState saved
  return found?

/-- "…, contradicting the minimality of a + b + c": something that is known to be a solution is smaller. Which one that is, the facts say: everything that is
asked of a solution has to be known of it, up to arithmetic. Closes the goal, which is a contradiction. -/
partial def byMinimality : TacticM (String × InWords) := withMainContext do
  let some (h, _) ← smallest? | throwError "nothing was chosen to be as small as possible"
  let known ← knownParts
  let (args, _, claim) ← forallMetaTelescope (← instantiateMVars h.type)
  let facts ← args.filterM fun x => do isProp (← inferType x)
  let goal ← getMainGoal
  let byArithmetic? (type : Expr) : TacticM (Option Expr) := do
    let new ← mkFreshExprSyntheticOpaqueMVar type
    if ← closes new.mvarId! "omega" then return some (← instantiateMVars new) else return none
  let rec go (left : List Expr) (leans : Array (Expr × String)) (fuel : Nat) : TacticM (Option (String × InWords)) := do
    let left ← left.mapM fun x => return (x, ← instantiateMVars (← inferType x))
    -- First what says which numbers these are.
    let sorted := left.toArray.qsort fun a b => a.2.hasExprMVar && !b.2.hasExprMVar || (a.2.hasExprMVar == b.2.hasExprMVar && a.2.approxDepth.toNat > b.2.approxDepth.toNat)
    let some (fact, type) := sorted[0]? | do
      let claim ← instantiateMVars claim
      if claim.hasExprMVar then return none
      let some refuted ← byArithmetic? (mkNot claim) | return none
      let mut written := toString h.userName
      for x in args do
        written := written ++ match leans.find? (·.1 == x) with
          | some (_, lean) => s!" {lean}"
          | none => " _"
      goal.assign (mkApp refuted (← instantiateMVars (mkAppN h.toExpr args)))
      replaceMainGoal []
      let (``LE.le, #[_, _, least, other]) := claim.getAppFnArgs | return none
      let smaller ← mkAppM ``LT.lt #[other, least]
      return some (s!"exact absurd ({written}) (by omega)", say "This would be a smaller one, since {smaller}." [("smaller", ← (← Formula.of smaller).phrase)])
    let rest := (sorted.extract 1 sorted.size).toList.map (·.1)
    for (known, pf, lean) in known do
      if fuel == 0 then return none
      let saved ← saveState
      if ← withReducible (isDefEq known type) then
        fact.mvarId!.assign pf
        if let some found ← go rest (leans.push (fact, lean)) (fuel - 1) then return some found
      saved.restore
    if type.hasExprMVar then return none
    let some pf ← byArithmetic? type | return none
    fact.mvarId!.assign pf
    go rest (leans.push (fact, "(by omega)")) (fuel - 1)
  let some found ← go facts.toList #[] 12 | throwError "nothing before this is a smaller solution"
  return found

/-- `P`, `Q` and `R` of `P ∨ Q ∨ R` -/
private partial def eachOption (e : Expr) : Array Expr := match e.consumeMData.getAppFnArgs with
  | (``Or, #[p, q]) => eachOption p ++ eachOption q
  | _ => #[e]

/-- "The squares modulo 3 are 0 and 1" gives all of them and no others. That no other one occurs is what has to be shown, and that each of these does is looked up here,
with small numbers. -/
@[term_elab exactListTerm] def elabExactList : Term.TermElab := fun stx type? => do
  let P ← Term.elabTerm (← distillPropToTerm stx[1]) (type? <|> some (mkSort .zero))
  Term.synthesizeSyntheticMVarsNoPostponing
  let P ← instantiateMVars P
  forallTelescope P fun _ body => do
    let all := eachOption body
    if all.size < 2 then return
    for one in all, i in [0:all.size] do
      let others := (all.eraseIdxIfInBounds i).toList
      let claim := others.dropLast.foldr mkOr others.getLast!
      if (← falseFor? claim).isNone then
        throwErrorAt stx m!"this says that each of the values occurs, and Distill finds none for which '{← ppExpr one}'. If only the others are impossible, say 'can only be'"
  return P

end Distill.English
