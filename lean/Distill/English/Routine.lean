import Distill.Core.Connectives
import Distill.Core.Phrase
import Distill.English.Methods
import Distill.English.Polynomial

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

/-- The search, with the names that new facts cannot have. The goal can have fewer facts than the place where the
script goes, and there a new fact must not hide one that the script uses later. -/
private abbrev SearchM := ReaderT (Array Name) TacticM

private instance : MonadBacktrack Tactic.SavedState SearchM where
  saveState _ := Tactic.saveState
  restoreState s _ := Tactic.SavedState.restore s

/-- `base`, or `base` with a number, if that is a name in `g` or is taken. -/
private def unusedName (g : MVarId) (base : Name) : SearchM Name := do
  let taken ← read
  let lctx := (← g.getDecl).lctx
  let isFree (x : Name) := !lctx.usesUserName x && !taken.contains x
  if isFree base then return base
  let mut i := 1
  while !isFree (base.appendAfter (toString i)) do i := i + 1
  return base.appendAfter (toString i)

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
private def composite? (g : MVarId) (done : Array Name := #[]) : MetaM (Option LocalDecl) := g.withContext do
  (← getLCtx).decls.toArray.filterMap id |>.findM? fun d => do
    if d.isImplementationDetail || done.contains d.userName || !(← isProp d.type) then return false
    let type ← asExistence d.type
    return type.isAppOfArity ``Exists 2 || type.isAppOfArity ``And 2

/-- Take apart what the facts say, as far as it goes without cases. Returns the script. -/
private partial def takeApart (g : MVarId) (fuel : Nat := 12) (done : Array Name := #[]) :
    SearchM (MVarId × Array String) := do
  let some d ← composite? g done | return (g, #[])
  if fuel == 0 then return (g, #[])
  let fresh (base : String) : SearchM String := return toString (← unusedName g (.mkSimple base))
  let type ← g.withContext (asExistence d.type)
  let pattern ← if type.isAppOfArity ``Exists 2 then do
      let x := match type.appArg! with
        | .lam x .. => cleanBinderName x false
        | _ => "x"
      pure s!"⟨{← fresh x}, {← fresh "h"}⟩"
    else pure s!"⟨{← fresh "h"}, {← fresh "k"}⟩"
  -- `a ∣ b` can be needed as it is, too.
  let isKept := (← instantiateMVars d.type).consumeMData.isAppOf ``Dvd.dvd
  let lean := s!"{if isKept then "have" else "obtain"} {pattern} := {d.userName}"
  let some [g'] ← run? g lean | return (g, #[])
  let (g', more) ← takeApart g' (fuel - 1) (if isKept then done.push d.userName else done)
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
    | do
      -- `l = k + 2`
      let isSum := r.isAppOfArity ``HAdd.hAdd 6 && (r.appArg! == x) != (r.appFn!.appArg! == x)
      let other := if r.appArg! == x then r.appFn!.appArg! else r.appArg!
      if isSum && !other.containsFVar x.fvarId! then return some (← mkAppM ``HSub.hSub #[l, other])
      return none
  let c := if product.appArg! == x then product.appFn!.appArg! else product.appArg!
  if c.containsFVar x.fvarId! || c.nat?.isNone then return none
  let rest := r.replaceFVar x zero
  let top ← if ← withReducible (isDefEq rest zero) then pure l else mkAppM ``HSub.hSub #[l, rest]
  return some (← mkAppM ``HDiv.hDiv #[top, c])

/-- What `x` has to be in `l = c * x + r`, as a sum of products: `2 * k * k + 2 * k` for `a * a = 2 * x + 1`, where
`a = 2 * k + 1`. -/
private def solvedByAlgebra? (x : Expr) (equation : Expr) : MetaM (Option Expr) := do
  let some (type, l, r) := equation.eq? | return none
  unless type.isConstOf ``Int || type.isConstOf ``Nat do return none
  if l.containsFVar x.fvarId! then return none
  let some product := r.find? fun s => s.isAppOfArity ``HMul.hMul 6 && (s.appArg! == x || s.appFn!.appArg! == x)
    | return none
  let c := if product.appArg! == x then product.appFn!.appArg! else product.appArg!
  if c.containsFVar x.fvarId! then return none
  polynomialQuotient? type l (r.replaceFVar x (← mkNumeral type 0)) c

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
  let algebra? ← withLocalDeclD `x type fun x => do
    let first := (ConnTree.ofVisible ``And (← body x)).leaves[0]!
    let some v ← solvedByAlgebra? x first | return none
    return if v.containsFVar x.fvarId! then none else some v
  let mut others := #[]
  for d in facts.reverse do
    if ← isProp d.type then others := others ++ (← termsOf type (← instantiateMVars d.type))
    else if ← withReducible (isDefEq d.type type) then others := others.push d.toExpr
  let vars ← facts.filterM fun d => withReducible (isDefEq d.type type)
  others := others ++ (← termsOf type (← body x)) ++ (← productsOf type (vars.map (·.toExpr)))
  -- `n ∣ 0`, because `0 = n * 0`, and `n ∣ n`
  if type.isConstOf ``Int || type.isConstOf ``Nat then
    others := others ++ #[← mkNumeral type 0, ← mkNumeral type 1]
  let all := found ++ equation?.toArray ++ algebra?.toArray ++ others
  return (all.filter (!·.hasExprMVar)).foldl (init := #[]) fun out e => if out.contains e then out else out.push e

/-- A general fact, such as `∀ x y, R x y → R y x`, for the facts that are known. -/
private def generalFacts (goal : Expr) : MetaM (List String) := do
  let mut general := []
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← isProp d.type) then
      let type := (← instantiateMVars d.type).consumeMData
      if type.isForall && type.getForallBody.getAppFn == goal.getAppFn then
        general := s!"apply {d.userName} <;> first | assumption | omega | (and_intros <;> assumption)" :: general
  return general

/-- The tactics that can close what is left of a routine step. -/
private def closers (goal : Expr) : MetaM (List String) := do
  let isEquation := goal.isAppOfArity ``Eq 3
  let general ← generalFacts goal
  -- Orders on other numbers than `omega` knows.
  let equations ← rewritings goal
  let isOrder := [``LE.le, ``LT.lt, ``GE.ge, ``GT.gt].any goal.isAppOf
  if goal.isConstOf ``True then return ["trivial"]
  -- `¬ P a`, and "for every x, P x"
  let mut refuting := []
  if goal.isConstOf ``False then
    for d in ← getLCtx do
      if d.isImplementationDetail || !(← isProp d.type) then continue
      let some P ← negated? (← instantiateMVars d.type) | continue
      if (← instantiateMVars d.type).isForall then continue
      for lean in ← generalFacts P do refuting := s!"(refine {d.userName} ?_; {lean})" :: refuting
  return ["assumption", "rfl", "omega"] ++ (← substitutions goal) ++ (← sameUpToArithmetic goal) ++ (if goal.isConstOf ``False then ["contradiction"] else []) ++ refuting ++ (if isEquation then ["grobner"] else []) ++ general ++
    (if isOrder then ["grind"] else []) ++ equations
where
  /-- From `P 0` and `n = 0` to `P n`. Relations between numbers are left to arithmetic. -/
  substitutions (goal : Expr) : MetaM (List String) := do
    let isProperty (e : Expr) := !e.isConstOf ``False && (e.getAppFn.isFVar || e.getAppFn.isConst) &&
      ![``Eq, ``Ne, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``Dvd.dvd, ``Not, ``And, ``Or, ``Exists].any e.isAppOf
    -- `f n = f (k + 1) + f k` for `n = k + 2` is about a function, and arithmetic does not know what `f n` is.
    let isAboutValue (x : FVarId) := (goal.find? fun e => e.isApp && e.getAppFn.isFVar && e.containsFVar x).isSome
    unless isProperty goal || goal.eq?.isSome do return []
    let general := ((← generalFacts goal).take 3).map (s!" | ({·})")
    let mut found := []
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let some (_, a, b) := (← instantiateMVars d.type).consumeMData.eq? | continue
      let isHere (e : Expr) := e.isFVar && goal.containsFVar e.fvarId! && (isProperty goal || isAboutValue e.fvarId!)
      if isHere a || isHere b then
        found := s!"(subst {d.userName}; first | assumption | rfl{String.join general})" :: found
    return found
  /-- From `P (n - 2 + 2)` to `P n`, where `omega` shows that the numbers are the same. -/
  sameUpToArithmetic (goal : Expr) : MetaM (List String) := do
    if goal.getAppNumArgs == 0 || [``Eq, ``Dvd.dvd, ``LE.le, ``LT.lt, ``And, ``Or, ``Not, ``Exists].any goal.isAppOf then return []
    let mut found := []
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let type := (← instantiateMVars d.type).consumeMData
      unless type.getAppFn == goal.getAppFn && type.getAppNumArgs == goal.getAppNumArgs do continue
      let others := (type.getAppArgs.zip goal.getAppArgs).filter fun (a, b) => a != b
      let #[(a, b)] := others | continue
      let T ← inferType a
      unless T.isConstOf ``Nat || T.isConstOf ``Int do continue
      found := s!"(rw [show {← ppExprClean a} = {← ppExprClean b} by omega] at {d.userName}; exact {d.userName})" :: found
    return found
  /-- Putting equal things in place of each other: from `A ∩ B = A` and `x ∈ A` to `x ∈ A ∩ B`, or from
  `S = ∅` and `x ∈ S` to a contradiction. Numbers are left to arithmetic. -/
  rewritings (goal : Expr) : MetaM (List String) := do
    let mut facts := #[]
    for d in ← getLCtx do
      if !d.isImplementationDetail && (← isProp d.type) then
        facts := facts.push (d.userName, (← instantiateMVars d.type).consumeMData)
    let equations := facts.filter fun (_, type) => match type.eq? with
      | some (T, _) => !(T.isConstOf ``Nat || T.isConstOf ``Int || T.isConstOf ``Rat)
      | none => false
    let mut found := []
    for (e, _) in equations.toList.take 4 do
      for way in [s!"{e}", s!"← {e}"] do
        if goal.isConstOf ``False then
          for (h, type) in facts.toList.take 12 do
            if h != e && !type.isForall && type.eq?.isNone then
              found := s!"(rw [{way}] at {h}; first | contradiction | exact {h})" :: found
        else found := s!"(rw [{way}]; first | done | assumption)" :: found
    return found.reverse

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
private def throughMeanings (g : MVarId) : SearchM (MVarId × Array String) := do
  let mut g := g
  let mut script := #[]
  let (meanings, decls) ← g.withContext do return (← equivalences, (← getLCtx).decls.toArray.filterMap id)
  for (meaning, p, _) in meanings do
    for d in decls do
      if d.isImplementationDetail || !(← g.withContext (isProp d.type)) then continue
      let type := (← instantiateMVars d.type).consumeMData
      unless type.getAppFn == p.getAppFn && type.getAppNumArgs == p.getAppNumArgs do continue
      let name ← unusedName g `h
      let lean := s!"have {name} := ({meaning}).1 {d.userName}"
      if let some [g'] ← run? g lean then g := g'; script := script.push lean
  return (g, script)

/-- Add what follows from the facts by "if P, then Q", where `P` is known, and by "for every x with P x, Q x". What
is added is not used for more: a chain of such steps is for the writer to say. -/
private partial def applyKnown (g : MVarId) (fuel : Nat := 6) (added : Array Name := #[]) :
    SearchM (MVarId × Array String) := do
  if fuel == 0 then return (g, #[])
  let decls ← g.withContext do return (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail)
  for d in decls do
    let lean? ← g.withContext do
      let type := (← instantiateMVars d.type).consumeMData
      unless type.isForall && (← isProp type) && !type.isAppOf ``Not do return none
      let (args, _, conclusion) ← forallMetaTelescope type
      let premises ← args.filterM fun a => do isProp (← inferType a)
      let some premise := premises[0]? | return none
      unless args.back? == premises.back? do return none
      for h in decls do
        if h.fvarId == d.fvarId || added.contains h.userName || !(← isProp h.type) then continue
        let saved ← saveState
        let fits ← withReducible (isDefEq (← inferType premise) h.type)
        -- The other premises are facts too: "for every m with m < n and 2 ≤ m".
        let mut others := #[]
        let mut isKnown := fits
        for p in premises.extract 1 premises.size do
          if !isKnown then break
          let known? ← decls.findM? fun k => do
            if added.contains k.userName || !(← isProp k.type) then return false
            withReducible (isDefEq (← inferType p) k.type)
          match known? with
          | some k => others := others.push k
          | none => isKnown := false
        let new ← instantiateMVars conclusion
        saved.restore
        if !isKnown || new.hasExprMVar then continue
        if ← decls.anyM fun k => withReducible (isDefEq k.type new) then continue
        let name ← unusedName g `h
        return some <| (name, ·) s!"have {name} := {d.userName}{String.join (List.replicate (args.size - premises.size) " _")} \
          {" ".intercalate ((#[h] ++ others).toList.map (toString ·.userName))}"
      return none
    if let some (name, lean) := lean? then
      if let some [g'] ← run? g lean then
        let (g', more) ← applyKnown g' (fuel - 1) (added.push name)
        return (g', #[lean] ++ more)
  return (g, #[])

/-- Give each fact `¬ ∃ k, n = 2 * k` the only `k` that it could be, so that arithmetic can use it. -/
private def instantiateNegations (g : MVarId) : TacticM (MVarId × Array String) := do
  let mut g := g
  let mut script := #[]
  let decls ← g.withContext do return (← getLCtx).decls.toArray.filterMap id
  for d in decls do
    if d.isImplementationDetail then continue
    let type := (← g.withContext (instantiateMVars d.type)).consumeMData
    unless type.isForall && type.getForallBody.isAppOf ``Not do continue
    -- "For every k, if a = 2 * k + 1, then for every l, not b = 2 * l + 1" has a `k` and an `l`.
    let lean? ← g.withContext do forallTelescope type fun xs body => do
      let premises ← xs.filterM fun x => do isProp (← inferType x)
      let equations := (← premises.mapM (inferType ·)).push body.appArg!
      let mut args := #[]
      for x in xs do
        if let some i := premises.idxOf? x then args := args.push s!"e{i + 1}"; continue
        let some v ← equations.findSomeM? (solved? x ·) | return none
        if xs.any fun y => v.containsFVar y.fvarId! then return none
        args := args.push s!"({← ppExprClean v})"
      let applied := s!"{d.userName} {" ".intercalate args.toList}"
      let names := (List.range premises.size).map fun i => s!"e{i + 1}"
      return some <| if names.isEmpty then s!"have := {applied}" else s!"have := fun {" ".intercalate names} => {applied}"
    if let some lean := lean? then
      if let some [g'] ← run? g lean then g := g'; script := script.push lean
  return (g, script)

/-- Find a script that closes `g`. -/
private partial def close? (g : MVarId) (fuel : Nat) : SearchM (Option String) := g.withContext do
  let given ← g.getType
  let goal ← asExistence given
  if goal.isAppOfArity ``Exists 2 then
    -- "There is a y such that R x y", from "for every x there is a y such that R x y"
    for lean in ← generalFacts goal do if ← closes g lean then return some lean
    if !given.isAppOf ``Exists then
      for lean in ["assumption", "omega"] do if ← closes g lean then return some lean
    if fuel == 0 then return none
    let type := goal.appFn!.appArg!
    let pred := goal.appArg!
    for w in (← candidates type fun x => return (mkApp pred x).headBeta).toList.take 24 do
      let saved ← saveState
      -- Of "there are x, y and z", a part that is only about `x` shows whether this `x` is right.
      let body := (mkApp pred w).headBeta
      if body.isAppOf ``Exists then
        let isWrong ← (← partsOf body).anyM fun part => do
          if part.hasExprMVar || part.isAppOf ``Exists then return false
          let known ← mkFreshExprSyntheticOpaqueMVar part
          for lean in ← closers part do if ← closes known.mvarId! lean then return false
          return true
        restoreState saved
        if isWrong then continue
      let rest ← mkFreshExprSyntheticOpaqueMVar body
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
      -- The first part can be what shows the second: "n = 2 * k + 1, and n is odd".
      let known ← unusedName g `hp
      let rest ← mkFreshExprSyntheticOpaqueMVar (mkForall known .default p q)
      right.mvarId!.assign (mkApp rest left)
      let (_, g') ← rest.mvarId!.intro known
      if let some second ← close? g' fuel then
        return some s!"refine (fun {known} => ⟨{known}, ?_⟩ : {← ppExprClean p} → _) ?_; rotate_left; ({first}); {second}"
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
    -- Neither is known to hold, but they cannot both fail: "n is even or odd".
    if fuel > 0 then
      let saved ← saveState
      let suppose := "(refine Classical.byContradiction fun hno => ?_; simp only [not_or, not_exists] at hno)"
      if let some [g'] ← run? g suppose then
        let (g', parts) ← takeApart g'
        let (g', more) ← instantiateNegations g'
        if !more.isEmpty && (← closes g' "omega") then
          return some ("; ".intercalate (#[suppose] ++ parts ++ more |>.push "omega").toList)
      restoreState saved
  -- "B ≠ C", since something is in one of them and not in the other
  if fuel > 0 && (goal.isAppOf ``Not || goal.isAppOf ``Ne) then
    let saved ← saveState
    let name ← unusedName g `h
    if let some [g'] ← run? g s!"intro {name}" then
      let (g', parts) ← takeApart g'
      let (g', more) ← applyKnown g'
      if let some last ← close? g' 0 then
        return some ("; ".intercalate (#[s!"intro {name}"] ++ parts ++ more |>.push last).toList)
    restoreState saved
  return none

/-- `close?`, or a proof for each case of a fact that says "P or Q". -/
private partial def closeInCases? (g : MVarId) (fuel : Nat) : SearchM (Option String) := do
  if let some lean ← close? g 3 then return some lean
  if fuel == 0 then return none
  let decls ← g.withContext do return (← getLCtx).decls.toArray.filterMap id |>.reverse
  for d in decls do
    if d.isImplementationDetail then continue
    if !(← g.withContext (instantiateMVars d.type)).consumeMData.isAppOfArity ``Or 2 then continue
    let saved ← saveState
    let split := s!"rcases {d.userName} with {d.userName} | {d.userName}"
    let inCase (g : MVarId) : SearchM (Option String) := do
      let (g, parts) ← takeApart g
      -- This case cannot be, as for `P` in "P or Q", when `P` is false.
      if ← closes g "contradiction" then return some ("; ".intercalate (parts.push "contradiction").toList)
      let some last ← closeInCases? g (fuel - 1) | return none
      return some ("; ".intercalate (parts.push last).toList)
    if let some [left, right] ← run? g split then
      if let some first ← inCase left then
        if let some second ← inCase right then
          return some s!"{split}; ({first}); {second}"
    restoreState saved
  return none

/-- Close `g` by a routine step, and return the Lean for it. Definitions are unfolded only if it cannot
be done without. Where this is called, the facts in context are those that the Lean can be used with. -/
partial def routine? (g : MVarId) : TacticM (Option String) := do
  let start ← saveState
  let taken := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail) |>.map (·.userName)
  -- A search that takes long has failed. What the sentence does next still has time.
  let limited := withCurrHeartbeats <|
    withTheReader Core.Context (fun c => { c with maxHeartbeats := 60000 * 1000 }) (search g taken)
  tryCatchRuntimeEx limited fun _ => do
    restoreState start
    return none
where search (g : MVarId) : SearchM (Option String) := do
  -- From facts that contradict each other everything follows, but the writer does not mean that.
  let goal ← g.withContext do whnfR (← instantiateMVars (← g.getType))
  unless goal.isConstOf ``False do
    let start ← saveState
    let isAbsurd ← closes g "(exfalso; contradiction)"
    restoreState start
    if isAbsurd then return none
  let saved ← saveState
  let goals ← getGoals
  let g ← withoutAuxDecls g
  -- "Take n = 2": what `n` is has to be known.
  let values ← g.withContext do
    return (← getLCtx).decls.toArray.filterMap id |>.filter fun d => d.isLet && !d.isImplementationDetail
  let (g, named) ← if values.isEmpty then pure (g, #[]) else do
    let lean := s!"dsimp only [{", ".intercalate (values.toList.map (toString ·.userName))}] at *"
    match ← run? g lean with
    | some [g'] => pure (g', #[s!"(try {lean})"])
    | _ => pure (g, #[])
  let rec concreteSets (g : MVarId) (close : MVarId → Array String → SearchM (Option String)) :
      SearchM (Option String) := g.withContext do
    -- Sets without a variable in them can be compared element by element.
    let goal ← instantiateMVars (← g.getType)
    let some (_, a, b) := goal.eq? | return none
    let isSet (x : FVarId) : SearchM Bool := do return !(← isProp (← x.getType)) && !(← x.getType).isSort
    if ← (collectFVars (collectFVars {} a) b).fvarIds.anyM isSet then return none
    for name in ← extLemmasFor goal do
      let saved ← saveState
      let count := (← forallMetaTelescope (← inferType (← mkConstWithFreshMVarLevels name))).2.1.toList.countP (·.isExplicit)
      if let some goals ← run? g s!"refine {name}{String.join (List.replicate count " ?_")}" then
        let mut scripts := #[]
        for g in goals do
          let some script ← close g #[] | break
          scripts := scripts.push s!"({script})"
        if scripts.size == goals.length then
          return some s!"refine {name}{String.join (List.replicate goals.length " ?_")}; {"; ".intercalate scripts.toList}"
      restoreState saved
    return none
  let close (g : MVarId) (script : Array String) : SearchM (Option String) := do
    let mut (g, script) := (g, script)
    -- "If P, then Q" and "every x ∈ A is in B" are shown for the objects and facts that they start with.
    let opens (e : Expr) := e.consumeMData.isForall || e.consumeMData.isAppOf ``Not
    while opens (← instantiateMVars (← g.getType)) do
      let name ← g.withContext do
        let .forallE x T .. := (← instantiateMVars (← g.getType)).consumeMData | return `h
        let base := if ← isProp T then `h else x.eraseMacroScopes
        return base
      let name ← unusedName g name
      let some [g'] ← run? g s!"intro {name}" | break
      (g, script) := (g', script.push s!"intro {name}")
    let negations := "simp only [not_or, not_exists, not_and, Classical.not_not] at *"
    -- In the Lean that is shown, other facts can be in scope, and then this can have nothing to do.
    match ← run? g negations with
    | some [g'] => (g, script) := (g', script.push s!"(try {negations})")
    -- A computation with numbers can end here.
    | some [] => return some ("; ".intercalate (script.push negations).toList)
    | _ => pure ()
    -- "f(x) = 2 * x + 5 for every x" says what `f` is.
    let definitions ← g.withContext do
      return (← (← getLCtx).decls.toArray.filterMap id |>.filterM fun d => do
        if d.isImplementationDetail || !(← isProp d.type) then return false
        let type := (← instantiateMVars d.type).consumeMData
        let some (_, value, other) := type.getForallBody.eq? | return false
        let .fvar f := value.getAppFn | return false
        return type.isForall && value.isApp && !other.containsFVar f).map (·.userName)
    unless definitions.isEmpty do
      let lean := s!"simp only [{", ".intercalate (definitions.toList.map toString)}] at *"
      match ← run? g lean with
      | some [g'] => (g, script) := (g', script.push s!"(try {lean})")
      | some [] => return some ("; ".intercalate (script.push lean).toList)
      | _ => pure ()
    let (g₀, meanings) ← throughMeanings g
    script := script ++ meanings
    let (g₁, parts) ← takeApart g₀
    let (g₂, more) ← instantiateNegations g₁
    let before ← saveState
    if let some last ← closeInCases? g₂ 2 then
      return some ("; ".intercalate (script ++ parts ++ more |>.push last).toList)
    restoreState before
    let (g₃, known) ← applyKnown g₂
    if known.isEmpty then return none
    let (g₄, parts') ← takeApart g₃
    let some last ← closeInCases? g₄ 1 | return none
    return some ("; ".intercalate (script ++ parts ++ more ++ known ++ parts' |>.push last).toList)
  try
    let before ← saveState
    let withUnfolding (g : MVarId) (script : Array String) : SearchM (Option String) := do
      let (g, unfolded) ← dsimpGoalWithRegistryTracked g
      if unfolded.isEmpty then return none
      close g (script.push s!"dsimp only [{", ".intercalate (unfolded.toList.map toString)}] at *")
    let mut found? ← close g named
    if found?.isNone then
      restoreState before
      found? ← withUnfolding g named
    if found?.isNone then
      restoreState before
      found? ← concreteSets g withUnfolding
      found? := found?.map fun lean => "; ".intercalate (named.push lean).toList
    if found?.isNone then
      -- "P, and Q": each of them can be a routine step.
      restoreState before
      if let some (p, q) := (← g.withContext do instantiateMVars (← g.getType)).and? then
        let parts ← g.withContext do
          return (← mkFreshExprSyntheticOpaqueMVar p, ← mkFreshExprSyntheticOpaqueMVar q)
        g.assign (mkApp4 (mkConst ``And.intro) p q parts.1 parts.2)
        if let some first ← routine? parts.1.mvarId! then
          if let some second ← routine? parts.2.mvarId! then
            found? := some ("; ".intercalate (named.push s!"refine ⟨?_, ?_⟩; ({first}); {second}").toList)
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
