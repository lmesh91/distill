import Distill.English.ForGranted
import Distill.English.Obligations
import Distill.English.Solutions

/-!
# Without loss of generality

`Without loss of generality, suppose that a ≤ b.` goes on with a proof for all `a` and `b` with
`a ≤ b`. "We may assume that a ≤ b" says the same. That this is enough is an obligation: the goal has to follow when `a ≤ b` is false, from the
statement that the rest of the proof shows. Distill never assumes that the cases are symmetric. The
writer shows it under the sentence, usually by applying that statement to `b` and `a`.

Some reductions are made in the same way each time, such as dividing by a common divisor. A library can know how, and says so with
`@[distill_reduction]`. Then Distill tries it, and what it finds is a detail of the step. That everything says the same when `a` and `b` change places
is tried in the same way.

`Among all such triples choose one with a + b + c minimal.` is such a reduction, too. What is known of `a`, `b` and `c` holds for some numbers, since it holds for
these. So it holds for some with the smallest sum, and the proof goes on with a proof for those: that no others have a smaller sum is the fact that is known then.
There is a smallest sum only if no sum is negative, and if Distill does not see that, it asks.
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
private def generalized (fact : Expr) (withOthers := false) : MetaM (Array FVarId × Array FVarId) := do
  let mut subjects := subjects fact
  if withOthers then
    let types ← subjects.toArray.mapM fun x => x.getType
    for d in ← getLCtx do
      if !d.isImplementationDetail && types.contains d.type && !d.isLet then subjects := subjects.insert d.fvarId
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
abbrev Reduction := (general : LocalDecl) → TacticM (String × InWords)

initialize reductionExt : SimplePersistentEnvExtension Name (Array Name) ← registerSimplePersistentEnvExtension {
  addEntryFn := Array.push
  addImportedFn := fun entries => entries.flatten }

initialize registerBuiltinAttribute {
  name := `distill_reduction
  descr := "a way to show that something can be assumed without loss of generality"
  add := fun decl _ _ => modifyEnv (reductionExt.addEntry · decl) }

private unsafe def reductionUnsafe (name : Name) : CoreM Reduction := evalConstCheck Reduction ``Reduction name
@[implemented_by reductionUnsafe] private opaque reductionNamed (name : Name) : CoreM Reduction

/-- "By symmetry": the statement for `b` and `a` in place of `a` and `b`, where a routine step shows what it asks for, and that it says the same. -/
private def bySymmetry : Reduction := fun general => withMainContext do
  let g ← getMainGoal
  let goals ← getGoals
  let type ← instantiateMVars general.type
  let (objects, premises) ← forallTelescope type fun args _ => do
    let isFact ← args.mapM fun x => do isProp (← inferType x)
    let mut objects : Array (Name × Expr) := #[]
    for x in args, isFact in isFact do
      unless isFact do objects := objects.push (← x.fvarId!.getUserName, ← inferType x)
    return (objects, isFact)
  if objects.size < 2 || objects.size > 4 then throwError "this has no symmetry"
  for i in [0:objects.size] do for j in [i + 1:objects.size] do
    unless objects[i]!.2 == objects[j]!.2 do continue
    let before ← saveState
    let mut names := objects.map (toString ·.1)
    names := (names.set! i (toString objects[j]!.1)).set! j (toString objects[i]!.1)
    let mut next := 0
    let mut args := #[]
    for isFact in premises do
      if isFact then args := args.push "?_" else
        args := args.push names[next]!
        next := next + 1
    let swapped ← mkFreshHypName "swapped"
    try
      let target ← g.getType
      -- What it says of the two in the other order
      let here ← names.mapM fun name => do
        let some d := (← getLCtx).findFromUserName? (.mkSimple name) | throwError "no longer known"
        return d.toExpr
      let wanted ← forallTelescope type fun xs Q => do
        let numbers ← xs.filterM fun x => return !(← isProp (← inferType x))
        return Q.replaceFVars numbers here
      let shown ← mkFreshExprSyntheticOpaqueMVar wanted
      let first := s!"have {swapped} : {← ppExprOneLine wanted} := by"
      setGoals [shown.mvarId!]
      let apply := s!"refine {general.userName} {" ".intercalate args.toList}"
      let .ok stx := Parser.runParserCategory (← getEnv) `tactic apply | throwError "not a tactic"
      withoutRecover <| evalTactic stx
      let mut lines := #[first, s!"  {apply}"]
      for p in ← getGoals do
        setGoals [p]
        let run ← match ← runRoutine? p with
          | some run => pure run
          | none => throwError "this is not known for the other order"
        lines := lines.push s!"  · {(← run.print).replace "\n" "\n    "}"
      let last ← mkFreshExprSyntheticOpaqueMVar (mkForall swapped .default wanted target)
      let (_, last') ← last.mvarId!.intro swapped
      setGoals [last']
      let run? ← runRoutine? last'
      let lean ← match run? with
        | some run => run.print
        | none => do
          let ways := [s!"simpa only [Int.mul_comm, Int.add_comm, Nat.mul_comm, Nat.add_comm, and_comm, or_comm] using {swapped}", "grind"]
          let some way ← ways.findM? fun way => do
              let saved ← saveState
              try
                let .ok stx := Parser.runParserCategory (← getEnv) `tactic way | return false
                setGoals [last']
                withoutRecover <| evalTactic stx
                if (← getGoals).isEmpty then return true
              catch _ => pure ()
              undo saved
              return false
            | throwError "it says something else"
          pure way
      g.assign (mkApp last shown)
      setGoals (goals.filter (· != g))
      return ("\n".intercalate (lines.push lean).toList,
        s!"'{objects[i]!.1}' and '{objects[j]!.1}' can change places, since everything here says the same of both.")
    catch _ => undo before
  throwError "this has no symmetry"

/-- What the libraries know about reducing a goal to the statement called `general`. -/
private def knownReductions (general : Name) : TacticM (String × InWords) := withMainContext do
  let some d := (← getLCtx).findFromUserName? general | throwError "nothing to reduce this to"
  for name in reductionExt.getState (← getEnv) do
    let before ← saveState
    try
      let reduction ← reductionNamed name
      return ← reduction d
    catch _ => undo before
  bySymmetry d

/-! ## The smallest solution -/

/-- Objects that are numbers -/
private def isNumber (x : FVarId) : MetaM Bool := do
  let d ← x.getDecl
  if d.isImplementationDetail || d.isLet then return false
  let type ← whnfR (← instantiateMVars d.type)
  return [``Nat, ``Int].any type.isConstOf

/-- What a fact "there are b and c such that P a b c" is about: `a`, if it has been named right before it, and `b` and `c`, if these have names, too -/
private def chosenTogether : MetaM (Array (Array FVarId)) := do
  let decls := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail)
  let mut groups := #[]
  for d in decls, i in [0:decls.size] do
    let mut e := (← instantiateMVars d.type).consumeMData
    let mut group := #[]
    if i > 0 then if let some x := decls[i - 1]? then if e.isAppOf ``Exists && e.containsFVar x.fvarId && (← isNumber x.fvarId) then group := #[x.fvarId]
    repeat
      let (``Exists, #[_, .lam x _ body _]) := e.consumeMData.getAppFnArgs | break
      if let some y := (decls.extract (i + 1) decls.size).find? (·.userName == x.eraseMacroScopes) then group := group.push y.fvarId
      e := body
    if group.size > 1 then groups := groups.push group
  return groups

/-- Which numbers "one with a + b + c minimal" is about, and what is known of them, which a solution has to satisfy. The third list is of facts that are not known of
the smallest solution. -/
private def solutionHere (said : Syntax) (least : Expr) : TacticM (Array FVarId × Array FVarId × Array FVarId) := withMainContext do
  let word := said[0].getAtomVal.trimAscii.toString
  let named := said[2].getArgs
  let decls := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail)
  let measured ← (collectFVars {} least).fvarIds.filterM (isNumber ·)
  if measured.isEmpty then throwErrorAt said[1] "this is the same number for all solutions"
  let mut objects : Array FVarId := #[]
  if !named.isEmpty then
    for x in named do
      let some d := (← getLCtx).findFromUserName? x.getId | throwErrorAt x "nothing before this says what '{x.getId}' is"
      Term.addTermInfo' x d.toExpr
      unless ← isNumber d.fvarId do throwErrorAt x "'{x.getId}' is not a number that can be chosen"
      if objects.contains d.fvarId then throwErrorAt x "'{x.getId}' is there twice"
      objects := objects.push d.fvarId
    unless measured.any objects.contains do
      -- "Let d = b - a", which is about the numbers that were there before
      for d in decls do
        let some (_, x, value) := (← instantiateMVars d.type).eq? | continue
        if x.isFVar && measured.contains x.fvarId! && objects.any value.containsFVar then
          throwErrorAt said[1] "'{← x.fvarId!.getUserName}' stands for '{← ppExprOneLine value}' of the numbers before this choice. Write that instead"
      throwErrorAt said[1] "this is the same number for all solutions"
  else
    objects := measured
    for group in ← chosenTogether do
      if group.any objects.contains then objects := objects ++ group.filter (!objects.contains ·)
    -- "Let n, a, and b be integers": nothing says whether `n` belongs to a solution.
    if objects.size == measured.size then
      let numbers := decls.map fun d => (d.fvarId, objects.contains d.fvarId)
      let mut beside := #[]
      for i in [0:numbers.size] do
        let (x, isIn) := numbers[i]!
        if isIn || !(← isNumber x) then continue
        if (i > 0 && numbers[i - 1]!.2) || numbers[i + 1]?.any (·.2) then beside := beside.push x
      let isLinked (x : FVarId) : TacticM Bool := decls.anyM fun d => do
        let type ← instantiateMVars d.type
        return type.containsFVar x && objects.any type.containsFVar && (← isProp type)
      if let some x ← beside.findM? isLinked then
        throwErrorAt said "it is not clear whether '{← x.getUserName}' is a part of the solution. Say what a solution consists of, as in \
          \"Choose a solution (x, y) with x + y minimal.\""
  let count? := [("triple", 3), ("pair", 2), ("quadruple", 4)].findSome? fun (w, n) => if word.startsWith w then some n else none
  if let some n := count? then unless n == objects.size do
    let names ← objects.mapM (·.getUserName)
    throwErrorAt said "it is not clear which {n} numbers these are: this is about {" and ".intercalate (names.toList.map toString)}. Say it, as in \
      \"Choose a solution (x, y) with x + y minimal.\""
  let first? := decls.findIdx? fun d => objects.contains d.fvarId
  -- "(x, y, z) is a solution" has to know which of them is which. If the author has not said "a solution (a, b, c)", this is as in the statement, or in the order in which
  -- they were introduced.
  if named.isEmpty then
    objects := decls.filterMap fun d => if objects.contains d.fvarId then some d.fvarId else none
    if let some names ← inOrderOfStatement? (← objects.mapM (·.getUserName)) then
      objects := (← names.filterMapM fun x => objects.findM? fun y => return (← y.getUserName) == x)
  -- What has got a name because of these numbers, such as `y` in "b = 2y", is another one for each solution.
  let mut later : Array FVarId := #[]
  for d in decls.extract ((first?.getD 0) + 1) decls.size do
    if !objects.contains d.fvarId && !(← isProp d.type) then later := later.push d.fvarId
  let mut facts := #[]
  let mut gone := #[]
  for d in decls do
    if objects.contains d.fvarId then continue
    let depends ← findLocalDeclDependsOn d fun x => objects.contains x || facts.contains x || gone.contains x
    unless depends do continue
    let isOwn ← pure (← isProp d.type) <&&> return !(← findLocalDeclDependsOn d fun x => later.contains x || facts.contains x || gone.contains x)
    if isOwn then facts := facts.push d.fvarId else gone := gone.push d.fvarId
  for h in facts do
    unless (← instantiateMVars (← h.getType)).consumeMData.isAppOf ``Exists do continue
    let others ← (facts.filter (· != h)).mapM fun x => return (.fvar x, toString (← x.getUserName))
    if (← Logic.follows? (← h.getType) others).isSome then
      facts := facts.filter (· != h)
      gone := gone.push h
  if facts.isEmpty then throwErrorAt said "nothing before this says what a solution is"
  return (objects, facts, gone)

/-- What the author says is chosen -/
private def smallestSaid? (fact : Syntax) : Option Syntax := fact.find? (·.isOfKind ``smallestTerm)

/-- Lean that goes down from one solution to a smaller one, until there is none. `nonneg` says that this has an end. -/
private def descentLean (general nonneg : Name) (objects others facts : Array Name) (measure other claims statement : String) (isNat : Bool) : String :=
  let xs := " ".intercalate (objects.toList.map toString)
  let hs := " ".intercalate (facts.toList.map toString)
  let ys := " ".intercalate (others.toList.map toString)
  let ks := " ".intercalate (facts.toList.map (s!"{·}'"))
  let size (m : String) := if isNat then s!"({m})" else s!"({m}).toNat"
  "\n".intercalate [
    "refine Classical.byContradiction fun contrary => ?_",
    s!"have smaller : ∀ (size : Nat) {statement}{claims}{size measure} = size → False := by",
    "  intro size",
    "  induction size using Nat.strongRecOn with",
    "  | _ size smaller =>",
    s!"    intro {xs} {hs} hsize",
    s!"    refine contrary ({general} {xs} {hs} ?_)",
    s!"    intro {ys} {ks}",
    "    refine Classical.byContradiction fun larger => ?_"] ++ (if isNat then "" else s!"\n    have := {nonneg} {ys} {ks}") ++
    s!"\n    exact smaller {size other} (by omega) {ys} {ks} rfl\nexact smaller _ {xs} {hs} rfl"

/-- "Take a counterexample …": suppose that what is to be shown is false, unless that has been supposed. -/
private def supposeFalse : TacticM Unit := do
  if ← withMainContext do return (← whnfR (← getMainTarget)).isConstOf ``False then return
  introLeadingBindersAndArrows
  let g ← getMainGoal
  let contrary ← g.withContext do opposite (← instantiateMVars (← g.getType))
  replaceMainGoal [← supposeContrary g contrary]
  recordImplicitDetail .detail "Here we suppose, for contradiction, that there is a counterexample." "-- by contradiction"

/-- Give names to all numbers of the solution that there is, if the sentence mentions one of them. -/
private def nameSolution (said : Syntax) : TacticM Unit := do
  for _ in [0:6] do
    let lctx ← withMainContext getLCtx
    let mut names : Array Name := #[]
    for s in said.topDown do if s.isIdent then names := names.push s.getId.eraseMacroScopes.getRoot
    let isNew := names.any (!lctx.usesUserName ·)
    let known := names
    let hidden ← withMainContext do
      let decls := lctx.decls.toArray.filterMap id |>.filter (!·.isImplementationDetail)
      let mut hidden := #[]
      for d in decls, i in [0:decls.size] do
        let (``Exists, #[_, .lam x _ _ _]) := (← instantiateMVars d.type).consumeMData.getAppFnArgs | continue
        let some before := if i == 0 then none else decls[i - 1]? | continue
        if known.contains before.userName && d.type.containsFVar before.fvarId && !lctx.usesUserName x.eraseMacroScopes then hidden := hidden.push x.eraseMacroScopes
      return hidden
    unless isNew || !hidden.isEmpty do return
    unless ← takeForGranted (if isNew then said else mkNullNode (hidden.map fun x => (mkIdent x).raw)) do return

/-- "Among all such triples choose one with a + b + c minimal." -/
private def chooseSmallest (ref said : Syntax) (steps : Array Syntax) : TacticM Unit := do
  if hasWord said[0] ["counterexample", "counterexamples"] then supposeFalse
  nameSolution said
  let least ← withMainContext do instantiateMVars (← Term.withoutErrToSorry <| Term.withSynthesize <| Tactic.elabTerm (valued ⟨said[1]⟩) none)
  let type ← withMainContext do whnfR (← inferType least)
  let isNat := type.isConstOf ``Nat
  unless isNat || type.isConstOf ``Int do
    throwErrorAt said[1] "only among natural numbers and integers that are not negative, there is always a smallest one"
  -- "With a - b minimal", where a - b is 0 for every a ≤ b, is not what anybody means.
  if let some surprise := (← withMainContext <| Informalize.unexpectedIn least)[0]? then throwErrorAt said[1] surprise.warning
  let (objects, facts, gone) ← solutionHere said least
  let g ← getMainGoal
  g.withContext do
    let target ← instantiateMVars (← g.getType)
    if objects.any target.containsFVar then
      throwErrorAt ref "what is to be shown is about these numbers, and not about the smallest ones. Suppose first that it is false"
    let all := (objects ++ facts).map mkFVar
    let names ← objects.mapM fun x => return (← x.getUserName).eraseMacroScopes
    let hs ← facts.mapM fun h => return (← h.getUserName).eraseMacroScopes
    let general (e : Expr) : MetaM Expr := mkForallFVars all e
    -- `a'` is another number in the place of `a`.
    let lctx ← getLCtx
    let others := names.map fun x => ((List.range 9).map fun i => Name.mkSimple (x.toString ++ String.join (List.replicate (i + 1) "'"))).find? (!lctx.usesUserName ·)
      |>.getD x
    let withOthers {α : Type} (k : (Expr → Expr) → Array Expr → MetaM α) : MetaM α := do
      let types ← objects.mapM fun x => do instantiateMVars (← x.getType)
      let rec go (rest : List (Name × Expr)) (ys : Array Expr) : MetaM α := match rest with
        | [] => k (·.replaceFVars (objects.map mkFVar) ys) ys
        | (x, t) :: rest => withLocalDeclD x t fun y => go rest (ys.push y)
      go (others.zip types).toList #[]
    -- "for all a', b', c', if they are a solution, then Q"
    let ofOthers (Q : (Expr → Expr) → MetaM Expr) : MetaM Expr := withOthers fun put ys => do
      let claim ← facts.foldrM (init := ← Q put) fun h rest => return mkForall (← mkFreshUserName `h) .default (put (← instantiateMVars (← h.getType))) rest
      mkForallFVars ys claim
    let smallest ← ofOthers fun put => mkAppM ``LE.le #[least, put least]
    -- That there is a smallest one
    let zero ← mkNumeral type 0
    let mut nonneg := Name.anonymous
    let mut g := g
    if !isNat then
      let needed : Obligation := { claim := ← ofOthers fun put => mkAppM ``LE.le #[zero, put least] }
      let (pf, evidence) ← needed.prove ref steps
      nonneg ← mkFreshHypName "nonneg"
      let (fvar, g') ← (← g.assert nonneg needed.claim pf).intro1P
      g := g'
      replaceMainGoal [g]
      if pf.hasSorry then markUnproved fvar
      needed.record s!"have {nonneg} : {← ppExprOneLine needed.claim}" evidence
    g.withContext do
      let h ← mkFreshHypName "smallest"
      let this ← mkFreshHypName "general"
      let type ← general (mkForall h .default smallest target)
      let binders := " ".intercalate (← objects.toList.mapM fun x => return s!"({← x.getUserName} : {← ppExprOneLine (← x.getType)})")
      let claims := String.join (← facts.toList.mapM fun h => return s!"({← ppExprOneLine (← instantiateMVars (← h.getType))}) → ")
      let measure ← ppExprOneLine least
      let otherMeasure ← withOthers fun put _ => ppExprOneLine (put least)
      let lean := descentLean this nonneg names others hs measure otherMeasure claims s!"{binders}, " isNat
      let descend : TacticM (String × InWords) := do
        let .ok tactic := Parser.runParserCategory (← getEnv) `tactic (asOneTactic lean) | throwError "this cannot be read"
        withEnableInfoTree false <| withoutRecover <| evalTactic tactic
        return (lean, say "Among numbers that are not negative, there is a smallest one, so there is a solution where {m} is as small as possible." [("m", ← (← Formula.of least).phrase)])
      let needed : Obligation := { claim := target, given := #[(this, type)], asSaid? := some descend }
      let (pf, evidence) ← needed.prove ref #[]
      let rest ← mkFreshExprSyntheticOpaqueMVar type
      g.assign (mkApp pf rest)
      let lctx ← getLCtx
      let idle := gone ++ (if isNat then #[] else ((lctx.findFromUserName? nonneg).map (·.fvarId)).toArray)
      let (new, g) ← (← rest.mvarId!.tryClearMany (objects ++ facts ++ idle)).introN (names.size + hs.size + 1) (names ++ hs |>.push h).toList
      replaceMainGoal [g]
      modifyGoalTracking fun gt => { gt with smallest := (new.back?.map fun h => (h, new.extract 0 names.size)).toList ++ gt.smallest, refuting := if target.consumeMData.isConstOf ``False then gt.refuting ++ new.back?.toArray else gt.refuting }
      recordImplicitDetail .detail (say "A solution consists of {numbers} here." [("numbers", mathPhrase (", ".intercalate (names.toList.map toString)))]) "-- what is chosen"
      let enough ← mkFreshHypName "other"
      needed.record s!"have {enough} : {← ppExprOneLine needed.statement}" evidence
      let listed := " ".intercalate ((names ++ hs).toList.map toString)
      let unused := String.join (← idle.toList.mapM fun h => return s!" {← h.getUserName}")
      for lean in [s!"refine {enough} ?_", s!"clear {enough} {listed}{unused}", s!"intro {listed} {h}"] do
        recordLeanTactic lean (if steps.isEmpty then .above else .below)

private def withoutLoss : AskingElab := fun ref move _ steps => do
  let .wlog fact := move | throwUnsupportedSyntax
  if let some said := smallestSaid? fact then return ← chooseSmallest ref said steps
  let g ← getMainGoal
  g.withContext do
    let target ← instantiateMVars (← g.getType)
    let fact ← elabDistillProp fact
    -- "Dividing a, b, and c by their greatest common divisor, we may assume …" is about these numbers.
    if let some said := ref.find? fun s => s.isOfKind ``Slot.objects || s.isOfKind ``Slot.numbers || s.isOfKind ``Slot.terms then
      for part in said.topDown do
        unless part.isIdent do continue
        let x ← instantiateMVars (← Term.elabTerm part none)
        if x.isFVar && !(fact.containsFVar x.fvarId!) then throwErrorAt part "'{part.getId}' is not one of the numbers that are said to have no common divisor"
    let needed (objects : Array FVarId) (this h : Name) : TacticM (Expr × Obligation) := do
      -- The Lean for it gives all of them by their place, also what the statement of the theorem leaves to be found.
      let explicit (n : Nat) (e : Expr) : Expr := n.rec (motive := fun _ => Expr → Expr) id (fun _ inner e => match e with
        | .forallE x t b _ => .forallE x t (inner b) .default
        | e => e) e
      let general := explicit objects.size (← mkForallFVars (objects.map mkFVar) (mkForall h .default fact target))
      return (general, { claim := target, given := #[(this, general), (← mkPropHypName (mkNot fact), mkNot fact)], solver? := some (knownReductions this) })
    let mut (objects, idle) ← generalized fact
    -- "We may assume that a is even", where a + b is odd: then `a` and `b` can change places, and the rest is about any two such numbers.
    if steps.isEmpty && !objects.isEmpty then
      let (more, idle') ← generalized fact (withOthers := true)
      if more.size > objects.size then
        if !(← (← needed objects `general `h).2.isKnown) && (← (← needed more `general `h).2.isKnown) then (objects, idle) := (more, idle')
    if objects.isEmpty then throwErrorAt ref "This is not about any object that could be another one."
    let names ← objects.mapM fun h => return (← h.getUserName).eraseMacroScopes
    let h ← mkPropHypName fact
    let args := objects.map mkFVar
    let this ← mkFreshHypName "general"
    let (general, needed) ← needed objects this h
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
