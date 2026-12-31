import Distill.English.Obligations

/-!
# Without loss of generality

`Without loss of generality, suppose that a ≤ b.` goes on with a proof for all `a` and `b` with
`a ≤ b`. "We may assume that a ≤ b" says the same. That this is enough is an obligation: the goal has to follow when `a ≤ b` is false, from the
statement that the rest of the proof shows. Distill never assumes that the cases are symmetric. The
writer shows it under the sentence, usually by applying that statement to `b` and `a`.

Some reductions are made in the same way each time, such as dividing by a common divisor. A library can know how, and says so with
`@[distill_reduction]`. Then Distill tries it, and what it finds is a detail of the step. That everything says the same when `a` and `b` change places
is tried in the same way.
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
abbrev Reduction := (general : LocalDecl) → TacticM (String × Phrase)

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
private def knownReductions (general : Name) : TacticM (String × Phrase) := withMainContext do
  let some d := (← getLCtx).findFromUserName? general | throwError "nothing to reduce this to"
  for name in reductionExt.getState (← getEnv) do
    let before ← saveState
    try
      let reduction ← reductionNamed name
      return ← reduction d
    catch _ => undo before
  bySymmetry d

private def withoutLoss : AskingElab := fun ref move _ steps => do
  let .wlog fact := move | throwUnsupportedSyntax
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
