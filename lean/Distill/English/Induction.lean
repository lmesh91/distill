import Distill.English.Existence
import Distill.English.Inductive
import Distill.English.Obligations

/-!
# Induction

`We proceed by induction on n.` leaves a goal for each constructor of the type of `n`. Those without an
induction hypothesis are base cases, and the others are steps. `Base case:` and `Inductive step:` go
to the next one of each, and can have the proof indented under them.

`We proceed by strong induction on n.` leaves one goal, about any `n`, where the claim is supposed for everything
smaller.

Distill names the new number, and `Suppose that the claim holds for m.` or `Let m : Nat.` renames it.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

/-- The variable that a goal `∀ n, ...` calls `name`, after introducing everything up to it. -/
private partial def introduceUpTo (ref : Syntax) (name : Name) : TacticM Unit := withMainContext do
  if (← getLCtx).usesUserName name then return ()
  let g ← getMainGoal
  let .forallE binder type _ _ := ← whnfR (← g.getType)
    | throwErrorAt ref "there is no {name} here to do induction on"
  let binder ← if ← isProp type then mkPropHypName type else pure binder.eraseMacroScopes
  replaceMainGoal [(← g.intro binder).2]
  recordLeanTactic s!"intro {binder}" .above
  introduceUpTo ref name

/-- The names in the goal that induction makes sense for. -/
private def candidates : TacticM (Array Name) := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let bound := match target with
    | .forallE name type _ _ => #[(name.eraseMacroScopes, type)]
    | _ => #[]
  let free ← (collectFVars {} target).fvarIds.mapM fun h => return (← h.getUserName, ← h.getType)
  let isRecursive (type : Expr) : MetaM Bool := do
    let some name := (← whnf type).getAppFn.constName? | return false
    let some (.inductInfo info) := definedAs? (← getEnv) name | return false
    return info.isRec
  return (← (bound ++ free).filterM (isRecursive ·.2)).map (·.1)

/-- Remember that the steps are in this case of an induction, so that it is finished or reported when the next one
begins. -/
private def beginCase (ref : Syntax) : TacticM Unit := do
  let count := (← getGoals).length
  if count == 0 then return
  let before ← withMainContext getLCtx
  modifyGoalTracking fun gt => { gt with flatCase? := some (ref, count, before), lastClaim? := none }

private def strongInduction (ref : Syntax) (object : Name) : TacticM Unit := withMainContext do
  let some d := (← getLCtx).findFromUserName? object | throwErrorAt ref "there is no {object} here"
  unless (← whnf d.type).isConstOf ``Nat do
    throwErrorAt ref "a strong induction is on a natural number, and {object} is not one"
  let ih ← mkFreshHypName "ih"
  let lean := s!"induction {object} using Nat.strongRecOn with\n  | ind {object} {ih} => ?_"
  runWritten ref lean
  recordLeanTactic lean .above
  let g ← getMainGoal
  let some x ← g.withContext do return (← getLCtx).findFromUserName? object | return
  modifyGoalTracking fun gt => { gt with
    inductionGoals := #[(g, true, #[])] ++ gt.inductionGoals, strongObjects := gt.strongObjects.push x.fvarId }

private def induct : AskingElab := fun ref move _ steps => do
  let .induct object? isStrong := move | throwUnsupportedSyntax
  let object : Ident ← match object? with
    | some object => pure ⟨object⟩
    | none => match ← candidates with
      | #[name] => pure (mkIdentFrom ref name)
      | _ => throwErrorAt ref "Say what the induction is on, as in \"by induction on n\"."
  unless object.raw.isIdent do throwErrorAt object "induction is on an object that has a name"
  introduceUpTo object object.getId
  if isStrong then
    strongInduction ref object.getId
    if !steps.isEmpty then runCases steps
    return
  withMainContext do
    let e ← Tactic.elabTerm object none
    let alternatives ← forAlternatives e true fun _ a => return (← a.pattern, !a.hypotheses.isEmpty)
    let lines := alternatives.toList.map fun (pattern, _) => s!"  | {pattern} => ?_"
    let lean := "\n".intercalate (s!"induction {object.getId} with" :: lines)
    let before := (← getGoals).length
    let known ← getLCtx
    runWritten ref lean
    recordLeanTactic lean .above
    let goals := (← getGoals).take ((← getGoals).length + 1 - before)
    let goals ← (goals.toArray.zip alternatives).mapM fun (g, _, isStep) => g.withContext do
      let mut objects := #[]
      for d in ← getLCtx do
        if !known.contains d.fvarId && !d.isImplementationDetail && !(← isProp d.type) then
          objects := objects.push d.fvarId
      return (g, isStep, if isStep then objects else #[])
    let bases := alternatives.filterMap fun (pattern, isStep) => if isStep then none else some pattern
    -- The name of the constructor is only enough in a pattern.
    let type := (← whnf (← inferType e)).getAppFn.constName?.getD .anonymous
    let bases := bases.map fun c => if type == ``Nat then "0" else if c.contains ' ' then c else s!"{type}.{c}"
    modifyGoalTracking fun gt => { gt with
      inductionGoals := goals ++ gt.inductionGoals
      -- The step is for a sentence that is about it, as another case is.
      awaitedCases := goals.foldl (init := gt.awaitedCases) fun found (g, isStep, objects) => if isStep && !objects.isEmpty then found.insert g else found
      inductionObjects := gt.inductionObjects.push (object.getId.eraseMacroScopes, bases) }
  if steps.isEmpty then beginCase ref else runCases steps

@[distill_clause Move.induct] def elabInduct := induct.clause
@[distill_indented_section Move.induct] def elabInductWithSteps := induct.section

private def inductionCase : AskingElab := fun ref move _ steps => do
  let .inductionCase isStep closes := move | throwUnsupportedSyntax
  if isStep then leaveFlatCase
  let goals ← getGoals
  let parts := (← getGoalTracking).inductionGoals.filter (·.2.1 == isStep)
  -- In a Lean `induction`, the goal is the case that the sentence is about.
  let isLean := (← getGoalTracking).inductionGoals.isEmpty && !goals.isEmpty
  let some i := if isLean then some 0 else goals.findIdx? fun g => parts.any (·.1 == g)
    | throwErrorAt ref s!"There is no {if isStep then "inductive step" else "base case"} left to show."
  if i > 0 then recordLeanTactic s!"rotate_left {i}" .above
  let rest := goals.drop (i + 1) ++ goals.take i
  setGoals (goals[i]! :: rest)
  modifyGoalTracking fun gt => { gt with awaitedCases := gt.awaitedCases.erase goals[i]! }
  if closes || !steps.isEmpty then
    let claim ← goals[i]!.getType
    { claim : Obligation }.closeGoal ref steps
  else beginCase ref

@[distill_clause Move.inductionCase] def elabInductionCase := inductionCase.clause
@[distill_indented_section Move.inductionCase]
def elabInductionCaseWithSteps := inductionCase.section

/-- Marks where a sentence names the object of an induction that is over, so that it counts as read. -/
structure InductionOn where
  object : Name
  deriving TypeName

/-- "By induction, the result holds for all n." comes after both parts are shown. -/
scoped syntax (name := dcByInduction)
  (&"By " <|> &"by ") (&"the " &"principle " &"of ")? (&"mathematical ")? &"induction" notFollowedBy(&"on ") (", ")?
  ((&"the " (&"result" <|> &"claim" <|> &"statement" <|> &"theorem" <|> &"formula" <|> &"proposition")
      (&"holds" <|> (&"is " &"true") <|> &"follows")
      (&"for " (&"all " <|> &"every ") ((&"natural " (&"numbers " <|> &"number ")) <|> &"integers " <|> &"integer ")? formulaParser)?)
    <|> distill_prop) : distill_clause

@[distill_clause dcByInduction] def elabByInduction : ClauseElab := fun ref _ => do
  if !(← getGoals).isEmpty then
    throwErrorAt ref "the induction is not finished: {← (← getMainGoal).withContext (do ppExprOneLine (← getMainTarget))} is left to show"
  let said := ref.getArgs.back!
  if said.isOfKind ``dpProposition then return ← elabForwardStep #[] said .none (allowPostClose := true)
  -- "The result holds for all n" has to be about the object of the induction, and nothing is called `n` any more.
  let some object := said.find? (·.isIdent) | return
  let some (_, bases) := (← getGoalTracking).inductionObjects.find? (·.1 == object.getId.eraseMacroScopes)
    | throwErrorAt object "the induction is not on {object}"
  let says (word : String) := (said.find? fun s => s matches .atom .. && s.getAtomVal.trimAscii.toString.startsWith word).isSome
  if says "integer" && bases.contains "0" then throwErrorAt object "the induction is on a natural number, and not on every integer"
  pushInfoLeaf (.ofCustomInfo { stx := object, value := .mk ({ object := object.getId } : InductionOn) })

/-- "Suppose that the claim holds for k", in the step of an induction -/
def supposeClaimFor (ref object : Syntax) : TacticM Unit := do
  -- This begins the step, whether or not the base case is finished.
  let isStep (g : MVarId) : TacticM Bool := return (← getGoalTracking).inductionGoals.any fun (g', isStep, _) => g' == g && isStep
  if let g :: others := ← getGoals then
    if !(← isStep g) && (← others.anyM isStep) then
      leaveFlatCase
      if let some i := (← (← getGoals).mapM isStep).idxOf? true then goToGoal i
  let begun ← getMainGoal
  modifyGoalTracking fun gt => { gt with awaitedCases := gt.awaitedCases.erase begun }
  if ← nameInductionObject object.getId object then return ()
  -- The goal can also say it: `∀ k, P k → P (k + 1)`.
  let name := object.getId
  let g ← getMainGoal
  let .forallE _ _ (.forallE _ claim _ _) _ := ← g.withContext do whnfR (← g.getType)
    | throwErrorAt ref "This is not the step of an induction, so say what is supposed."
  unless claim.hasLooseBVars do
    throwErrorAt ref "This is not the step of an induction, so say what is supposed."
  let (_, g) ← g.intro name
  let h ← g.withContext (mkFreshHypName "ih")
  replaceMainGoal [(← g.intro h).2]
  recordLeanTactic s!"intro {name} {h}"

/-- "Assume that the statement is true for some k ≥ 0": the same, and what is said of `k` has to be true. -/
private def supposeClaimForSome? (ref fact : Syntax) : TacticM Bool := do
  let some (phrase, facts) := saidOfSome? fact | return false
  let isAboutGoal (fact : Syntax) := (fact.find? fun s => s.isOfKind ``goalWordTerm && s[0].getId == theGoal).isSome
  unless facts.all isAboutGoal do return false
  let some d ← observing? (withMainContext (introduced #[] phrase)) | return false
  let #[x] := d.names | return false
  supposeClaimFor ref x
  if let some type := d.type? then checkTypeOf x.getId type
  for condition in d.conditions do
    let claim ← withMainContext do instantiateMVars (← Tactic.elabTermEnsuringType condition (mkSort Level.zero))
    try discard <| withMainContext (proveClaimWithAudit claim #[] .none)
    catch _ => throwErrorAt fact "the step is about every {x.getId}, so nothing else can be supposed of {x.getId} than the claim"
  return true

@[distill_clause Move.introduce]
def elabIntroduce : ClauseElab := onMove fun ref move _ => do
  let .introduce items := move | throwUnsupportedSyntax
  if let #[.fact fact] := items then if ← supposeClaimForSome? ref fact then return
  -- "Case 1. Suppose P."
  if let (some step, #[.fact fact]) := ((← getGoalTracking).caseOpens?, items) then
    if step + 1 == (← getGoalTracking).currentStepIdx then
      return ← elabClause (mkNode ``dcOpenCase #[mkAtom "", fact])
  if let #[.described names phrase] := items then
    let before ← saveState
    try return ← introduce items catch e =>
      -- Also what was recorded: the Lean of this attempt introduces something else.
      before.restore (restoreInfo := true)
      -- The goal is not about all of them, so what is said of the object says which one it is.
      let saysMore ← withMainContext do return ((← observing? (introduced (names.map (⟨·⟩)) phrase)).any (!·.conditions.isEmpty))
      let known ← withMainContext getLCtx
      if saysMore && (← withMainContext (introduced (names.map (⟨·⟩)) phrase)).names.all (fun x => !(known.findFromUserName? x.getId).any (!·.isAuxDecl)) then
        let d ← withMainContext (introduced (names.map (⟨·⟩)) phrase)
        nameDescribed ref names phrase
        if let some type := d.type? then for x in d.names do checkTypeOf x.getId type (isInduction := false)
        return
      throw e
  introduce items

@[distill_clause dcSuppose]
def elabSupposeFirst : ClauseElab := fun ref _ => introduce #[.fact ref[1]]

@[distill_clause Move.supposeFor]
def elabSupposeFor : ClauseElab := onMove fun ref move _ => do
  let .supposeFor object _ := move | throwUnsupportedSyntax
  supposeClaimFor ref object

end Distill.English
