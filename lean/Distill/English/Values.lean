import Distill.English.HypothesisNames
import Distill.English.Mismatch

/-!
# Names and values for objects

"Take n = 2" when something is to be found or refuted, and "Let c = a + b", which gives a name to a value.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

/-- `x = 3` for a goal `∃ x, P x`. `x` is an abbreviation, so what is left can be said about `x` or
about `3`. -/
def takeValue (x value : Syntax) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let whole := g
  let target ← whnf (← g.getType)
  -- A value for which `P` fails shows that "for every x, P" is false.
  let refuted? ← match ← negated? (← instantiateMVars (← g.getType)) with
    | some all => do
      let all ← whnfR all
      let .forallE x T body _ := all | pure none
      pure (if ← isProp T then none else some (x, T, body, all))
    | none => pure none
  if refuted?.isNone && !target.isAppOfArity ``Exists 2 then
    throwErrorAt x "the goal {← ppExprOneLine (← g.getType)} does not say that something exists"
  let (bound, type) := match refuted? with
    | some (x, T, _) => (x, T)
    | none => (match target.appArg! with | .lam x .. => x | _ => `x, target.appFn!.appArg!)
  let lctx ← getLCtx
  let name := if x.getId.isAnonymous then lctx.getUnusedName bound.eraseMacroScopes else x.getId.eraseMacroScopes
  let v ← try Term.withoutErrToSorry (Tactic.elabTermEnsuringType value type) catch e =>
    -- "The natural number 3", where an integer is needed
    let some v ← observing? (Term.withoutErrToSorry (Term.withSynthesize (Term.elabTerm value none))) | throw e
    let kind (e : Expr) : MetaM String := return (← kindOf e).elim "something else" (·.source)
    let wanted ← withLocalDeclD `x type fun x => kind x
    throwErrorAt value "this is {← kind v}, and {wanted} is needed here"
  let v ← instantiateMVars v
  let lean ← ppExprOneLine v
  let isSame ← if v.isFVar then pure ((← v.fvarId!.getUserName) == name) else pure false
  let (v, g) ← if !isSame then
      let (fvar, g) ← (← g.define name type v).intro1P
      recordLeanTactic s!"let {name} : {← ppExprOneLine type} := {lean}"
      pure (mkFVar fvar, g)
    else pure (v, g)
  if !x.getId.isAnonymous then g.withContext (Term.addTermInfo' x v (isBinder := !isSame))
  -- "Hence there are such a, b, and c" can come after what they satisfy.
  if refuted?.isNone then modifyGoalTracking fun gt => { gt with generalGoals := gt.generalGoals.push whole }
  if let some (_, _, body, all) := refuted? then
    return ← g.withContext do
      let claim := mkNot (body.instantiate1 v)
      let rest ← mkFreshExprSyntheticOpaqueMVar claim
      g.assign (.lam `all all (mkApp rest (mkApp (.bvar 0) v)) .default)
      replaceMainGoal [rest.mvarId!]
      let h ← mkFreshHypName
      recordLeanTactic s!"suffices {h} : {← ppExprOneLine claim} from fun all => {h} (all {name})"
  g.withContext do
    let rest ← mkFreshExprSyntheticOpaqueMVar (mkApp target.appArg! v).headBeta
    g.assign (mkApp4 (mkConst ``Exists.intro target.getAppFn.constLevels!) type target.appArg! v rest)
    replaceMainGoal [rest.mvarId!]
  recordLeanTactic s!"refine ⟨{name}, ?_⟩"

/-- What a counterexample to "if P, then Q" has to do is to satisfy `P` and not `Q`. Returns whether the
goal is about a counterexample. -/
def openCounterexample : TacticM Bool := withMainContext do
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  if (← whnfR target).isAppOf ``Exists then return false
  let some failing ← negated? target | return false
  let mut premises := #[]
  let mut rest := failing
  repeat
    let some (p, q) := rest.consumeMData.arrow? | break
    unless ← isProp p do break
    premises := premises.push p
    rest := q
  let mut claim := target
  if !premises.isEmpty then
    claim := premises.foldr mkAnd (mkNot rest)
    let new ← mkFreshExprSyntheticOpaqueMVar claim
    -- `h.2.2 (all h.1 h.2.1)`
    let mut part : Expr := new
    let mut path := "h"
    let mut used : Expr := .bvar 0
    let mut lean := "all"
    for _ in premises do
      used := mkApp used (← mkAppM ``And.left #[part])
      lean := s!"{lean} {path}.1"
      part ← mkAppM ``And.right #[part]
      path := path ++ ".2"
    g.assign (.lam `all failing (mkApp part used) .default)
    replaceMainGoal [new.mvarId!]
    recordLeanTactic s!"suffices h : {← ppExprOneLine claim} from fun all => {path} ({lean})"
  modifyGoalTracking fun gt => { gt with owed := gt.owed.push claim }
  return true

/-- After "Take n = 2", a part `n = 2` of what is left holds because of what `n` is. -/
partial def dropKnownParts : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let some (p, q) := (← instantiateMVars (← g.getType)).and? | return
  let isKnown (e : Expr) : MetaM Bool := do
    let some (_, a, b) := (← zetaDeltaFVars e (← localValues e)).eq? | return false
    return a == b
  let (isLeft, isRight) := (← isKnown p, ← isKnown q)
  unless isLeft || isRight do return
  let rfl_ (e : Expr) : MetaM Expr := do
    let some (_, a, _) := e.eq? | unreachable!
    mkExpectedTypeHint (← mkEqRefl a) e
  let rest ← mkFreshExprSyntheticOpaqueMVar (if isLeft then q else p)
  if isLeft && isRight then
    g.assign (← mkAppM ``And.intro #[← rfl_ p, ← rfl_ q])
    replaceMainGoal []
    recordGoalClosed g
    return ← recordLeanTactic "exact ⟨rfl, rfl⟩"
  g.assign (← if isLeft then mkAppM ``And.intro #[← rfl_ p, rest] else mkAppM ``And.intro #[rest, ← rfl_ q])
  replaceMainGoal [rest.mvarId!]
  recordLeanTactic (if isLeft then "refine ⟨rfl, ?_⟩" else "refine ⟨?_, rfl⟩")
  dropKnownParts
where
  localValues (e : Expr) : MetaM (Array FVarId) :=
    (collectFVars {} e).fvarIds.filterM fun x => return (← x.getDecl).isLet

/-- "(b, a) = (2, 1)", where there are to be an `a` and a `b`: the names say which value is meant, and not the order. New names go by the order. -/
def inOrderOfGoal (objects values : Array Syntax) : TacticM (Array Syntax × Array Syntax) := withMainContext do
  let mut wanted : Array Name := #[]
  let mut e ← whnf (← instantiateMVars (← getMainTarget))
  let mut isExists := true
  if let some all ← negated? (← instantiateMVars (← getMainTarget)) then if !e.isAppOfArity ``Exists 2 then e := all; isExists := false
  repeat
    if isExists then
      let (``Exists, #[_, .lam x _ body _]) := e.consumeMData.getAppFnArgs | break
      wanted := wanted.push x.eraseMacroScopes
      e := body
    else
      let .forallE x T body _ := e.consumeMData | break
      if !T.hasLooseBVars then if ← isProp T then break
      wanted := wanted.push x.eraseMacroScopes
      e := body
  let names := objects.map fun x => x.getId.eraseMacroScopes
  let known := names.filter wanted.contains
  if known.isEmpty || objects.size > wanted.size || names == wanted.extract 0 names.size then return (objects, values)
  if known.size < names.size || known.toList.eraseDups.length < known.size then
    throwErrorAt objects[0]! "it is not clear which value is for which of {", ".intercalate (wanted.toList.map toString)}. Give each of them its value by its name"
  let mut ordered := #[]
  for x in wanted do if let some i := names.idxOf? x then ordered := ordered.push (objects[i]!, values[i]!)
  -- A value for the second alone leaves the first open.
  if ordered.map (·.1.getId.eraseMacroScopes) != wanted.extract 0 ordered.size then
    throwErrorAt objects[0]! "say first what {wanted[0]!} is"
  return (ordered.map (·.1), ordered.map (·.2))

/-- "Let c = a + b" gives `a + b` a name. If the goal says that there is something, that is its value. -/
def defineObjects (objects values : Array Syntax) : TacticM Unit := do
  let isCounterexample ← isRefutation
  let (objects, values) ← if objects.size > 1 then inOrderOfGoal objects values else pure (objects, values)
  for (x, value) in objects.zip values do defineObject x value
  if isCounterexample && !(← isRefutation) then discard openCounterexample
where
  /-- The goal says that not everything has some property. -/
  isRefutation : TacticM Bool := withMainContext do
    let some all ← negated? (← instantiateMVars (← getMainTarget)) | return false
    let .forallE _ T _ _ ← whnfR all | return false
    return !(← isProp T)
  defineObject (x value : Syntax) : TacticM Unit := withMainContext do
    if ← isRefutation then return ← takeValue x value
    if (← whnfR (← getMainTarget)).isAppOfArity ``Exists 2 then
      takeValue x value
      return ← dropKnownParts
    let name := x.getId.eraseMacroScopes
    if (← getLCtx).usesUserName name then throwErrorAt x "'{name}' is the name of something else already"
    let (value, type?) := match value with
      | `($v ∈ $T) => (v.raw, some T.raw)
      | _ => (value, none)
    let v ← Term.withoutErrToSorry <| Term.withSynthesize do
      let type? ← type?.mapM fun T => Term.elabType T
      Term.elabTermEnsuringType (valued ⟨value⟩) type?
    let v := (← instantiateMVars v).consumeMData
    let type ← instantiateMVars (← inferType v)
    -- "Let B = ∅": a line below would say what its elements are, and nobody could check this line by itself.
    if v.hasExprMVar || type.hasExprMVar then
      throwErrorAt value "nothing here says what kind of object '{name}' is. Say it in this sentence, as in '(∅ : Set ℤ)'"
    let h ← mkFreshHypName s!"h{name}"
    let statement ← withLocalDeclD name type fun x => do
      mkAppM ``Exists #[← mkLambdaFVars #[x] (← mkEq x v)]
    let pf ← mkAppOptM ``Exists.intro #[none, statement.appArg!, v, ← mkEqRefl v]
    let (fvar, g) ← (← (← getMainGoal).assert h statement pf).intro1P
    let goals ← g.cases fvar #[{ explicit := true, varNames := [name, h] }]
    replaceMainGoal (goals.toList.map (·.mvarId))
    -- What `(∅ : Set ℤ)` is made of cannot be seen in `∃ B, B = ∅`.
    let shown ← ppExprOneLine statement
    let shown ← if v.hasFVar || (shown.splitOn s!"({name} : ").length > 1 then pure shown else
      pure s!"∃ ({name} : {← ppExprOneLine type}), {name} = {← ppExprOneLine v}"
    recordLeanTactic s!"obtain ⟨{name}, {h}⟩ : {shown} := ⟨_, rfl⟩"

end Distill.English
