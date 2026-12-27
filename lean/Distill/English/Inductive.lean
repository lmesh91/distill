import Distill.English.HypothesisNames

/-!
# The ways in which something of an inductive type can be made

A case split and an induction ask the same of an inductive type: which constructors it has, and what
each of them says. `forAlternatives` answers this from the eliminator that Lean's `cases` or
`induction` uses. So a natural number is `0` or `k + 1`, and a type can bring its own cases with
`@[cases_eliminator]` and `@[induction_eliminator]`.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

/-- One of the ways in which something of an inductive type can be made. -/
structure Alternative where
  /-- What `cases` and `induction` call it. -/
  constructor : Name
  /-- What it is made of: objects, facts about them, and for an induction what is supposed. -/
  fields : Array Expr
  /-- Whether the constructor has arguments that are not written. -/
  hasImplicit : Bool
  /-- The fields that say what is supposed in an induction. -/
  hypotheses : Array Expr
  /-- The indices of the type and then the thing itself, for this constructor. -/
  values : Array Expr

/-- How `cases` and `induction` introduce this case: `succ k ih`. -/
def Alternative.pattern (a : Alternative) : MetaM String := do
  let names ← a.fields.mapM fun x => return toString (← x.fvarId!.getUserName)
  return " ".intercalate (s!"{if a.hasImplicit then "@" else ""}{a.constructor}" :: names.toList)

/-- A name for another object: `base`, or if that is taken, one of the letters that are usual for
"some other number". -/
private def newObjectName (base : Name) : MetaM Name := do
  let lctx ← getLCtx
  let base := base.eraseMacroScopes
  let base := if base.isAnonymous || base.isInternal then `a else base
  match (#[base, `k, `m, `j, `l]).find? (!lctx.usesUserName ·) with
  | some name => return name
  | none => mkFreshHypName base.toString

/-- Apply `k` to the values that `e` has itself, and to each way in which it can be made. -/
partial def forAlternatives (e : Expr) (forInduction : Bool)
    (k : (values : Array Expr) → Alternative → MetaM α) : MetaM (Array α) := do
  let type ← whnf (← inferType e)
  let .const typeName _ := type.getAppFn | throwNotInductive type
  let some (.inductInfo _) := definedAs? (← getEnv) typeName | throwNotInductive type
  let elim := (← getCustomEliminator? #[e] forInduction).getD <|
    if forInduction then mkRecName typeName else mkCasesOnName typeName
  let info ← getElimInfo elim
  let (args, binders, _) ← forallMetaTelescope info.elimType
  let some major := info.targetsPos.back?.map (args[·]!) | throwNotInductive type
  unless ← isDefEq (← inferType major) type do throwNotInductive type
  let motive := args[info.motivePos]!
  let values ← (info.targetsPos.map (args[·]!)).pop.mapM (instantiateMVars ·)
  let names := info.altsInfo.map (·.name)
  let isAlternative (i : Nat) :=
    i != info.motivePos && !info.targetsPos.contains i && binders[i]!.isExplicit
  let alternatives := (Array.range args.size).filter isAlternative
  (alternatives.zip names).mapM fun (i, name) => do
    withFields motive (← instantiateMVars (← inferType args[i]!))
      { constructor := name, fields := #[], hasImplicit := false, hypotheses := #[], values := #[] }
      (k (values.push e))
where
  throwNotInductive {β} (type : Expr) : MetaM β := do
    throwError "{← ppExprOneLine type} does not say which cases there are"
  /-- Introduce the fields under names that are free. -/
  withFields (motive type : Expr) (a : Alternative) (k : Alternative → MetaM α) : MetaM α := do
    match type with
    | .forallE name fieldType body binder =>
      let isHypothesis := fieldType.getForallBody.getAppFn == motive
      let name ← if isHypothesis then mkFreshHypName "ih"
        else if ← isProp fieldType then mkPropHypName fieldType else newObjectName name
      withLocalDecl name binder fieldType fun x => do
        withFields motive (body.instantiate1 x) { a with
          fields := a.fields.push x
          hasImplicit := a.hasImplicit || !binder.isExplicit
          hypotheses := if isHypothesis then a.hypotheses.push x else a.hypotheses } k
    | _ => k { a with values := type.getAppArgs }

/-- A statement that says which ways there are to make `e`, and a proof of it as a Lean tactic. For a
natural number `n` it is `n = 0 ∨ ∃ k, n = k + 1`. -/
def casesStatement (e : Expr) : MetaM (Expr × String) := do
  let isFact ← isProof e
  let parts ← forAlternatives e false fun values a => do
    let facts ← a.fields.filterM (isProof ·)
    let objects := a.fields.filter (!facts.contains ·)
    -- What makes this case different: the values, unless that is trivial.
    let values := if isFact then values.zip a.values |>.pop else values.zip a.values
    let equations ← values.filterMapM fun (value, given) => do
      if ← withNewMCtxDepth (isDefEq value given) then return none
      return some (← mkEq value given)
    let statements := (← facts.mapM (inferType ·)) ++ equations
    let statement := statements.pop.foldr (init := statements.back?.getD (mkConst ``True)) mkAnd
    let statement ← objects.foldrM (init := statement) fun x body => do
      mkAppM ``Exists #[← mkLambdaFVars #[x] body]
    let known ← (objects ++ facts).mapM fun x => return toString (← x.fvarId!.getUserName)
    -- In each case, `cases` replaces `e` and the indices by their values.
    let evidence := known.toList ++ equations.toList.map (fun _ => "rfl") ++
      if statements.isEmpty then ["trivial"] else []
    let evidence := if evidence.length == 1 then evidence[0]! else s!"⟨{", ".intercalate evidence}⟩"
    return (statement, ← a.pattern, evidence)
  let some (last, _) := parts.back? | return (mkConst ``False, s!"cases {← ppExprOneLine e}")
  let statement := parts.pop.foldr (init := last) fun (part, _) rest => mkOr part rest
  let lines := parts.toList.zipIdx.map fun ((_, pattern, evidence), i) =>
    let side := if i + 1 == parts.size then evidence else s!"Or.inl {evidence}"
    let proof_ := (List.range i).foldl (init := side) fun p j =>
      if j == 0 && i + 1 == parts.size then s!"Or.inr {p}" else s!"Or.inr ({p})"
    s!"  | {pattern} => exact {proof_}"
  return (statement, "\n".intercalate (s!"cases {← ppExprOneLine e} with" :: lines))

end Distill.English
