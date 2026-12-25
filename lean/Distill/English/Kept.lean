import Lean

/-!
# What was understood is not read again

A definition in English is taken apart, and Lean elaborates each part where the author wrote it. Then the parts become a declaration.
On the way they may not turn into text: `(0 : K) ≠ 1` is printed as `0 ≠ 1`, and whoever reads that takes it for natural numbers. With
such a law, a field can have one element.

So an expression that has been elaborated is *kept*. The command that makes the declaration only has a mark with its number, `kept% 3`,
and Lean puts the expression there. There is nothing in between that could be read in another way. For the Lean that is shown to a
reader, `textOfKept` prints the expressions, and that text has to pass `Faithful` like any other.

`checkKept` compares what was declared with what was kept. It should never find anything.
-/

namespace Distill.English

open Lean Meta Elab Command

/-- An elaborated expression, as a function of the variables in it, which are found again by their names. -/
structure Kept where
  levelParams : List Name
  value : Expr
  /-- How many variables are found again. The expression can be a function itself. -/
  variables : Nat
  deriving Inhabited

/-- Only for the file that is being read, and only while its commands run. -/
initialize keptExt : EnvExtension (Array Kept) ← registerEnvExtension (pure #[])

/-- An expression that was kept. Nobody writes this. -/
syntax (name := keptTerm) "kept% " num : term

/-- Keep `e`, and return what stands for it in a command. -/
def keep (e : Expr) : TermElabM Term := do
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let used := (← (collectFVars {} e).addDependencies).fvarIds
  let lctx ← getLCtx
  let used := used.qsort fun x y => ((lctx.find? x).map (·.index)).getD 0 < ((lctx.find? y).map (·.index)).getD 0
  let value ← Term.levelMVarToParam (← instantiateMVars (← mkLambdaFVars (used.map mkFVar) e))
  if value.hasMVar || value.hasFVar then throwError "Lean cannot find out all of{indentExpr e}"
  let kept := keptExt.getState (← getEnv)
  modifyEnv (keptExt.setState · (kept.push { levelParams := (collectLevelParams {} value).params.toList, value, variables := used.size }))
  `(kept% $(quote kept.size))

/-- The expression with these variables. `variable?` says which one has a name and a type. -/
private partial def Kept.instantiate (kept : Kept) (variable? : Name → Expr → MetaM (Option Expr)) : MetaM Expr := do
  let levels ← kept.levelParams.mapM fun _ => mkFreshLevelMVar
  go kept.variables (kept.value.instantiateLevelParams kept.levelParams levels)
where
  go (left : Nat) (e : Expr) : MetaM Expr := match left, e with
    | left + 1, .lam x type body i => do
      let type ← instantiateMVars type
      let found? ← if i.isInstImplicit then (match ← trySynthInstance type with | .some inst => pure (some inst) | _ => pure none)
        else variable? x type
      let some found := found? | throwAutoBoundImplicitLocal x
      unless ← isDefEq (← inferType found) type do throwError "nothing above says what '{x}' is"
      go left (body.instantiate1 found)
    | _, e => instantiateMVars e

private def keptOf (stx : Syntax) : CoreM Kept := do
  let all := keptExt.getState (← getEnv)
  let some kept := stx[1].isNatLit?.bind (all[·]?) | throwErrorAt stx "nothing was kept here"
  return kept

@[term_elab keptTerm] def elabKept : Term.TermElab := fun stx _ => do
  let kept ← keptOf stx
  kept.instantiate fun x _ => return (← getLCtx).findFromUserName? x |>.map (·.toExpr)

/-- `source` with a text for each expression that is kept in it, for a reader. -/
def textOfKept (source : String) (options : Options → Options := id) : CommandElabM String := do
  let parts := source.splitOn "kept% "
  let kept := keptExt.getState (← getEnv)
  let mut text := parts.headD ""
  for part in parts.drop 1 do
    let digits := part.takeWhile Char.isDigit |>.toString
    let some k := kept[digits.toNat!]? | throwError "nothing was kept here"
    let shown ← liftTermElabM <| withOptions options <| lambdaBoundedTelescope k.value k.variables fun _ body => return (← ppExpr body).pretty 100000
    text := text ++ shown ++ (part.drop digits.length).toString
  return text

/-- Whether the field `field` of the structure `name` is what was kept as `stx`. -/
def checkKept (name field : Name) (stx : Syntax) : CommandElabM Unit := liftTermElabM do
  let kept ← keptOf stx
  let some info := getFieldInfo? (← getEnv) name field | throwErrorAt stx "'{field}' is no field"
  let parameters := (← getConstInfoInduct name).numParams
  forallBoundedTelescope (← getConstInfo info.projFn).type (some (parameters + 1)) fun xs type => do
    let some self := xs.back? | throwError "'{field}' is about nothing"
    let expected ← kept.instantiate fun x _ => do
      if let some y ← xs.pop.findM? fun y => return (← y.fvarId!.getUserName) == x then return some y
      try some <$> mkProjection self x catch _ => return none
    unless ← withReducibleAndInstances (isDefEq type expected) do
      throwError "Distill has made something else of '{field}':{indentExpr type}\nand it should be{indentExpr expected}"

end Distill.English
