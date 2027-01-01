import Distill.Core.Sentences

/-!
# Numbers for which a claim is false

When a step does not follow, it helps to know whether it is only not explained, or wrong. If a claim is about numbers, this looks for
small ones for which everything that is known about them is true and the claim is not. Lean checks both, so what is said here is
right. A fact that is not decided counts as one that may fail, and facts about other things are not mentioned. If none are found, nothing is known, and nothing is said.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

private def isNumber (type : Expr) : Bool := type.isConstOf ``Nat || type.isConstOf ``Int || type.isConstOf ``Rat

/-- Whether a statement without variables is true. `none` if it is not decided soon. `left` says how many more statements can be looked at, since "there are
a, b and c" is a different one for each choice of these. -/
private partial def isTrue? (left : IO.Ref Nat) (p : Expr) (fuel : Nat := 2) : MetaM (Option Bool) := do
  if (← left.get) == 0 then return none
  left.modify (· - 1)
  let decided? ← try
      let d ← mkDecide p
      let value := (← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) (← instantiateMVars d))).consumeMData
      pure (if value.isConstOf ``true then some true else if value.isConstOf ``false then some false else none)
    catch _ => pure none
  if decided?.isSome then return decided?
  -- "x ≡ 1 or x ≡ 2 (mod 3)": Lean decides none of these until its words are unfolded.
  match p.consumeMData.getAppFnArgs with
  | (``Or, #[a, b]) =>
    let a? ← isTrue? left a fuel
    if a? == some true then return a?
    let b? ← isTrue? left b fuel
    return if b? == some true || a? == some false then b? else none
  | (``And, #[a, b]) =>
    let a? ← isTrue? left a fuel
    if a? == some false then return a?
    let b? ← isTrue? left b fuel
    return if b? == some false || a? == some true then b? else none
  | (``Not, #[a]) => return (← isTrue? left a fuel).map (!·)
  | _ => pure ()
  if fuel == 0 then return none
  -- "n is even" says that there is some `k`.
  let some q ← unfolded? p | return none
  if !q.isAppOfArity ``Exists 2 then return ← isTrue? left q (fuel - 1)
  let body := q.appArg!
  unless body.isLambda && (body.bindingDomain!.isConstOf ``Nat || body.bindingDomain!.isConstOf ``Int) do return none
  for value in (List.range 13).flatMap fun n : Nat => [Int.ofNat n, -Int.ofNat n] do
    if value < 0 && body.bindingDomain!.isConstOf ``Nat then continue
    if (← isTrue? left (body.beta #[← numeral body.bindingDomain! value]) (fuel - 1)) == some true then return some true
  -- There is none if that follows from what `omega` knows.
  if ← cannotBe q then return some false
  return none
where
  unfolded? (p : Expr) : MetaM (Option Expr) := do
    let p := p.consumeMData
    if p.isAppOfArity ``Exists 2 then return some p
    return (← unfoldDefinition? p).map (·.headBeta)
  numeral (type : Expr) (value : Int) : MetaM Expr := do
    if type.isConstOf ``Nat then mkNumeral type value.natAbs
    else if value < 0 then mkAppM ``Neg.neg #[← mkNumeral type value.natAbs] else mkNumeral type value.natAbs
  cannotBe (p : Expr) : MetaM Bool := withoutModifyingState do
    try
      let goal ← mkFreshExprSyntheticOpaqueMVar (mkNot p)
      let goals ← Term.TermElabM.run' <| Term.withoutErrToSorry <| Tactic.run goal.mvarId! do
        evalTactic (← `(tactic| (intro ⟨k, h⟩; omega)))
      return goals.isEmpty
    catch _ => return false

/-- The value of an expression without variables, as a number. -/
private def value? (e : Expr) : MetaM (Option String) := do
  let type ← whnfR (← inferType e)
  let value ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)
  if type.isConstOf ``Nat then return (value.rawNatLit? <|> value.nat?).map toString
  if !type.isConstOf ``Int then return none
  match value.getAppFnArgs with
  | (``Int.ofNat, #[n]) => return (← natOf? n).map toString
  | (``Int.negSucc, #[n]) => return (← natOf? n).map fun n => toString (-(Int.ofNat n) - 1)
  | _ => return none
where natOf? (e : Expr) : MetaM (Option Nat) := do
  return (← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)).rawNatLit?

/-- Say for which numbers `claim` is false, although what is known holds for them. -/
def falseFor? (claim : Expr) : MetaM (Option MessageData) := do
  -- "Let a = 1": what `a` is known to be is a part of the claim.
  let values := (← getLCtx).decls.toArray.filterMap id |>.filter (·.isLet) |>.map (·.fvarId)
  let written (e : Expr) : MetaM Expr := do
    let e ← instantiateMVars e
    if values.isEmpty then return e else zetaDeltaFVars e values
  let claim ← written claim
  if claim.hasExprMVar || !(← isProp claim) then return none
  -- The variables of the claim, and those that the facts about them mention.
  let mut vars := (collectFVars {} claim).fvarIds
  let mut facts : Array Expr := #[]
  let known := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail)
  let known ← known.filterM fun d => isProp d.type
  let mut goesOn := true
  while goesOn do
    goesOn := false
    for d in known do
      let type ← written d.type
      let about := (collectFVars {} type).fvarIds
      if facts.contains type || !about.any vars.contains then continue
      facts := facts.push type
      goesOn := true
      vars := vars ++ about.filter (!vars.contains ·)
  if vars.isEmpty || vars.size > 4 then return none
  let decls ← vars.mapM (·.getDecl)
  unless decls.all fun d => isNumber d.type && !d.isLet do return none
  let candidates : List Int := if vars.size ≤ 2 then [0, 1, 2, -1, -2, 3, -3, 4, 5, 6, 7] else if vars.size == 3 then [0, 1, 2, -1, 3] else [0, 1, 2, -1]
  let all := decls.foldl (init := [[]]) fun found d =>
    found.flatMap fun values => (if d.type.isConstOf ``Nat then candidates.filter (· ≥ 0) else candidates).map (values ++ [·])
  -- The smallest numbers first, and of those the ones that are not negative. Equal ones stay in order, so the answer is always the same.
  let size (values : List Int) := 2 * (values.map Int.natAbs).foldl (· + ·) 0 + (values.filter (· < 0)).length
  let all := (all.map fun values => (size values, values)).mergeSort fun a b => a.1 ≤ b.1
  let xs := vars.map mkFVar
  let left ← IO.mkRef 800
  -- What says that something exists takes longest, and most numbers fail before.
  let (hard, simple) := facts.partition fun fact => (fact.find? (·.isAppOf ``Exists)).isSome
  facts := simple ++ hard
  for (_, values) in all do
    if (← left.get) == 0 then return none
    let numbers ← (decls.zip values.toArray).mapM fun (d, v) => isTrue?.numeral d.type v
    let put (e : Expr) : Expr := e.replaceFVars xs numbers
    unless ← facts.allM fun fact => return (← isTrue? left (put fact)) == some true do continue
    unless (← isTrue? left (put claim)) == some false do continue
    let given := (decls.zip values.toArray).toList.map fun (d, v) => s!"{d.userName.eraseMacroScopes} = {v}"
    let given := if given.length < 2 then ", ".intercalate given else
      ", ".intercalate given.dropLast ++ " and " ++ given.getLast!
    let values? ← do
      let some (l, r) := sides? claim | pure none
      let (some l, some r) := (← value? (put l), ← value? (put r)) | pure none
      pure (some (l, r))
    let why := match values? with
      | some (l, r) => s!": the left side is {l}, and the right side is {r}"
      | none => ""
    let known := if facts.isEmpty then "" else if vars.size == 1 then ", which satisfies everything that is known about it" else
      ", which satisfy everything that is known about them"
    return some m!"In fact, it is false for {given}{known}{why}"
  return none
where
  sides? (claim : Expr) : Option (Expr × Expr) := do
    let args := claim.consumeMData.getAppArgs
    guard <| [``Eq, ``LT.lt, ``LE.le, ``GT.gt, ``GE.ge].contains (← claim.getAppFn.constName?) && args.size ≥ 3
    return (args[args.size - 2]!, args[args.size - 1]!)

end Distill.English
