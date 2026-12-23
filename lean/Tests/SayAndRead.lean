import Distill

/-!
# What Distill says, it reads back as the same

`sayProp` puts a proposition in words, and `Distill.English.Grammar` reads words. This says many
propositions and reads them back: ones that are put together at random, and the theorems of Lean's own
library. If words would be read as something else, `sayProp` has to leave a formula.
-/

namespace Distill.Tests.SayAndRead

open Lean Meta Elab Command Distill Distill.Core Distill.English

/-- Whether a proposition introduces a number that Lean had to choose a type for. -/
private def introducesSomeNumber (e : Expr) : Bool :=
  (e.find? fun e => e.isBinding && !e.bindingName!.hasMacroScopes &&
    (e.bindingDomain!.find? (·.isConstOf ``SomeNumber)).isSome && !(e.bindingDomain!.find? (·.isAppOf ``OfNat.ofNat)).isSome).isSome

/-- How `e` is said, if it is not read back as `e`, and what went wrong. -/
private def misread? (e : Expr) : TermElabM (Option String) := do
  let words := (← sayProp e).source
  let .ok stx := Parser.runParserCategory (← getEnv) `distill_prop words
    | return some s!"{words}\n  cannot be read"
  let saved ← saveState
  try
    let read ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabType (← distillPropToTerm stx)
    if ← withNewMCtxDepth (isDefEq (← instantiateMVars read) e) then
      saved.restore
      -- It has to say what it is about without the help of a guess, which a reader could not know of.
      let unsaid ← withSomeNumber do
        try
          let read ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabType (← distillPropToTerm stx)
          return introducesSomeNumber (← instantiateMVars read)
        catch _ => return false
      return if unsaid then some s!"{words}\n  does not say what kind of number it is about" else none
    return some s!"{words}\n  is read as {← ppExpr (← instantiateMVars read)}\n  and not {← ppExpr e}"
  catch err => return some s!"{words}\n  {← err.toMessageData.toString}"
  finally saved.restore

private def report (what : String) (total : Nat) (wrong : Array String) : MetaM Unit := do
  unless wrong.isEmpty do
    throwError "{wrong.size} of {total} {what} are not read back:\n{"\n".intercalate (wrong.toList.take 40)}"

/-! ## Random propositions -/

private abbrev Gen := StateT StdGen MetaM

private def pick (xs : Array α) [Inhabited α] : Gen α := do
  let (i, g) := randNat (← get) 0 (xs.size - 1)
  set g
  return xs[i]!

/-- A proposition about what is in context, at most `depth` connectives deep. -/
private partial def proposition (depth : Nat) : Gen Expr := do
  let shape ← pick (if depth == 0 then #[0] else #[0, 1, 1, 2, 2, 3, 3, 4, 5, 6, 6, 7, 7])
  match shape with
  | 1 => return mkAnd (← proposition (depth - 1)) (← proposition (depth - 1))
  | 2 => return mkOr (← proposition (depth - 1)) (← proposition (depth - 1))
  | 3 => return ← mkArrow (← proposition (depth - 1)) (← proposition (depth - 1))
  | 4 => return mkIff (← proposition (depth - 1)) (← proposition (depth - 1))
  | 5 => return mkNot (← proposition (depth - 1))
  | 6 => about fun x body => mkForallFVars #[x] body
  | 7 => about fun x body => do mkAppM ``Exists #[← mkLambdaFVars #[x] body]
  | _ => simple
where
  objects : Gen (Array LocalDecl) := return (← getLCtx).decls.toArray.filterMap id
  about (make : Expr → Expr → MetaM Expr) : Gen Expr := do
    let types ← (← objects).filterMapM fun d => return if (← isProp d.type) then none else some d.type
    let type ← pick (types.filter fun t => !t.isSort && !t.isForall)
    let name ← pick #[`x, `y, `n, `D]
    let g ← get
    let act : MetaM (Expr × StdGen) := do
      withLocalDeclD name type fun x => do
        let (body, g) ← (proposition (depth - 1)).run g
        return (← make x body, g)
    let (e, g) ← act
    set g
    return e
  simple : Gen Expr := do
    let ofType (p : Expr → Bool) : Gen Expr := do
      return (← pick ((← objects).filter fun d => p d.type)).toExpr
    let set := ofType (·.isAppOf ``Set)
    let number := ofType (·.isConstOf ``Nat)
    let element := ofType fun t => t.isFVar
    match ← pick #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9] with
    | 0 | 1 => ofType (·.isProp)
    | 2 => mkAppM ``Membership.mem #[← set, ← element]
    | 3 => return mkNot (← mkAppM ``Membership.mem #[← set, ← element])
    | 4 => mkAppM ``HasSubset.Subset #[← set, ← set]
    | 5 => mkAppM ``LT.lt #[← number, ← number]
    | 6 => mkAppM ``Dvd.dvd #[← number, ← number]
    | 7 => mkAppM ``Nat.Coprime #[← number, ← number]
    | 8 => mkEq (← number) (← number)
    | _ =>
      let injective ← mkAppM ``Function.Injective #[← ofType (·.isForall)]
      return if ← pick #[true, false] then injective else mkNot injective

set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let types := #[(`P, mkSort .zero), (`Q, mkSort .zero), (`m, mkConst ``Nat), (`k, mkConst ``Nat)]
  withLocalDeclD `α (.sort (.succ .zero)) fun α => do
    let set := mkApp (mkConst ``Set [.zero]) α
    let types := types ++ #[(`A, set), (`B, set), (`a, α), (`f, ← mkArrow α α)]
    withLocalDeclsDND types fun _ => do
      let mut g := mkStdGen 7
      let mut wrong := #[]
      let total := 1500
      for i in [0:total] do
        let (e, g') ← (proposition (1 + i % 4)).run g
        g := g'
        if let some w ← misread? e then wrong := wrong.push w
      report "random propositions" total wrong

/-! ## Lean's own theorems -/

/-- What the theorems below are about: connectives, numbers, and what the library has words for. -/
private def isKnown (st : ConceptState) (c : Name) : Bool :=
  [``And, ``Or, ``Iff, ``Not, ``Exists, ``Eq, ``Ne, ``True, ``False, ``Nat, ``Int, ``GT.gt, ``GE.ge,
    ``HAdd.hAdd, ``HMul.hMul, ``HSub.hSub, ``OfNat.ofNat, ``Nat.succ, ``Nat.gcd, ``HPow.hPow,
    ``HMod.hMod, ``HDiv.hDiv, ``List, ``Membership.mem].contains c || st.byHead.contains c

set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let env ← getEnv
  let st := getConcepts env
  let mut wrong := #[]
  let mut total := 0
  for (name, info) in env.constants.map₁ do
    let .thmInfo info := info | continue
    if name.isInternalDetail || !(`Init).isPrefixOf (env.header.moduleNames[(env.getModuleIdxFor? name).get!.toNat]!) then continue
    let consts := info.type.getUsedConstants
    let isInstanceName (c : Name) := (env.find? c).any (·.type.getForallBody.getAppFn.constName?.any (isClass env))
    unless consts.all fun c => isKnown st c || isInstanceName c do continue
    let type := info.type.instantiateLevelParams info.levelParams (info.levelParams.map fun _ => .succ .zero)
    -- An instance has no name to say, and `have` inside a formula is not mathematics.
    if (type.find? fun | .forallE _ _ _ .instImplicit | .letE .. => true | _ => false).isSome then continue
    total := total + 1
    if let some w ← misread? type then wrong := wrong.push s!"{name}: {w}"
  if total < 500 then throwError "only {total} theorems were tried"
  report "theorems" total wrong

/-! ## What kind of number -/

/-- What Distill says for a proposition, and whether a reader would have to guess. -/
private def guessed (words : String) : TermElabM Bool := do
  let .ok stx := Parser.runParserCategory (← getEnv) `distill_prop words | throwError "cannot read {words}"
  withSomeNumber do
    let read ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabType (← distillPropToTerm stx)
    return introducesSomeNumber (← instantiateMVars read)

run_cmd liftTermElabM do
  for (claim, words) in [
      ("∀ n : Nat, n + 0 = n", "for every natural number n, n + 0 = n"),
      ("∃ n : Nat, n = 5", "there exists a natural number n such that n = 5"),
      ("∀ f : Nat → Nat, ∃ n, f n = f 0 ∧ ∃ m : Nat, m > 3",
        "for every function f from Nat to Nat, there exists a natural number n such that f n = f 0 ∧ ∃ (m : Nat), m > 3"),
      -- `f n` says what `n` is.
      ("∃ f : Nat → Nat, ∀ n, f n = n", "there exists a function f from Nat to Nat such that for every natural number n, f n = n")] do
    let .ok stx := Parser.runParserCategory (← getEnv) `term claim | throwError "cannot parse {claim}"
    let said := (← sayProp (← instantiateMVars (← Term.elabType stx))).source
    unless said == words do throwError "{claim} is said as\n{said}"
    if ← guessed said then throwError "a reader has to guess: {said}"
  -- The check itself finds something.
  unless ← guessed "for every n, n + 0 = n" do throwError "'for every n, n + 0 = n' does not say what n is"

end Distill.Tests.SayAndRead
