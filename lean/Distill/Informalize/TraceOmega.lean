import Distill.Informalize.Trace

/-!
# What `omega` did

`omega` turns the facts into bounds on sums such as `x - 2 * y`, combines them, and stops at bounds
that no number can have. Its proof contains every bound that it used, so those are the trace:

    Suppose that 4 ≤ x. Because x < y and 4 ≤ x, 5 ≤ y. Because 5 ≤ y and y < 3, a contradiction.
-/

namespace Distill.Informalize

open Lean Meta Distill.Core

/-- `lower ≤ ∑ cᵢ * atomᵢ ≤ upper`, which omega writes as `Constraint.sat'`. -/
private structure Bounds where
  lower? : Option Int
  upper? : Option Int
  terms : Array (Int × Expr)

private def int (e : Expr) : MetaM Int := do
  match (← whnf e).getAppFnArgs with
  | (``Int.ofNat, #[n]) => return (← nat n)
  | (``Int.negSucc, #[n]) => return -(← nat n) - 1
  | _ => throwError "not a number"
where nat (n : Expr) : MetaM Int := do
  let some n := (← whnf (← instantiateMVars n)).rawNatLit? | throwError "not a number"
  return n

private partial def list (e : Expr) : MetaM (List Expr) := do
  match (← whnf e).getAppFnArgs with
  | (``List.nil, _) => return []
  | (``List.cons, #[_, a, as]) => return a :: (← list as)
  | _ => throwError "not a list"

/-- What a proof of `Constraint.sat' c coeffs atoms = true` says. -/
private def boundsOf? (proof : Expr) : MetaM (Option (Array Expr)) := do
  let some (_, bounds, _) := (← instantiateMVars (← inferType proof)).eq? | return none
  return if bounds.isAppOfArity ``Omega.Constraint.sat' 3 then some bounds.getAppArgs else none

private def bounds (proof : Expr) : MetaM Bounds := do
  let some #[c, coeffs, atoms] := ← boundsOf? proof | throwError "not a bound"
  let c ← whnf c
  let bound (e : Expr) : MetaM (Option Int) := do
    let e ← whnf e
    if e.isAppOfArity ``some 2 then some <$> int e.appArg! else return none
  let (``Omega.Constraint.mk, #[lower, upper]) := c.getAppFnArgs | throwError "not a bound"
  let atoms := atoms.consumeMData
  let atoms ← list (if atoms.isAppOf ``Omega.Coeffs.ofList then atoms.appArg! else atoms)
  let coeffs ← (← list coeffs).mapM int
  return { lower? := ← bound lower, upper? := ← bound upper
           terms := ((coeffs.zip atoms).filter (·.1 != 0)).toArray }

/-- The natural number that `e : Int` stands for, if it can be written without `↑`. -/
private partial def natural? (e : Expr) : Option Expr := do
  match e.getAppFnArgs with
  | (``Nat.cast, #[_, _, n]) => return n
  | (``OfNat.ofNat, #[_, n, _]) => return mkNatLit (← n.rawNatLit?)
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) => return mkNatDiv (← natural? a) (← natural? b)
  | (``HMod.hMod, #[_, _, _, _, a, b]) => return mkNatMod (← natural? a) (← natural? b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => return mkNatMul (← natural? a) (← natural? b)
  | _ => none
where
  binary (op inst raw : Name) (a b : Expr) : Expr :=
    let nat := mkConst ``Nat
    mkApp6 (mkConst op [0, 0, 0]) nat nat nat (mkApp2 (mkConst inst [0]) nat (mkConst raw)) a b |>.headBeta
  mkNatDiv := binary ``HDiv.hDiv ``instHDiv ``Nat.instDiv
  mkNatMod := binary ``HMod.hMod ``instHMod ``Nat.instMod
  mkNatMul (a b : Expr) := Lean.mkNatMul a b

/-- The bounds in words of the original numbers. Everything is added to the side where it is
positive, which is also right for natural numbers. -/
private def Bounds.statements (b : Bounds) : MetaM (Array Expr) := do
  let naturals := b.terms.filterMap fun (c, atom) => return (c, ← natural? atom)
  let isNat := naturals.size == b.terms.size
  let terms := if isNat then naturals else b.terms
  let number (n : Nat) : Expr := if isNat then mkNatLit n else mkIntLit n
  let sum (constant : Int) (side : Array (Int × Expr)) : MetaM Expr := do
    let mut parts ← side.mapM fun (c, atom) =>
      if c == 1 then pure atom else mkAppM ``HMul.hMul #[number c.toNat, atom]
    if constant > 0 || parts.isEmpty then parts := parts.push (number constant.toNat)
    let some first := parts[0]? | throwError "unreachable"
    parts.foldlM (init := first) (start := 1) fun a b => mkAppM ``HAdd.hAdd #[a, b]
  let positive := terms.filter (·.1 > 0)
  let negative := (terms.filter (·.1 < 0)).map fun (c, atom) => (-c, atom)
  let low (n : Int) := return (← sum n negative, ← sum (-n) positive)
  let mut out := #[]
  if b.lower?.isSome && b.lower? == b.upper? then
    let (l, r) ← low (b.lower?.getD 0)
    return #[← mkEq r l]
  if let some n := b.lower? then
    -- A natural number is never negative.
    if !(isNat && negative.isEmpty && n ≤ 0) then
      let (l, r) ← low n
      out := out.push (← mkLE l r)
  if let some n := b.upper? then
    let (l, r) := (← sum (-n) positive, ← sum n negative)
    out := out.push (← mkLE l r)
  return out

/-- Say how the bounds that `proof` shows come about. Returns what a later step can cite for them:
the facts that they restate, or the bounds themselves. A proof by `omega` uses a bound again and again, and it is explained once: `known` are those that were. -/
private partial def explain (known : IO.Ref (Std.HashMap Expr (Array Expr))) (proof : Expr) : TraceM (Array Expr) := do
  if let some facts := (← known.get)[proof]? then return facts
  let facts ← look
  known.modify (·.insert proof facts)
  return facts
where look : TraceM (Array Expr) := do
  let parts ← proof.getAppArgs.filterM fun arg => return (← isProof arg) && (← boundsOf? arg).isSome
  if let #[part] := parts then return ← explain known part
  if parts.isEmpty then
    -- All of them stand in it somewhere. To ask which of its parts says what, as of a proof that is read, takes far longer than `omega` did.
    let facts ← (collectFVars {} (← instantiateMVars proof)).fvarIds.map Expr.fvar |>.filterM fun e => isProof e
    if !facts.isEmpty then return ← facts.mapM fun h => do withoutNot (← inferType h)
    return ← (← bounds proof).statements
  let facts ← parts.flatMapM (explain known)
  let facts := facts.toList.eraseDups.toArray
  let claims ← (← bounds proof).statements
  let news := claims.filter (!facts.contains ·)
  if !news.isEmpty then
    let move := .claim (← news.mapM (Formula.of ·)) (← facts.mapM (Formula.of ·)) {} .plain
      (closes := false)
    let said ← (← get).anyM fun
      | .claim old .. => return old.map (·.expr) == news
      | _ => return false
    if !said then note move
  return claims

@[distill_trace Lean.Parser.Tactic.omega]
def traceOmega : TraceFn := fun { proof, .. } => do
  let contradiction (proof : Expr) : TraceM Bool := do
    let (``Omega.Constraint.not_sat'_of_isImpossible, args) := proof.getAppFnArgs | return false
    let some impossible := args.back? | return false
    -- The last bounds say something like 5 ≤ 2. What they come from says more.
    let before := (← get).size
    let facts ← explain (← IO.mkRef {}) impossible
    let last? := (← get)[before:].toArray.back?
    let facts ← match last? with
      | some (.claim _ facts ..) => do modify (·.pop); pure facts
      | _ => facts.mapM (Formula.of ·)
    note <| .contradiction facts {}
    return true
  return (← (readContradictions contradiction proof).run #[]).2

end Distill.Informalize
