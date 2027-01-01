import Distill.Core.WholeNumbers
import Lean.Elab.Tactic.Omega

/-!
# What is not 0

Nobody can divide by 0, so a reader has to know that a divisor is not 0. Homework gives a reason for that, or the divisor has one itself: `n + 1` for a
natural number `n`, `x ^ 2 + 1` for a rational number `x`.

A divisor with one letter is taken apart into its zeros: `x ^ 2 - 1` is not 0 if `x` is neither 1 nor -1. That is what an author knows about `x`. It is
also what makes this fast, since the prover for everything else (`grind`) is only asked about what is left.

This does not have to find every reason. If it finds none, the author is asked.
-/

namespace Distill.Informalize

open Lean Meta Distill.Core

/-- What cannot be found out counts as not known, also if it takes too long or goes too deep. -/
private def orFalse (find : MetaM Bool) : MetaM Bool := tryCatchRuntimeEx find fun _ => return false

/-- Whether `claim` follows from what is known here, by the arithmetic of whole numbers. -/
def followsForWhole (claim : Expr) : MetaM Bool := withoutModifyingState <| orFalse do
  let goal ← mkFreshExprMVar claim
  -- "n is even" says that there is a `k`.
  let mut opened := goal.mvarId!
  for d in ← getLCtx do
    if d.isImplementationDetail || !(← isProp d.type) then continue
    let some type ← unfolded? (← instantiateMVars d.type).cleanupAnnotations.headBeta | continue
    opened := (← (← opened.assert d.userName type d.toExpr).intro1P).2
  for part in ← openAll 8 opened do
    let some left ← part.falseOrByContra | continue
    left.withContext do Lean.Elab.Tactic.Omega.omega (← getLocalHyps).toList left
  return true
where
  unfolded? (type : Expr) : MetaM (Option Expr) := do
    if type.isAppOf ``Exists || type.isAppOf ``And then return some type
    let some e ← delta? type | return none
    let e := e.headBeta
    return if e.isAppOf ``Exists || e.isAppOf ``And then some e else none
  openAll (n : Nat) (g : MVarId) : MetaM (List MVarId) := do
    let n + 1 := n | return [g]
    let found ← g.withContext do (← getLCtx).findDeclM? fun d => do
      if d.isImplementationDetail then return none
      let type ← instantiateMVars d.type
      return if type.isAppOf ``Exists || type.isAppOf ``And then some d.fvarId else none
    let some x := found | return [g]
    let goals ← g.cases x
    return (← goals.toList.mapM fun s => openAll n s.mvarId).flatten

/-- Whether `claim` about fractions follows from what is known here -/
private def followsForFractions (claim : Expr) : MetaM Bool := withoutModifyingState do
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← instantiateMVars d.type) == claim then return true
  orFalse do
    let goal ← mkFreshExprMVar claim
    let left ← withTheReader Core.Context ({ · with maxHeartbeats := 20000 * 1000 }) <| withCurrHeartbeats <|
      (Lean.Elab.Tactic.run goal.mvarId! (do Lean.Elab.Tactic.evalTactic (← `(tactic| grind)))).run'
    return left.isEmpty

/-- `n` in `(n : ℚ)`, and everything else as it is -/
private partial def withoutCast (e : Expr) : Expr :=
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``Nat.cast, #[_, _, a]) | (``Int.cast, #[_, _, a]) | (``NatCast.natCast, #[_, _, a]) | (``IntCast.intCast, #[_, _, a]) => withoutCast a
  | _ => e

/-- A polynomial of degree 2 or less in one object: `a + b * x + c * x ^ 2`. Without an object, it is a number. -/
private structure Quadratic where
  x? : Option Expr := none
  a : Rat := 0
  b : Rat := 0
  c : Rat := 0

private def Quadratic.join (p q : Quadratic) : Option (Option Expr) := match p.x?, q.x? with
  | some x, some y => if x == y then some (some x) else none
  | x?, y? => some (x? <|> y?)

private partial def quadratic? (e : Expr) : Option Quadratic := do
  let e := withoutCast e
  if isCalculation e then return { a := (← worth? e).lean }
  let itself : Quadratic := { x? := some e, b := 1 }
  let times (p q : Quadratic) : Option Quadratic := do
    let x? ← p.join q
    guard (p.b * q.c + p.c * q.b == 0 && p.c * q.c == 0)
    return { x?, a := p.a * q.a, b := p.a * q.b + p.b * q.a, c := p.a * q.c + p.b * q.b + p.c * q.a }
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, p, q]) => do
    let (p, q) := (← quadratic? p, ← quadratic? q)
    return { x? := ← p.join q, a := p.a + q.a, b := p.b + q.b, c := p.c + q.c }
  | (``HSub.hSub, #[t, _, _, _, p, q]) => do
    -- What is taken from a natural number can be too much.
    if numberKind? t == some .natural then return itself
    let (p, q) := (← quadratic? p, ← quadratic? q)
    return { x? := ← p.join q, a := p.a - q.a, b := p.b - q.b, c := p.c - q.c }
  | (``Neg.neg, #[_, _, p]) => do let p ← quadratic? p; return { p with a := -p.a, b := -p.b, c := -p.c }
  | (``HMul.hMul, #[_, _, _, _, p, q]) => do times (← quadratic? p) (← quadratic? q)
  | (``HPow.hPow, #[_, _, _, _, p, n]) => match n.nat? with
    | some 1 => quadratic? p
    | some 2 => do let p ← quadratic? p; times p p
    | _ => return itself
  | _ => return itself

/-- The square root of a rational number, if that is one. -/
private def root? (q : Rat) : Option Rat := do
  guard (0 ≤ q)
  let (n, d) := (rootOf q.num.toNat, rootOf q.den)
  guard (n * n == q.num.toNat && d * d == q.den)
  return mkRat n d
where
  rootOf (n : Nat) : Nat := Id.run do
    -- By Newton's method, from above
    let mut x := 2 ^ (n.log2 / 2 + 1)
    for _ in [0:n.log2 + 2] do
      let y := (x + n / x) / 2
      if y ≥ x then return x
      x := y
    return x

private def isRational (type : Expr) : Bool := [``Nat, ``Int, ``Rat].any type.isConstOf

/-- The values of its object for which the polynomial is 0, unless they are not known. -/
private def Quadratic.zeros? (p : Quadratic) (type : Expr) : Option (List Rat) := do
  if p.c == 0 then
    if p.b == 0 then return ← if p.a == 0 then none else some []
    return [-p.a / p.b]
  let d := p.b * p.b - 4 * p.a * p.c
  if d < 0 then
    -- For a complex number there are two.
    guard (isRational type || type.isConstOf `Real)
    return []
  match root? d with
  | some r => return [(-p.b + r) / (2 * p.c), (-p.b - r) / (2 * p.c)].eraseDups
  | none => if isRational type then some [] else none

private def typeOf (x : Expr) : MetaM Expr := do whnfR (← instantiateMVars (← inferType x))

/-- Whether `x` is known to be another number than `q`. -/
private def isNot (x : Expr) (q : Rat) : MetaM Bool := do
  let type ← typeOf x
  let some kind := numberKind? type | return false
  if kind != .fractions && q.den != 1 || kind == .natural && q < 0 then return true
  let number (n : Nat) : MetaM Expr := mkAppOptM ``OfNat.ofNat #[type, mkRawNatLit n, none]
  let mut value ← number q.num.natAbs
  if q.den != 1 then value ← mkAppM ``HDiv.hDiv #[value, ← number q.den]
  if q < 0 then value ← mkAppM ``Neg.neg #[value]
  let claim ← mkAppM ``Ne #[x, value]
  if kind != .fractions then if ← followsForWhole claim then return true
  followsForFractions claim

/-- What is added in `e`, if none of it can be negative, and the number among it. A square is there without its exponent. -/
private partial def notNegative? (e : Expr) : MetaM (Option (Array Expr × Nat)) := do
  let e := withoutCast e
  if isCalculation e then return match worth? e with
    | some w => if 0 ≤ w.lean then some (#[], w.lean.num.toNat) else none
    | none => none
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
    let some (xs, m) ← notNegative? a | return none
    let some (ys, n) ← notNegative? b | return none
    return some (xs ++ ys, m + n)
  | (``HPow.hPow, #[t, _, _, _, a, n]) =>
    if n.nat?.any (fun n => n != 0 && n % 2 == 0) && !t.isConstOf `Complex then return some (#[withoutCast a], 0)
  | (``HMul.hMul, #[t, _, _, _, a, b]) => if a == b && !t.isConstOf `Complex then return some (#[withoutCast a], 0)
  | _ => pure ()
  return if (← typeOf e).isConstOf ``Nat then some (#[e], 0) else none

/-- What is said here to be at least, or more than, some number: `x`, the number, and whether it is more. Only what is written like that counts. -/
private partial def bounds : MetaM (Array (Expr × Rat × Bool)) := do
  let facts ← (← getLCtx).foldlM (init := #[]) fun all d => do
    if d.isImplementationDetail then return all else return partsOf (← instantiateMVars d.type) all
  return facts.filterMap fun p =>
    let bound (small large : Expr) (isMore : Bool) := if isCalculation small then (worth? small).map fun w => (withoutCast large, w.lean, isMore) else none
    match p.getAppFnArgs with
    | (``LT.lt, #[_, _, a, b]) | (``GT.gt, #[_, _, b, a]) => bound a b true
    | (``LE.le, #[_, _, a, b]) | (``GE.ge, #[_, _, b, a]) => bound a b false
    | _ => none
where
  partsOf (p : Expr) (all : Array Expr) : Array Expr := match p.consumeMData.and? with
    | some (a, b) => partsOf b (partsOf a all)
    | none => all.push p.consumeMData

/-- Whether `e` is positive, `some false` if it is only known not to be negative, as `x + y + 1` is with `x > 0` and `y > 0`. Nothing is proved for
this, so it is fast, and it settles most of what is divided by. -/
private partial def isPositive? (known : Array (Expr × Rat × Bool)) (e : Expr) : MetaM (Option Bool) := do
  let e := withoutCast e
  if isCalculation e then return (worth? e).bind fun w => if w.lean < 0 then none else some (w.lean != 0)
  let itself : MetaM (Option Bool) := do
    let mine := known.filter fun (x, q, _) => x == e && 0 ≤ q
    if mine.isEmpty then return if (← typeOf e).isConstOf ``Nat then some false else none
    return some (mine.any fun (_, q, isMore) => isMore || q != 0)
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
    if let some p ← isPositive? known a then if let some q ← isPositive? known b then return some (p || q)
    itself
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
    if let some p ← isPositive? known a then if let some q ← isPositive? known b then return some (p && q)
    itself
  | (``HDiv.hDiv, #[t, _, _, _, a, b]) =>
    if numberKind? t == some .fractions then if let some p ← isPositive? known a then if let some true ← isPositive? known b then return some p
    itself
  | (``Inv.inv, #[t, _, a]) => if numberKind? t == some .fractions then isPositive? known a else itself
  | (``HPow.hPow, #[_, _, _, _, a, _]) =>
    if let some true ← isPositive? known a then return some true
    itself
  | _ => itself

/-- Whether `e` is known not to be 0. -/
partial def isNotZero (e : Expr) : MetaM Bool := do
  let e := withoutCast e
  if isCalculation e then if let some w := worth? e then return w.lean != 0
  if let some true ← isPositive? (← bounds) e then return true
  match e.getAppFnArgs with
  | (``HMul.hMul, #[_, _, _, _, a, b]) => if (← isNotZero a) && (← isNotZero b) then return true
  | (``HDiv.hDiv, #[t, _, _, _, a, b]) =>
    -- Among whole numbers, `1 / 2` is 0.
    if numberKind? t == some .fractions then if (← isNotZero a) && (← isNotZero b) then return true
  | (``HPow.hPow, #[_, _, _, _, a, _]) | (``Neg.neg, #[_, _, a]) | (``Inv.inv, #[_, _, a]) => if ← isNotZero a then return true
  | _ => pure ()
  if let some p := quadratic? e then if let some x := p.x? then if x != e then
    if let some zeros := p.zeros? (← typeOf x) then if ← zeros.allM (isNot x ·) then return true
  -- `x ^ 2 + y ^ 2` is only 0 if both are.
  if let some (parts, n) ← notNegative? e then
    if n > 0 then return true
    if parts.size > 1 then
      let isZero (x : Expr) : MetaM Expr := do mkEq x (← mkAppOptM ``OfNat.ofNat #[← typeOf x, mkRawNatLit 0, none])
      if ← followsForFractions (mkNot (mkAndN (← parts.toList.mapM isZero))) then return true
  isNot e 0

end Distill.Informalize
