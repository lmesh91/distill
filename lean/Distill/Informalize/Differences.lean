import Distill.Core.WholeNumbers
import Lean.Elab.Tactic.Omega

/-!
# Differences and quotients that are what a reader expects

`n - (n + 1) = 0` is a theorem about natural numbers in Lean, and so is `1 / 2 + 1 / 2 ≠ 1`. A reader takes `-` and `/` for what they are
among all numbers. Both agree if nothing is taken from something smaller, and if a quotient has no rest. So that is what has to be known:
from the facts that are there, or since it is always so, as in `2 ^ n - 1` and `n * (n + 1) / 2`.

Nothing can be divided by 0 for a reader, whatever kind of numbers these are, and for Lean `x / 0 = 0`. So the divisor has to be known not to be 0.

This looks for reasons and does not have to find all of them. If there is none, the author is asked.
-/

namespace Distill.Informalize

open Lean Meta Distill.Core

/-- Numbers without a sign, with what they are at least. `4 ^ n` is at least 1. -/
private partial def atLeast (e : Expr) : MetaM Nat := do
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) => return n.rawNatLit?.getD 0
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return (← atLeast a) + (← atLeast b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => return (← atLeast a) * (← atLeast b)
  | (``HPow.hPow, #[_, _, _, _, a, n]) => do
    let (a, n) := (← atLeast a, ← atLeast n)
    -- `0 ^ 0 = 1`, and `0 ^ 1 = 0`
    return if a == 0 then 0 else if n > 100 then 1 else a ^ n
  | (``Nat.succ, #[n]) => return (← atLeast n) + 1
  | _ => return if e.isRawNatLit then e.rawNatLit?.getD 0 else 0

/-- What is added, multiplied and raised to powers in `e` -/
private partial def variablesOf (e : Expr) (found : Array Expr := #[]) : Array Expr :=
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) => if n.isRawNatLit then found else add e found
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``HMul.hMul, #[_, _, _, _, a, b]) => variablesOf b (variablesOf a found)
  | (``HPow.hPow, #[_, _, _, _, a, n]) => if n.nat?.isSome then variablesOf a found else add e found
  | (``Nat.succ, #[a]) | (``Neg.neg, #[_, _, a]) => variablesOf a found
  | (``HSub.hSub, #[t, _, _, _, a, b]) => if t.isConstOf ``Int then variablesOf b (variablesOf a found) else add e found
  | _ => if e.isRawNatLit then found else add e found
where add (e : Expr) (found : Array Expr) : Array Expr := if found.contains e then found else found.push e

/-- `e` modulo `m` if its variables have these values. -/
private partial def remainder (m : Nat) (values : Expr → Nat) (e : Expr) : Nat :=
  let e := e.consumeMData
  let go := remainder m values
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) => if let some n := n.rawNatLit? then n % m else values e % m
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => (go a + go b) % m
  | (``HMul.hMul, #[_, _, _, _, a, b]) => (go a * go b) % m
  | (``HPow.hPow, #[_, _, _, _, a, n]) => match n.nat? with
    | some n => if n ≤ 1000 then go a ^ n % m else values e % m
    | none => values e % m
  | (``Nat.succ, #[a]) => (go a + 1) % m
  | (``Neg.neg, #[_, _, a]) => (m - go a) % m
  | (``HSub.hSub, #[t, _, _, _, a, b]) => if t.isConstOf ``Int then (go a + (m - go b)) % m else values e % m
  | _ => if let some n := e.rawNatLit? then n % m else values e % m

/-- `m` divides `e` whatever its variables are: `n * (n + 1)` and 2. That is so if it is so for every remainder. -/
private def alwaysDivides (m : Nat) (e : Expr) : Bool := Id.run do
  let xs := variablesOf e
  if m == 0 || m ^ xs.size > 20000 then return false
  for i in [0:m ^ xs.size] do
    let value (x : Expr) : Nat := (xs.idxOf? x).elim 0 fun k => i / m ^ k % m
    if remainder m value e != 0 then return false
  return true

/-- Whether `claim` follows from what is known here, by the arithmetic of whole numbers. -/
private def follows (claim : Expr) : MetaM Bool := withoutModifyingState do
  try
    let goal ← mkFreshExprMVar claim
    -- "n is even" says that there is a `k`.
    let mut opened := goal.mvarId!
    for d in ← getLCtx do
      if d.isImplementationDetail || !(← isProp d.type) then continue
      let some type ← unfolded? (← instantiateMVars d.type) | continue
      opened := (← (← opened.assert d.userName type d.toExpr).intro1P).2
    for part in ← openAll 8 opened do
      let some left ← part.falseOrByContra | continue
      left.withContext do Lean.Elab.Tactic.Omega.omega (← getLocalHyps).toList left
    return true
  catch _ => return false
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
  try
    let goal ← mkFreshExprMVar claim
    let left ← withTheReader Core.Context ({ · with maxHeartbeats := 20000 * 1000 }) <| withCurrHeartbeats <|
      (Lean.Elab.Tactic.run goal.mvarId! (do Lean.Elab.Tactic.evalTactic (← `(tactic| grind)))).run'
    return left.isEmpty
  catch _ => return false

/-- Whether `e` is known not to be 0. -/
private partial def isNotZero (e : Expr) : MetaM Bool := do
  let e := e.consumeMData
  if isCalculation e then return (worth? e).any (·.lean != 0)
  match e.getAppFnArgs with
  | (``HMul.hMul, #[_, _, _, _, a, b]) | (``HDiv.hDiv, #[_, _, _, _, a, b]) => if (← isNotZero a) && (← isNotZero b) then return true
  | (``HPow.hPow, #[_, _, _, _, a, _]) | (``Neg.neg, #[_, _, a]) | (``Inv.inv, #[_, _, a]) => if ← isNotZero a then return true
  | (``Nat.cast, #[_, _, a]) | (``Int.cast, #[_, _, a]) | (``NatCast.natCast, #[_, _, a]) | (``IntCast.intCast, #[_, _, a]) =>
    if ← isNotZero a then return true
  | _ => pure ()
  let type ← inferType e
  let zero ← mkAppOptM ``OfNat.ofNat #[type, mkRawNatLit 0, none]
  let claim ← mkAppM ``Ne #[e, zero]
  if numberKind? type == some .fractions then followsForFractions claim else follows claim

/-- Why a formula may be something else than a reader expects -/
inductive Surprise where
  /-- A difference of natural numbers is never negative. -/
  | difference
  /-- A quotient of whole numbers is rounded. -/
  | rounded
  /-- What it is divided by can be 0. -/
  | byZero
  deriving BEq, Inhabited

/-- A difference or a quotient that has variables, and is not known to be what a reader expects. -/
def surprise? (e : Expr) : MetaM (Option Surprise) := do
  if isCalculation e then return none
  match e.getAppFnArgs with
  | (``HSub.hSub, #[t, _, t', _, a, b]) =>
    unless t == t' && numberKind? t == some .natural do return none
    if a == b then return none
    if let some n := b.nat? then if n ≤ (← atLeast a) then return none
    return if ← follows (← mkAppM ``LE.le #[b, a]) then none else some .difference
  | (``HDiv.hDiv, #[t, _, t', _, a, b]) =>
    let some kind := if t == t' then numberKind? t else none | return none
    if kind != .fractions then
      if let some m := b.nat? <|> (b.int?.map (·.natAbs)) then if alwaysDivides m a then return none
      unless ← follows (← mkAppM ``Dvd.dvd #[b, a]) do return some .rounded
    return if ← isNotZero b then none else some .byZero
  | (``HMod.hMod, #[t, _, t', _, _, b]) => if t == t' && (numberKind? t).isSome && !(← isNotZero b) then return some .byZero else return none
  | (``Inv.inv, #[t, _, b]) => if (numberKind? t).isSome && !(← isNotZero b) then return some .byZero else return none
  | _ => return none

def isUnexpected (e : Expr) : MetaM Bool := return (← surprise? e).isSome

/-- One of them, as it is written. -/
structure Unexpected where
  why : Surprise
  whole : String
  left : String
  right : String
  deriving BEq, Inhabited

/-- What the author has to know. -/
def Unexpected.warning (u : Unexpected) : String :=
  let right := if u.right.contains ' ' then s!"({u.right})" else u.right
  match u.why with
  | .byZero => if u.right == "0" then "this divides by 0. Lean has a value for that, and a reader has none." else
    s!"for a reader, '{u.whole}' is nothing if '{u.right}' is 0, and Lean has a value for it then. Say before it that '{u.right} ≠ 0'."
  | .rounded => s!"'{u.whole}' is rounded down here if '{u.right}' does not divide '{u.left}', since these are whole numbers. Say before it why it does, or \
      write '({u.left} : Rat) / {right}' for the fraction."
  | .difference => s!"'{u.whole}' is 0 here if '{u.right}' is greater than '{u.left}', since no natural number is negative. Say before it that \
      '{u.right} ≤ {u.left}', or write '({u.left} : Int) - {right}' for the integer."

/-- What is unexpected in `e`, where each part is known with what the claim itself says before it: in "if n ≥ 1, then n - 1 < n", the
difference is one. -/
partial def unexpectedIn (e : Expr) : MetaM (Array Unexpected) := do
  let e := e.consumeMData
  match e with
  | .forallE x t b i =>
    let first ← unexpectedIn t
    return first ++ (← withLocalDecl x i t fun a => unexpectedIn (b.instantiate1 a))
  | .lam x t b i => withLocalDecl x i t fun a => unexpectedIn (b.instantiate1 a)
  | .letE x t v b _ => return (← unexpectedIn v) ++ (← withLetDecl x t v fun a => unexpectedIn (b.instantiate1 a))
  | .app .. =>
    if e.isAppOfArity ``And 2 then return ← ofParts (partsOf e) #[]
    let args := e.getAppArgs
    let print (e : Expr) : MetaM String := return (← ppExpr e).pretty 1000 |>.replace "↑" ""
    let here ← match ← surprise? e with
      | some why => pure #[{ why, whole := ← print e, left := ← print (args[4]?.getD args.back!), right := ← print args.back! }]
      | none => pure #[]
    return here ++ (← args.flatMapM fun a => do if (← isClass? (← inferType a)).isSome then return #[] else unexpectedIn a)
  | _ => return #[]
where
  partsOf (e : Expr) : List Expr := match e.consumeMData.and? with
    | some (p, q) => partsOf p ++ partsOf q
    | none => [e]
  /-- What a sentence says at once is known at once. But a part only says something about the others if a reader understands it by itself, or from
  parts that he understands: "a - b + b = a and b + (a - b) = a" would be two reasons for each other. -/
  ofParts (left : List Expr) (known : Array Expr) : MetaM (Array Unexpected) := do
    if left.isEmpty then return #[]
    let found ← withFacts known.toList <| left.mapM fun p => return (p, ← unexpectedIn p)
    let (clear, unclear) := found.partition (·.2.isEmpty)
    if clear.isEmpty then return (unclear.flatMap (·.2.toList)).toArray
    ofParts (unclear.map (·.1)) (known ++ (clear.map (·.1)).toArray)
  withFacts {α : Type} (facts : List Expr) (act : MetaM α) : MetaM α := match facts with
    | [] => act
    | p :: rest => withLocalDeclD `h p fun _ => withFacts rest act

end Distill.Informalize
