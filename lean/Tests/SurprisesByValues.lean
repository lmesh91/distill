import Distill

/-!
# What Distill does not ask about is as a reader expects

Distill asks the author about a difference that can be negative, a quotient that can be rounded, and a divisor that can be 0. The reasons for not
asking are found by programs (`Differences.lean`, `NotZero.lean`), and nothing proves that these are right. So this makes formulas and assumptions by
chance, and where Distill does not ask, it calculates the formula for many values that fit the assumptions. A reader has to find the same as Lean each time.
-/

namespace Distill.Tests.SurprisesByValues

open Lean Meta Elab Command Distill.Core Distill.Informalize

abbrev Gen := StateT StdGen MetaM

def pick (n : Nat) : Gen Nat := modifyGet fun g => let (k, g) := randNat g 0 (n - 1); (k, g)
def oneOf {α : Type} [Inhabited α] (xs : List α) : Gen α := return xs[← pick xs.length]!

def nat : Expr := mkConst ``Nat
def int : Expr := mkConst ``Int
def rat : Expr := mkConst ``Rat

def numeral (type : Expr) (n : Nat) : MetaM Expr := mkAppOptM ``OfNat.ofNat #[type, mkRawNatLit n, none]

def number (type : Expr) (q : Rat) : MetaM Expr := do
  let mut e ← numeral type q.num.natAbs
  if q.den != 1 then e ← mkAppM ``HDiv.hDiv #[e, ← numeral type q.den]
  if q < 0 then mkAppM ``Neg.neg #[e] else return e

def castTo (type e : Expr) : MetaM Expr := do
  let own ← inferType e
  if own == type then return e
  if own == nat then mkAppOptM ``Nat.cast #[type, none, e] else mkAppOptM ``Int.cast #[type, none, e]

/-- A formula of this type with these variables -/
partial def formula (vars : Array Expr) (type : Expr) (depth : Nat) : Gen Expr := do
  if depth == 0 || (← pick 5) == 0 then
    let fitting ← vars.filterM fun x => return (← inferType x) == type || type == rat || (type == int && (← inferType x) == nat)
    if fitting.isEmpty || (← pick 3) == 0 then return ← numeral type (← pick 5)
    return ← castTo type (← oneOf fitting.toList)
  let part := formula vars type (depth - 1)
  match ← pick 13 with
  | 0 | 1 => mkAppM ``HAdd.hAdd #[← part, ← part]
  | 2 | 3 => mkAppM ``HMul.hMul #[← part, ← part]
  | 4 | 5 => mkAppM ``HSub.hSub #[← part, ← part]
  | 6 => mkAppM ``HPow.hPow #[← part, ← numeral nat (← oneOf [0, 1, 2, 2, 2, 3, 4, 1001])]
  | 7 | 8 | 9 => mkAppM ``HDiv.hDiv #[← part, ← part]
  | 10 => if type == nat then part else mkAppM ``Neg.neg #[← part]
  | 11 => if type == rat then mkAppM ``Inv.inv #[← part] else mkAppM ``HMod.hMod #[← part, ← part]
  | _ =>
    if type == rat then
      if (← pick 3) == 0 then return ← castTo rat (← formula vars (← oneOf [nat, int]) (depth - 1))
      mkAppM ``HPow.hPow #[← part, ← number int (← oneOf [(-2 : Rat), -1, 1, 2])]
    else mkAppM ``HDiv.hDiv #[← part, ← numeral type (← oneOf [2, 2, 3, 6])]

/-- An assumption about a variable, and whether a value fits it -/
def assumption (x : Expr) : Gen (Option (Expr × (Rat → Bool))) := do
  let type ← inferType x
  let c : Rat ← oneOf (if type == nat then [0, 0, 1, 2, 3] else [-2, -1, 0, 0, 1, 2])
  let e ← number type c
  match ← pick 7 with
  | 0 | 1 => return some (← mkAppM ``GT.gt #[x, e], (c < ·))
  | 2 => return some (← mkAppM ``GE.ge #[x, e], (c ≤ ·))
  | 3 => return some (← mkAppM ``LT.lt #[x, e], (· < c))
  | 4 | 5 => return some (← mkAppM ``Ne #[x, e], (· != c))
  | _ => return none

def valuesOf (type : Expr) : List Rat :=
  if type == nat then (List.range 7).map fun (n : Nat) => (n : Rat)
  else if type == int then (List.range 11).map fun (n : Nat) => (n : Rat) - 5
  else [-3, -2, -3/2, -1, -1/2, -1/3, 0, 1/3, 1/2, 1, 3/2, 2, 3]

partial def withFacts {α : Type} (facts : List Expr) (act : MetaM α) : MetaM α := match facts with
  | [] => act
  | p :: rest => withLocalDeclD `h p fun _ => withFacts rest act

/-- What remains of a negative number is not the same for everybody. Lean's way is a usual one, so nobody is asked about it. -/
def hasNegativeRemainder (e : Expr) : Bool := (e.find? fun e => e.isAppOf ``HMod.hMod && isCalculation e &&
  !(worth? e).any (·.isAsRead) && (divisor? e).any fun b => (worth? b).any (·.lean != 0)).isSome

/-- What is wrong with one formula, and whether it was one that Distill does not ask about although it could -/
def checkOne (seed : Nat) : MetaM (Option String × Bool) := do
  let types := [nat, int, rat]
  let g := mkStdGen seed
  let (i, g) := randNat g 0 2
  let (j, g) := randNat g 0 2
  withLocalDeclD `x types[i]! fun x => withLocalDeclD `y types[j]! fun y => do
    let ((e, facts), _) ← (do
      let e ← formula #[x, y] (← oneOf [nat, int, rat, rat]) 3
      return (e, #[← assumption x, ← assumption y]) : Gen _).run g
    let given := facts.toList.filterMap (·.map (·.1))
    let canBeAsked := (e.find? fun e => (divisor? e).isSome || e.isAppOf ``HSub.hSub).isSome
    unless canBeAsked do return (none, false)
    let isAsked ← withFacts given do return (rounded? e).isSome || !(← unexpectedIn e).isEmpty
    if isAsked then return (none, false)
    let fits (k : Nat) (q : Rat) := (facts[k]!).all (·.2 q)
    for a in valuesOf types[i]! do
      for b in valuesOf types[j]! do
        unless fits 0 a && fits 1 b do continue
        let found := e.replaceFVars #[x, y] #[← number types[i]! a, ← number types[j]! b]
        if (worth? found).any (!·.isAsRead) && !hasNegativeRemainder found then
          return (some s!"nobody is asked about {← ppExpr e} with {← given.mapM ppExpr}, which is something else for x = {a} and y = {b}", true)
    return (none, true)

set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let mut wrong := #[]
  let mut silent := 0
  for seed in [0:1500] do
    let (problem?, isSilent) ← withCurrHeartbeats <| checkOne (seed * 7919 + 1)
    if let some problem := problem? then wrong := wrong.push problem
    if isSilent then silent := silent + 1
  unless wrong.isEmpty do throwError ("\n".intercalate (wrong.toList.take 12))
  -- Otherwise this would have checked nothing.
  if silent < 150 then throwError "Distill has asked about nearly everything: {silent}"
  logInfo m!"{silent} formulas without a question"

end Distill.Tests.SurprisesByValues
