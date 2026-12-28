import Distill

/-!
# What Distill does not ask about is as a reader expects

Distill asks the author about a difference that can be negative, a quotient that can be rounded, and a divisor that can be 0. The reasons for not
asking are found by programs (`Differences.lean`, `NotZero.lean`), and nothing proves that these are right. So this makes formulas and assumptions by
chance, and where Distill does not ask, it calculates them for many values. A reader has to find the same as Lean each time.

It has its own arithmetic, since a mistake in Distill's would not be seen with that.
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
  if depth == 0 || (← pick 6) == 0 then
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
  | 10 => if type == rat then byWhole else if type == nat then part else mkAppM ``Neg.neg #[← part]
  | 11 => if type == rat then mkAppM ``Inv.inv #[← part] else mkAppM ``HMod.hMod #[← part, ← part]
  | _ =>
    if type == rat then
      if (← pick 3) == 0 then return ← castTo rat (← formula vars (← oneOf [nat, int]) (depth - 1))
      mkAppM ``HPow.hPow #[← part, ← number int (← oneOf [(-2 : Rat), -1, 1, 2])]
    else mkAppM ``HDiv.hDiv #[← part, ← numeral type (← oneOf [2, 2, 3, 6])]
where byWhole : Gen Expr := do
  let part := formula vars type (depth - 1)
  let own ← oneOf [nat, int]
  let small := formula vars own 1
  let whole ← match ← pick 4 with
    | 0 => formula vars own (depth - 1)
    | 1 => do mkAppM ``HDiv.hDiv #[← formula vars own (depth - 1), ← numeral own (← oneOf [1, 2, 3, 4, 6])]
    | 2 => do let a ← small; let b ← small; mkAppM ``HDiv.hDiv #[← mkAppM ``HMul.hMul #[a, b], b]
    | _ => do let a ← small; mkAppM ``HDiv.hDiv #[← mkAppM ``HMul.hMul #[a, ← mkAppM ``HAdd.hAdd #[a, ← numeral own 1]], ← numeral own 2]
  mkAppM ``HDiv.hDiv #[← part, ← castTo rat whole]

def valuesOf (type : Expr) : List Rat :=
  if type == nat then (List.range 7).map fun (n : Nat) => (n : Rat)
  else if type == int then (List.range 11).map fun (n : Nat) => (n : Rat) - 5
  else [-3, -2, -3/2, -1, -1/2, -1/3, 0, 1/3, 1/2, 1, 3/2, 2, 3]

partial def withFacts {α : Type} (facts : List Expr) (act : MetaM α) : MetaM α := match facts with
  | [] => act
  | p :: rest => withLocalDeclD `h p fun _ => withFacts rest act

/-- What Lean finds for `e`, and what a reader finds, who has no value for a quotient by 0. Nothing if this cannot calculate it. -/
partial def value (env : List (Expr × Rat)) (e : Expr) : Option (Rat × Option Rat) := do
  let e := e.consumeMData
  if let some (_, v) := env.find? (·.1 == e) then return (v, some v)
  let go := value env
  let args := e.getAppArgs
  let kind (t : Expr) : Nat := if t.isConstOf ``Nat then 0 else if t.isConstOf ``Int then 1 else 2
  match e.getAppFn.constName? with
  | some ``OfNat.ofNat => let n ← args[1]!.rawNatLit?; return ((n : Rat), some (n : Rat))
  | some ``Nat.cast | some ``Int.cast => go args[2]!
  | some ``Neg.neg => let (a, r) ← go args[2]!; return (-a, r.map (- ·))
  | some ``Inv.inv => let (a, r) ← go args[2]!; return (a⁻¹, do let r ← r; guard (r != 0); return r⁻¹)
  | some op =>
    guard ([``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod, ``HPow.hPow].contains op)
    let (a, ra) ← go args[4]!
    let (b, rb) ← go args[5]!
    let k := kind args[0]!
    if op == ``HAdd.hAdd then return (a + b, do return (← ra) + (← rb))
    if op == ``HMul.hMul then return (a * b, do return (← ra) * (← rb))
    if op == ``HSub.hSub then return (if k == 0 && a < b then 0 else a - b, do return (← ra) - (← rb))
    if op == ``HDiv.hDiv then
      return (if b == 0 then 0 else if k == 2 then a / b else ((a.num / b.num : Int) : Rat), do let y ← rb; guard (y != 0); return (← ra) / y)
    if op == ``HMod.hMod then
      let m : Rat := if b == 0 then a else ((a.num % b.num : Int) : Rat)
      return (m, do let x ← ra; let y ← rb; guard (y != 0 && x.isInt && y.isInt); return ((x.num % y.num : Int) : Rat))
    guard (b.isInt && b.num.natAbs < 5000)
    let p (a : Rat) (n : Int) : Rat := if n < 0 then (a ^ n.natAbs)⁻¹ else a ^ n.natAbs
    return (p a b.num, do let x ← ra; let y ← rb; guard (y == b && (0 ≤ y || x != 0)); return p x y.num)
  | none => none

/-- A claim about formulas. `rel k` is one of `=`, `≠`, `<`, `>`, `≤`, `≥`. -/
inductive P where
  | rel (k : Nat) (a b : Expr)
  | and (p q : P) | or (p q : P) | imp (p q : P) | not (p : P)
  deriving Inhabited

partial def P.expr : P → MetaM Expr
  | .rel k a b => mkAppM ([``Eq, ``Ne, ``LT.lt, ``GT.gt, ``LE.le, ``GE.ge])[k]! #[a, b]
  | .and p q => return mkAnd (← p.expr) (← q.expr)
  | .or p q => return mkOr (← p.expr) (← q.expr)
  | .imp p q => do mkArrow (← p.expr) (← q.expr)
  | .not p => return mkNot (← p.expr)

/-- Whether a claim is true. `none`: a reader finds another value than Lean, or none. "x = 0 or x / x = 1" is true for 0, since nobody looks at the second
part then. `error`: this cannot calculate it. -/
partial def P.truth (env : List (Expr × Rat)) : P → Except Unit (Option Bool)
  | .rel k a b => match value env a, value env b with
    | some (x, rx), some (y, ry) =>
      if rx == some x && ry == some y then .ok (some (match k with | 0 => x == y | 1 => x != y | 2 => x < y | 3 => y < x | 4 => x ≤ y | _ => y ≤ x)) else .ok none
    | _, _ => .error ()
  | .and p q => do match ← p.truth env, ← q.truth env with
    | some false, _ | _, some false => return some false
    | some true, some true => return some true
    | _, _ => return none
  | .or p q => do match ← p.truth env, ← q.truth env with
    | some true, _ | _, some true => return some true
    | some false, some false => return some false
    | _, _ => return none
  | .imp p q => do match ← p.truth env, ← q.truth env with
    | some false, _ | _, some true => return some true
    | some true, some false => return some false
    | _, _ => return none
  | .not p => return (← p.truth env).map (!·)

/-- An assumption, as a text has it -/
def simple (vars : Array Expr) : Gen P := do
  let x ← oneOf vars.toList
  let type ← inferType x
  let c : Rat ← oneOf (if type == nat then [0, 0, 1, 2, 3] else if type == rat then [-2, -1, 0, 0, 1, 2, 1/2] else [-2, -1, 0, 0, 1, 2])
  let r ← oneOf [0, 1, 1, 1, 2, 3, 3, 4, 5]
  match ← pick 8 with
  | 0 | 1 | 2 | 3 => return .rel r x (← number type c)
  | 4 =>
    let t ← oneOf [rat, type]
    let ys ← vars.filterM fun y => return t == rat || (← inferType y) == t
    return .rel r (← castTo t x) (← castTo t (← oneOf ys.toList))
  | 5 => return .rel r (← formula vars (← oneOf [type, rat]) 1) (← numeral (← pure type) 0)
  | 6 => return .rel r (← number type c) x
  | _ => return .rel r (← mkAppM ``HPow.hPow #[x, ← numeral nat 2]) (← numeral type (← oneOf [0, 1, 2, 4]))

partial def prop (vars : Array Expr) (depth size : Nat) : Gen P := do
  let choice ← if depth == 0 then pure 0 else pick 9
  match choice with
  | 0 | 1 => do let t ← oneOf [nat, int, rat, rat, rat]; return .rel (← pick 6) (← formula vars t size) (← formula vars t (← pick 3))
  | 2 | 3 => return .or (← side) (← prop vars (depth - 1) size)
  | 4 => return .or (← prop vars (depth - 1) size) (← side)
  | 5 | 6 => return .imp (← side) (← prop vars (depth - 1) size)
  | 7 => if (← pick 2) == 0 then return .and (← side) (← prop vars (depth - 1) size) else return .and (← prop vars (depth - 1) size) (← side)
  | _ => return .not (← prop vars (depth - 1) size)
where side : Gen P := do if (← pick 5) == 0 then prop vars (depth - 1) (size - 1) else simple vars

inductive Outcome where
  /-- It has no difference and no quotient. -/
  | plain
  | asked
  /-- Nobody is asked, and that is right for all of the values. -/
  | right
  | wrong (why : String)
  /-- Nobody is asked, and this cannot calculate it. -/
  | unknown

/-- Look at one claim, by itself or in something else, such as "for all". -/
def checkOne (seed size : Nat) : MetaM Outcome := do
  let types := [nat, int, rat, rat]
  let g := mkStdGen seed
  let (i, g) := randNat g 0 3
  let (j, g) := randNat g 0 3
  withLocalDeclD `x types[i]! fun x => withLocalDeclD `y types[j]! fun y => do
    let ((p, form), _) ← (do return (← prop #[x, y] 3 size, ← pick 6) : Gen _).run g
    let claim ← p.expr
    unless (claim.find? fun e => (divisor? e).isSome || e.isAppOf ``HSub.hSub).isSome do return .plain
    let e ← match form with
      | 0 => mkForallFVars #[y] claim
      | 1 => do mkAppM ``Exists #[← mkLambdaFVars #[y] claim]
      | 2 => do mkEq (← mkLambdaFVars #[x, y] claim) (← mkLambdaFVars #[x, y] claim)
      | 3 => mkForallFVars #[x, y] claim
      | _ => pure claim
    if (rounded? e).isSome || !(← unexpectedIn e).isEmpty then return .asked
    let mut isKnown := true
    for a in valuesOf types[i]! do
      for b in valuesOf types[j]! do
        match p.truth [(x, a), (y, b)] with
        | .error _ => isKnown := false
        | .ok none => return .wrong s!"nobody is asked about {(← ppExpr e).pretty 1000}, which is something else for x = {a} and y = {b} (seed {seed})"
        | .ok _ => pure ()
    return if isKnown then .right else .unknown

set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let mut wrong : Array String := #[]
  let mut right : Nat := 0
  for seed in [0:700] do
    match ← withCurrHeartbeats <| checkOne (seed * 7919 + 1) (2 + seed % 2) with
    | .wrong why => wrong := wrong.push why
    | .right => right := right + 1
    | _ => pure ()
  unless wrong.isEmpty do throwError ("\n".intercalate (wrong.toList.take 12))
  -- Otherwise this would have checked nothing.
  if right < 100 then throwError "Distill has asked about nearly everything, except for {right}"

end Distill.Tests.SurprisesByValues
