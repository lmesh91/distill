import Lean

/-!
# What numerals are worth

`1 / 2 = 0` and `1 - 2 = 0` are true of natural numbers, and Lean takes numerals for natural numbers. Whoever writes
"1 / 2 = 0" in a sentence most likely does not know that, and whoever reads it is told something false.

The same goes for `1 / 0`, which has no value for a reader and is 0 for Lean, among fractions, too.

So a calculation with numerals has two values: the one that Lean gives it, which depends on the numbers that each of
its operations is about, and the one that a reader finds, who takes every quotient for a fraction. Only if both are
known and the same can it be written as it is. Everything else says what it is about, also a calculation that is too large
to be done here, or that has something in it that this file does not know.
-/

namespace Distill.Core

open Lean

/-- Numbers with the usual arithmetic, except for what Lean makes of differences and quotients. -/
inductive NumberKind where
  /-- Differences are never negative, and quotients are rounded. -/
  | natural
  /-- Quotients are rounded. -/
  | whole
  /-- Quotients are fractions. -/
  | fractions
  deriving BEq, Inhabited, Repr

def numberKind? (type : Expr) : Option NumberKind :=
  match type.getAppFn.constName? with
  | some ``Nat => some .natural
  | some ``Int => some .whole
  | some n => if [``Rat, `Real, `Complex].contains n then some .fractions else none
  | none => none

/-- What a calculation is worth for Lean, and for a reader. -/
structure Worth where
  lean : Rat
  /-- Nothing for a quotient by zero. -/
  read : Option Rat
  deriving BEq, Inhabited

def Worth.isAsRead (w : Worth) : Bool := w.read == some w.lean

/-- `a / b` for integers in Lean: what remains is never negative. -/
private def wholeQuotient (a b : Rat) : Rat := (a.num / b.num : Int)

/-- Larger numbers are not calculated: they are not known. -/
private def maxBits := 100000

/-- What `e` is worth if it is made of numerals, and if that is known. -/
partial def worth? (e : Expr) : Option Worth := do
  let e := e.consumeMData
  let known (q : Rat) : Worth := { lean := q, read := some q }
  let both (a b : Expr) (type : Expr) (lean : NumberKind → Rat → Rat → Rat) (read : Rat → Rat → Option Rat) : Option Worth := do
    let (a, b) := (← worth? a, ← worth? b)
    return { lean := lean (← numberKind? type) a.lean b.lean, read := (do read (← a.read) (← b.read)) }
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[type, n, _]) => return known (← (numberKind? type).bind fun _ => n.rawNatLit?)
  | (``Nat.cast, #[type, _, a]) | (``Int.cast, #[type, _, a]) | (``NatCast.natCast, #[type, _, a])
  | (``IntCast.intCast, #[type, _, a]) => (numberKind? type).bind fun _ => worth? a
  | (``Neg.neg, #[type, _, a]) => do
    guard (numberKind? type != some .natural)
    let _ ← numberKind? type
    let a ← worth? a
    return { lean := -a.lean, read := a.read.map (- ·) }
  | (``HAdd.hAdd, #[t, _, t', _, a, b]) => guard (t == t'); both a b t (fun _ => (· + ·)) (some <| · + ·)
  | (``HMul.hMul, #[t, _, t', _, a, b]) => guard (t == t'); both a b t (fun _ => (· * ·)) (some <| · * ·)
  | (``HSub.hSub, #[t, _, t', _, a, b]) =>
    guard (t == t')
    both a b t (fun kind a b => if kind == .natural && a < b then 0 else a - b) (some <| · - ·)
  | (``HDiv.hDiv, #[t, _, t', _, a, b]) =>
    guard (t == t')
    both a b t (fun kind a b => if b == 0 then 0 else if kind == .fractions then a / b else wholeQuotient a b)
      fun a b => if b == 0 then none else some (a / b)
  | (``Inv.inv, #[t, _, a]) => do
    guard (numberKind? t == some .fractions)
    let a ← worth? a
    return { lean := a.lean⁻¹, read := do let a ← a.read; if a == 0 then none else some a⁻¹ }
  | (``HMod.hMod, #[t, _, t', _, a, b]) => do
    guard (t == t' && (numberKind? t).any (· != .fractions))
    let (a, b) := (← worth? a, ← worth? b)
    let rest (a b : Rat) : Rat := (a.num % b.num : Int)
    -- What remains of a negative number is not the same for everybody.
    return { lean := rest a.lean b.lean, read := do
      let (a, b) := (← a.read, ← b.read)
      if a.isInt && b.isInt && 0 ≤ a && 0 < b then some (rest a b) else none }
  | (``HPow.hPow, #[t, _, _, _, a, n]) => do
    let _ ← numberKind? t
    let (a, n) := (← worth? a, ← worth? n)
    guard (n.lean.isInt && n.isAsRead)
    let isNegative := n.lean < 0
    let n := n.lean.num.natAbs
    guard (n * (a.lean.num.natAbs.log2 + a.lean.den.log2 + 1) ≤ maxBits)
    unless isNegative do return { lean := a.lean ^ n, read := a.read.map (· ^ n) }
    -- `a ^ (-n)` is `1 / a ^ n`, and nothing for 0.
    guard (numberKind? t == some .fractions)
    return { lean := (a.lean ^ n)⁻¹, read := do let a ← a.read; if a == 0 then none else some (a ^ n)⁻¹ }
  | _ => none

/-- Whether `e` is a calculation with nothing but numerals, whatever they are worth. -/
partial def isCalculation (e : Expr) : Bool :=
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) => n.isRawNatLit
  | (``Nat.cast, #[_, _, a]) | (``Int.cast, #[_, _, a]) | (``NatCast.natCast, #[_, _, a]) | (``IntCast.intCast, #[_, _, a])
  | (``Neg.neg, #[_, _, a]) | (``Inv.inv, #[_, _, a]) => isCalculation a
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``HSub.hSub, #[_, _, _, _, a, b]) | (``HMul.hMul, #[_, _, _, _, a, b])
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) | (``HMod.hMod, #[_, _, _, _, a, b]) | (``HPow.hPow, #[_, _, _, _, a, b]) =>
    isCalculation a && isCalculation b
  | _ => e.isRawNatLit

/-- Whether a reader who calculates `e` is known to find what Lean does. -/
def isAsRead (e : Expr) : Bool := (worth? e).any (·.isAsRead)

/-- `n` in `x ^ n`, if that is an integer which is not known to be positive. `x ^ (-1)` is `1 / x`. -/
def integerExponent? (e : Expr) : Option Expr :=
  match e.getAppFnArgs with
  | (``HPow.hPow, #[_, t, _, _, _, n]) => if t.isConstOf ``Int && !(worth? n).any (0 ≤ ·.lean) then some n else none
  | _ => none

/-- `n` in `x ^ n.toNat`, where a power with an integer as exponent has no other meaning in Lean. For a fraction `x`, there is one, `x ^ n`, and that is
what a reader takes `x ^ n` for. -/
def wholeExponent? (e : Expr) : MetaM (Option Expr) := do
  let (``HPow.hPow, #[t, _, r, _, _, n]) := e.getAppFnArgs | return none
  let (``Int.toNat, #[n]) := n.getAppFnArgs | return none
  if t != r then return some n
  let u ← Meta.mkFreshLevelMVar
  return if (← observing? do Meta.synthInstance (mkApp3 (mkConst ``HPow [u, .zero, u]) t (mkConst ``Int) t)).isSome then none else some n

/-- What `e` is divided by, if it is a quotient or what remains of one -/
def divisor? (e : Expr) : Option Expr :=
  if (integerExponent? e).isSome then e.getAppArgs[4]? else
  match e.getAppFnArgs with
  | (``HDiv.hDiv, #[_, _, _, _, _, b]) | (``HMod.hMod, #[_, _, _, _, _, b]) | (``Inv.inv, #[_, _, b]) => some b
  | _ => none

/-- A calculation that divides by 0. -/
private def isByZero (e : Expr) : Bool := (divisor? e).any fun b => (worth? b).any (·.lean == 0)

/-- A difference of natural numbers, a quotient of whole ones, or something that is divided by 0. -/
private def canRound (e : Expr) : Bool :=
  match e.getAppFnArgs with
  | (``HSub.hSub, #[t, _, _, _, _, _]) => numberKind? t == some .natural
  | (``HDiv.hDiv, #[t, _, _, _, _, _]) => (numberKind? t).any (· != .fractions) || isByZero e
  | (``HMod.hMod, #[t, _, _, _, _, _]) | (``Inv.inv, #[t, _, _]) | (``HPow.hPow, #[t, _, _, _, _, _]) => (numberKind? t).isSome && isByZero e
  | _ => false

/-- Whether `e` is a difference or a quotient of numerals that is not known to be what a reader finds. -/
def isRounded (e : Expr) : Bool := canRound e && isCalculation e && !isAsRead e

/-- A difference or a quotient of numerals with a result that nobody expects, such as 0 for `1 - 2`. -/
structure Rounded where
  isQuotient : Bool
  isByZero : Bool := false
  /-- What it is calculated from, and the result, if they are known. -/
  values? : Option (Rat × Rat × Rat)
  deriving BEq, Inhabited

/-- The first part of `e` that rounds. -/
def rounded? (e : Expr) : Option Rounded := do
  let found ← e.find? isRounded
  let args := found.getAppArgs
  if isByZero found then return { isQuotient := true, isByZero := true, values? := none }
  return { isQuotient := found.isAppOf ``HDiv.hDiv
           values? := do return ((← worth? args[4]!).lean, (← worth? args[5]!).lean, (← worth? found).lean) }

/-- What the author has to know. -/
def Rounded.warning (r : Rounded) : String :=
  if r.isByZero then "this divides by 0. Lean has a value for that, and a reader has none." else
  let whole := "nothing says which numbers are meant, so Distill takes whole numbers and rounds down. For the fraction, write "
  let natural := "nothing says which numbers are meant, so Distill takes natural numbers, and none of them is negative. \
    For the integer, write "
  match r.isQuotient, r.values? with
  | true, some (a, b, c) => s!"{a} / {b} is {c} here: {whole}({a} : Rat) / {b}."
  | false, some (a, b, c) => s!"{a} - {b} is {c} here: {natural}({a} : Int) - {b}."
  | true, none => s!"This quotient can be rounded: {whole}(a : Rat) / b."
  | false, none => s!"This difference can be another number than you expect: {natural}(a : Int) - b."

end Distill.Core
