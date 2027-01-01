import Lean
import Distill.Core.UsualInstances
import Distill.Core.WholeNumbers

/-!
# When a conversion can stay unseen

Nobody writes `(n : ℤ)` for a natural number `n` in a formula, and neither does Distill. But `a - b` is one number for
natural numbers `a` and `b`, and another one for integers, so "`((a - b : ℕ) : ℤ) > (a : ℤ) - (b : ℤ)`" may not be shown
as "a - b > a - b". What is shown has to have one reading, and the reading has to be what Lean means.

A reader takes each operation to be about the numbers that its variables are. So this asks for each operation and each
relation which numbers these are, and if Lean means other ones, whether that makes a difference. It makes none if there
is a theorem for it, such as `((a + b : ℕ) : ℤ) = (a : ℤ) + (b : ℤ)` and `(a : ℤ) = (b : ℤ) ↔ a = b`. These theorems are
the ones that Lean's `norm_cast` uses, so there is no list here that could be wrong, and other libraries bring theirs. If
there is none, the operation says where it takes place, as in algebra: "a -_ℕ b > a -_ℤ b".

A quotient is a fraction for every reader, also if it is one of integers. So Lean's quotient of whole numbers, which
rounds, is written ⌊a / b⌋, and a fraction needs no type.

This is about a whole formula, and not about each operation by itself: `x + y = z` can be an equation of integers with
sums of natural numbers in it, and is shown without types only if the relation, too, is the same for both.
-/

namespace Distill.Core

open Lean Meta

/-- `↑a`, as the function that converts and `a`. -/
def conversion? (e : Expr) : MetaM (Option ((Expr → Expr) × Expr)) := do
  let e := e.consumeMData
  let some c := e.getAppFn.constName? | return none
  let some info ← getCoeFnInfo? c | return none
  let args := e.getAppArgs
  if info.type != .coe || args.size != info.numArgs then return none
  return some (fun a => mkAppN e.getAppFn (args.set! info.coercee a), args[info.coercee]!)

/-- What an operation is applied to, if it has its values among the same numbers. -/
def operands? (e : Expr) : Option (Array Expr) :=
  match e.consumeMData.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``HSub.hSub, #[_, _, _, _, a, b]) | (``HMul.hMul, #[_, _, _, _, a, b])
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) | (``HMod.hMod, #[_, _, _, _, a, b]) => some #[a, b]
  | (``HPow.hPow, #[_, _, _, _, a, _]) | (``Neg.neg, #[_, _, a]) | (``Inv.inv, #[_, _, a]) => some #[a]
  | _ => none

/-- What a relation compares. -/
def compared? (e : Expr) : Option (Array Expr) :=
  match e.consumeMData.getAppFnArgs with
  | (``Eq, #[_, a, b]) | (``Ne, #[_, a, b]) => some #[a, b]
  | (``LT.lt, #[_, _, a, b]) | (``LE.le, #[_, _, a, b]) | (``GT.gt, #[_, _, a, b]) | (``GE.ge, #[_, _, a, b])
  | (``Dvd.dvd, #[_, _, a, b]) => some #[a, b]
  | _ => none

/-- The operation with other operands. -/
private def withOperands (e : Expr) (operands : Array Expr) : MetaM Expr := do
  let args := e.consumeMData.getAppArgs
  let c := e.consumeMData.getAppFn.constName!
  if c == ``HPow.hPow then mkAppM c #[operands[0]!, args[5]!] else mkAppM c operands

/-- Numbers with fractions. An integer over an integer is the same number in all of these. -/
private def hasFractions (type : Expr) : Bool :=
  type.getAppFn.constName?.any [``Rat, `Real, `Complex, `NNRat, `NNReal].contains

/-- A fraction, as every reader takes `a / b` for one, also if `a` and `b` are integers. -/
private def isFraction (e : Expr) : Bool :=
  e.isAppOfArity ``HDiv.hDiv 6 && hasFractions (e.getArg! 0)

/-- A quotient of whole numbers that rounds down, which is written ⌊a / b⌋. Lean's quotient of integers only does so if
what it divides by is positive. If there is known to be nothing to round, as in 6 / 2, there is nothing to say. -/
def isFloor (e : Expr) : Bool :=
  e.isAppOfArity ``HDiv.hDiv 6 &&
    let (type, b) := (e.getArg! 0, e.getArg! 5)
    (type.isConstOf ``Nat || (type.isConstOf ``Int && (worth? b).any (0 < ·.lean))) && !isAsRead e

def isNumeral (e : Expr) : Bool := e.isAppOfArity ``OfNat.ofNat 3 || e.isRawNatLit

/-- What `norm_cast` makes of `e`: conversions go to the outside as far as there are theorems for it. -/
private def liftedOut (e : Expr) : MetaM Expr := do
  try return (← Elab.Tactic.NormCast.derive e).expr.consumeMData catch _ => return e

/-- Whether `e` is, by theorems, a conversion of something among the numbers of `type`. It is not enough that something
can be converted: `((a + a : ℤ) : ℚ) - 1` is a conversion of an integer, and not of a natural number. -/
private def isFrom (type e : Expr) : MetaM Bool := do
  let rec go (e : Expr) : Nat → MetaM Bool
    | 0 => return false
    | n + 1 => do
      if (← instantiateMVars (← inferType e)) == type then return true
      let some (_, a) ← conversion? e | return false
      go a n
  go (← liftedOut e) 8

/-- The type of the numbers that a reader takes this to be about: that of its variables, or the one it says. `none` if there are only
numerals, which can be about any. If there are several types, the numbers of the others are among those of `e`. -/
partial def typeForReader? (e : Expr) : MetaM (Option Expr) := do
  let e := e.consumeMData
  if isNumeral e then return none
  if let some (_, a) ← conversion? e then return ← typeForReader? a
  let type ← instantiateMVars (← inferType e)
  if isFraction e then
    -- "4 / 2" is as good as "2".
    return if isAsRead e && (worth? e).any (·.lean.isInt) then none else some type
  let some operands := operands? e | return some type
  let mut found? : Option Expr := none
  for a in operands do
    let some t ← typeForReader? a | continue
    if t == type then return some type
    match found? with
    | none => found? := some t
    | some t' => if t != t' then return some type
  -- The number is the same, whichever kind it is said to be of.
  if isFloor e then return found?
  if found?.isNone then return if isAsRead e then none else some type
  -- It is about the numbers of its variables if there is a theorem for that. Otherwise it says its type.
  return if ← isFrom found?.get! e then found? else some type

/-- Whether an operation gives the same number before and after the conversion of what it is applied to. -/
private def isKeptBy (convert : Expr → Expr) (e : Expr) : MetaM Bool := do
  let some operands := operands? e | return true
  let converted ← withOperands e (operands.map convert)
  isFrom (← instantiateMVars (← inferType e)) converted

/-- Whether `e`, which converts `a`, is `a` for the reader also after another conversion. `((n : ZMod 5) : ℤ)` is not. -/
private def isKeptWithin (convert : Expr → Expr) (e a : Expr) : MetaM Bool := do
  let rec isOf (e : Expr) : Nat → MetaM Bool
    | 0 => return false
    | n + 1 => do
      if e == a then return true
      let some (_, b) ← conversion? e | return false
      isOf b n
  isOf (← liftedOut (convert e)) 8

/-- The parts of `↑e` that need to say what they are about, because they are another thing among the numbers that
`↑e` is among. That can also be a numeral: `(5 : Fin 5)` is 0. -/
partial def changedBy (convert : Expr → Expr) (e : Expr) : MetaM (Array Expr) := do
  let e := e.consumeMData
  let isUsual := isUsualNumbers (← instantiateMVars (← inferType e))
  if isNumeral e then return if isUsual then #[] else #[e]
  if let some (inner, a) ← conversion? e then
    if !isUsual && isUsualNumbers (← instantiateMVars (← inferType a)) && !(← isKeptWithin convert e a) then return #[e]
    return ← changedBy (convert ∘ inner) a
  let some operands := operands? e | return #[]
  let isKept ← if isFloor e then pure true else try isKeptBy convert e catch _ => pure false
  if !isKept then return #[e]
  return ← operands.flatMapM (changedBy convert)

/-- The numbers that an operation or a relation is about, if it has to say so: its variables are other numbers than Lean
means and that makes a difference, or it has only numerals and they are not what a reader takes them for. -/
def unsaidType? (e : Expr) : MetaM (Option Expr) := do
  let e := e.consumeMData
  if isFraction e || isFloor e then return none
  let isRelation := (compared? e).isSome
  let some parts := compared? e <|> operands? e | return none
  let type ← instantiateMVars (← inferType parts[0]!)
  let said := (← parts.mapM typeForReader?).filterMap id
  let isUnclear ←
    -- Lean's quotient of integers is neither the fraction nor always the one that rounds down.
    if e.isAppOf ``HDiv.hDiv && type.isConstOf ``Int then pure !(isAsRead e)
    else if said.isEmpty then pure (if isRelation then !isUsualNumbers type && parts.any isNumeral
      -- What is not known to be what a reader finds, says so.
      else !isUsualNumbers type || (e.isAppOf ``HSub.hSub || e.isAppOf ``HDiv.hDiv || e.isAppOf ``HMod.hMod) && !isAsRead e)
    else if said.contains type then pure false
    -- Numbers of several kinds are taken for the largest one.
    else if said.any (· != said[0]!) then pure (!isUsualNumbers type)
    else if isRelation then
      let lifted ← liftedOut e
      -- `norm_cast` can also find out that it is true or false.
      let some sides := compared? ((lifted.not?).getD lifted) | pure !(lifted.isConstOf ``True || lifted.isConstOf ``False)
      pure ((← instantiateMVars (← inferType sides[0]!)) != said[0]!)
    else pure !(← isFrom said[0]! e)
  return if isUnclear then some type else none

/-- Whether `e` is a number of a kind that a reader has to know and cannot see: `255 + 1` is another one in `UInt8` than in
`UInt16`. If it stands by itself or is an argument, nothing next to it says so, except for a variable in `beside`. -/
def isOfUnsaidKind (e : Expr) (beside : Array FVarId := #[]) : MetaM Bool := do
  let e := e.consumeMData
  unless isNumeral e || (operands? e).isSome || (← conversion? e).isSome do return false
  let type ← instantiateMVars (← inferType e)
  if isUsualNumbers type || (← typeForReader? e) == some type then return false
  return !(← beside.anyM fun x => return ((← instantiateMVars (← x.getType)).find? (· == type)).isSome)

/-- Whether a formula has anything that this file is about. Most have not. -/
def hasHiddenTypes (e : Expr) : MetaM Bool := do
  if (e.find? (·.isAppOf ``HDiv.hDiv)).isSome || (rounded? e).isSome then return true
  if (e.find? fun e => e.isAppOfArity ``OfNat.ofNat 3 && !isUsualNumbers e.appFn!.appFn!.appArg!).isSome then return true
  e.getUsedConstants.anyM fun c => return (← getCoeFnInfo? c).any (·.type == .coe)

/-! ## What a reader can ask about

A part that says its type, or that is rounded, comes with an explanation of the operation in it, and of the conversion
around it. The formula carries a key for each, and `Informalize/Symbols.lean` has the explanations. -/

private def shortName (type : Expr) : Option String :=
  match type.getAppFn.constName? with
  | some ``Nat => some "Nat" | some ``Int => some "Int" | some ``Rat => some "Rat"
  | some `Real => some "Real" | some `Complex => some "Complex" | _ => none

/-- The key of a difference or quotient of whole numbers, whose value can surprise: `minusNat`. -/
def operationKey? (e : Expr) : Option String := do
  let word ← match e.consumeMData.getAppFn.constName? with
    | some ``HSub.hSub => some "minus" | some ``HDiv.hDiv => some "over" | _ => none
  guard (e.consumeMData.getAppNumArgs == 6)
  return word ++ (← shortName (e.consumeMData.getArg! 0))

/-- The key of a conversion between kinds of numbers: `asNatInt`. -/
def conversionKey? (e : Expr) : MetaM (Option String) := do
  let some (_, a) ← conversion? e | return none
  let (source?, target?) := (shortName (← instantiateMVars (← inferType a)), shortName (← instantiateMVars (← inferType e)))
  return do return s!"as{← source?}{← target?}"

/-- `latex`, about which the reader can ask. -/
def withExplanation (key? : Option String) (latex : String) : String :=
  match key? with | some key => s!"\\htmlData\{says={key}}\{{latex}}" | none => latex

end Distill.Core
