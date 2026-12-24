import Lean

/-!
# Arithmetic that rounds

`1 / 2 = 0` and `1 - 2 = 0` are true of natural numbers, and Lean takes numerals for natural numbers. Whoever writes
"1 / 2 = 0" in a sentence most likely does not know that, and whoever reads it is told something false. So both the
sentences of an author and those that Distill writes have to say it, whenever the result is not the usual one.
-/

namespace Distill.Core

open Lean

/-- A difference or a quotient of numerals with a result that nobody expects, such as 0 for `1 - 2`. -/
structure Rounded where
  isQuotient : Bool
  left : Nat
  right : Nat
  result : Nat
  deriving BEq, Inhabited

/-- What `e` is, if it is made of numerals. -/
partial def wholeValue? (e : Expr) : Option Nat := do
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) => n.rawNatLit?
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return (← wholeValue? a) + (← wholeValue? b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => return (← wholeValue? a) * (← wholeValue? b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => return (← wholeValue? a) - (← wholeValue? b)
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) => return (← wholeValue? a) / (← wholeValue? b)
  | (``HMod.hMod, #[_, _, _, _, a, b]) => return (← wholeValue? a) % (← wholeValue? b)
  | (``HPow.hPow, #[_, _, _, _, a, b]) => do
    let b ← wholeValue? b
    guard (b < 100)
    return (← wholeValue? a) ^ b
  | _ => e.rawNatLit?

/-- Whether `e` itself is such a difference or quotient. -/
def isRounded (e : Expr) : Bool := Option.isSome do
  match e.getAppFnArgs with
  | (``HSub.hSub, #[t, _, _, _, a, b]) => guard (t.isConstOf ``Nat && (← wholeValue? a) < (← wholeValue? b))
  | (``HDiv.hDiv, #[t, _, _, _, a, b]) =>
    let (a, b) := (← wholeValue? a, ← wholeValue? b)
    guard ((t.isConstOf ``Nat || t.isConstOf ``Int) && (b == 0 || a % b != 0))
  | _ => none

/-- The first part of `e` that rounds. -/
def rounded? (e : Expr) : Option Rounded := do
  let found ← e.find? isRounded
  let args := found.getAppArgs
  let (left, right) := (← wholeValue? args[4]!, ← wholeValue? args[5]!)
  let isQuotient := found.isAppOf ``HDiv.hDiv
  return { isQuotient, left, right, result := if isQuotient then left / right else left - right }

/-- What the author has to know. -/
def Rounded.warning (r : Rounded) : String :=
  if r.isQuotient then
    s!"{r.left} / {r.right} is {r.result} here: nothing says which numbers are meant, so Lean takes whole numbers and \
      rounds down. For the fraction, write ({r.left} : Rat) / {r.right}."
  else
    s!"{r.left} - {r.right} is {r.result} here: nothing says which numbers are meant, so Lean takes natural numbers, and \
      none of them is negative. For the integer, write ({r.left} : Int) - {r.right}."

end Distill.Core
