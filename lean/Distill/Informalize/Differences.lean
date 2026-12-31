import Distill.Core.Phrase
import Distill.Informalize.NotZero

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

/-- `a ^ n` modulo `m` -/
private def powerModulo (m a n : Nat) : Nat := Id.run do
  let mut (power, square, left) := (1 % m, a % m, n)
  for _ in [0:n.log2 + 1] do
    if left % 2 == 1 then power := power * square % m
    square := square * square % m
    left := left / 2
  return power

/-- `e` modulo `m` if its variables have these values. Nothing if `e` has something in it that is no variable. -/
private partial def remainder? (m : Nat) (values : Expr → Option Nat) (e : Expr) : Option Nat := do
  let e := e.consumeMData
  let go := remainder? m values
  let itself := return (← values e) % m
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) => if let some n := n.rawNatLit? then some (n % m) else itself
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return ((← go a) + (← go b)) % m
  | (``HMul.hMul, #[_, _, _, _, a, b]) => return ((← go a) * (← go b)) % m
  | (``HPow.hPow, #[_, _, _, _, a, n]) => if let some n := n.nat? then return powerModulo m (← go a) n else itself
  | (``Nat.succ, #[a]) => return ((← go a) + 1) % m
  | (``Neg.neg, #[_, _, a]) => return (m - (← go a)) % m
  | (``HSub.hSub, #[t, _, _, _, a, b]) => if t.isConstOf ``Int then return ((← go a) + (m - (← go b))) % m else itself
  | _ => if let some n := e.rawNatLit? then some (n % m) else itself

/-- `m` divides `e` whatever its variables are: `n * (n + 1)` and 2. That is so if it is so for every remainder. -/
private def alwaysDivides (m : Nat) (e : Expr) : Bool := Id.run do
  let xs := variablesOf e
  if m == 0 || m ^ xs.size > 20000 then return false
  for i in [0:m ^ xs.size] do
    if remainder? m (fun x => return i / m ^ (← xs.idxOf? x) % m) e != some 0 then return false
  return true

/-- Why a formula may be something else than a reader expects -/
inductive Surprise where
  /-- A difference of natural numbers is never negative. -/
  | difference
  /-- A quotient of whole numbers is rounded. -/
  | rounded
  /-- An exponent that is an integer can be negative. -/
  | exponent
  /-- What it is divided by can be 0. -/
  | byZero
  /-- It took too long to find out, or something in it is not known. Then nobody can say that it is fine. -/
  | unknown
  deriving BEq, Inhabited

/-- A difference or a quotient that has variables, and is not known to be what a reader expects. -/
def surprise? (e : Expr) : MetaM (Option Surprise) := do
  -- `roundedIn` looks at these. Only if a divisor cannot be calculated, that does not know whether it is 0.
  if isCalculation e && (divisor? e).all fun b => (worth? b).isSome then return none
  match e.getAppFnArgs with
  | (``HSub.hSub, #[t, _, t', _, a, b]) =>
    unless t == t' && numberKind? t == some .natural do return none
    if a == b then return none
    if let some n := b.nat? then if n ≤ (← atLeast a) then return none
    return if ← followsForWhole (← mkAppM ``LE.le #[b, a]) then none else some .difference
  | (``HDiv.hDiv, #[t, _, t', _, a, b]) =>
    let some kind := if t == t' then numberKind? t else none | return none
    if kind != .fractions then
      if let some m := b.nat? <|> (b.int?.map (·.natAbs)) then if alwaysDivides m a then return none
      unless ← followsForWhole (← mkAppM ``Dvd.dvd #[b, a]) do return some .rounded
    return if ← isNotZero b then none else some .byZero
  | _ =>
    if let (``HPow.hPow, #[_, _, _, _, _, n]) := e.getAppFnArgs then if let (``Int.toNat, #[n]) := n.getAppFnArgs then
      return if ← followsForWhole (← mkAppM ``LE.le #[toExpr (0 : Int), n]) then none else some .exponent
    let some b := divisor? e | return none
    if (numberKind? (← whnfR (← inferType e))).isNone || (← isNotZero b) then return none
    -- `x ^ n` for an integer `n` divides by `x` if `n` is negative.
    if let some n := integerExponent? e then
      if ← followsForWhole (← mkAppM ``LE.le #[toExpr (0 : Int), n]) then return none
    return some .byZero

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
  | .unknown => "Distill cannot find out whether a reader would read the differences and quotients in this as Lean does. Say it in smaller parts."
  | .exponent => s!"'{u.whole}' is 1 here if '{u.right}' is negative, since these are whole numbers. Say before it that '{u.right} ≥ 0'."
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
    if e.isAppOfArity ``And 2 then return ← ofParts (partsOf ``And e) #[] id
    -- "x = 0 or x / x = 1" says the second of an `x` that is not 0.
    if e.isAppOfArity ``Or 2 then return ← ofParts (partsOf ``Or e) #[] mkNot
    let args := e.getAppArgs
    let print (e : Expr) : MetaM String := withOptions (distill.onPaper.set · true) do return (← ppExpr e).pretty 1000 |>.replace "↑" ""
    let here ← match ← surprise? e with
      | some why => pure #[{ why, whole := ← print e, left := ← print (args[4]?.getD args.back!), right := ← print (if why == .exponent then args.back!.appArg! else (divisor? e).getD args.back!) }]
      | none => pure #[]
    -- A reader does not see what Lean finds: instances, and that `b` is positive in "congruent modulo b". Such a proof can also be a theorem that is
    -- not there yet where the claim was read, so nobody can ask for its type.
    let found ← foundByTactic e
    return here ++ (← args.zipIdx.flatMapM fun (a, i) => do
      if found.contains i || (← isClass? (← inferType a)).isSome then return #[] else unexpectedIn a)
  | _ => return #[]
where
  /-- The places of the proofs that Lean finds by `:= by …`. -/
  foundByTactic (e : Expr) : MetaM (Array Nat) := do
    let some info := e.getAppFn.constName?.bind (← getEnv).findConstVal? | return #[]
    let mut type := info.type
    let mut places := #[]
    for a in e.getAppArgs, i in [0:e.getAppNumArgs] do
      let .forallE _ t b _ := type | return places
      if let (``autoParam, #[asked, _]) := t.getAppFnArgs then if ← isProp asked then places := places.push i
      type := b.instantiate1 a
    return places
  partsOf (sign : Name) (e : Expr) : List Expr := match e.consumeMData.app2? sign with
    | some (p, q) => partsOf sign p ++ partsOf sign q
    | none => [e]
  /-- What a sentence says at once is known at once. But a part only says something about the others if a reader understands it by itself, or from
  parts that he understands: "a - b + b = a and b + (a - b) = a" would be two reasons for each other. `given` is what a part says for the others. -/
  ofParts (left : List Expr) (known : Array Expr) (given : Expr → Expr) : MetaM (Array Unexpected) := do
    if left.isEmpty then return #[]
    let found ← withFacts known.toList <| left.mapM fun p => return (p, ← unexpectedIn p)
    let (clear, unclear) := found.partition (·.2.isEmpty)
    if clear.isEmpty then return (unclear.flatMap (·.2.toList)).toArray
    ofParts (unclear.map (·.1)) (known ++ (clear.map (given ·.1)).toArray) given
  withFacts {α : Type} (facts : List Expr) (act : MetaM α) : MetaM α := match facts with
    | [] => act
    | p :: rest => withLocalDeclD `h p fun _ => withFacts rest act

end Distill.Informalize
