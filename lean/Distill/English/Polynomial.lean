import Lean

/-!
# Dividing a sum of products by a number

From `a = 2 * k + 1`, a writer sees that `a * a` is `2 * (2 * k * k + 2 * k) + 1`. What is in the parentheses is found
here: `a * a - 1` is written as a sum of products of variables, and each number in it is divided by 2. This only
suggests a term. That it is right is shown afterwards by a tactic of Lean.
-/

namespace Distill.English

open Lean Meta

/-- A sum of products: how often each product of atoms occurs. An atom is a number in `Polynomial.atoms`. -/
private abbrev Sum := Std.HashMap (List Nat) Int

private abbrev PolyM := StateT (Array Expr) (OptionT MetaM)

private def tooLarge := 40

private def add (a b : Sum) (times : Int := 1) : Sum :=
  b.fold (init := a) fun out m n =>
    let sum := out.getD m 0 + times * n
    if sum == 0 then out.erase m else out.insert m sum

private def mul (a b : Sum) : PolyM Sum := do
  if a.size * b.size > tooLarge then failure
  return a.fold (init := {}) fun out m n => b.fold (init := out) fun out m' n' =>
    add out (.ofList [((m ++ m').mergeSort (· ≤ ·), n * n')])

/-- `e` as a sum of products, where `definitions` say what some variables are. -/
private partial def read (definitions : Array (FVarId × Expr)) (e : Expr) : PolyM Sum := do
  let e := e.consumeMData
  if let some n := e.nat? then return if n == 0 then {} else .ofList [([], n)]
  if let some n := e.int? then return if n == 0 then {} else .ofList [([], n)]
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return add (← read definitions a) (← read definitions b)
  | (``HSub.hSub, #[T, _, _, _, a, b]) =>
    if T.isConstOf ``Nat then atom e else return add (← read definitions a) (← read definitions b) (-1)
  | (``Neg.neg, #[_, _, a]) => return add {} (← read definitions a) (-1)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => mul (← read definitions a) (← read definitions b)
  | (``HPow.hPow, #[_, _, _, _, a, n]) => do
    let some n := n.consumeMData.nat? | atom e
    if n > 8 then return ← atom e
    let a ← read definitions a
    (List.range n).foldlM (init := .ofList [([], 1)]) fun power _ => mul power a
  | _ =>
    if let .fvar x := e then
      if let some (_, value) := definitions.find? (·.1 == x) then
        -- Each definition is used once on the way down, so this ends.
        return ← read (definitions.filter (·.1 != x)) value
    atom e
where atom (e : Expr) : PolyM Sum := do
  let atoms ← get
  match atoms.idxOf? e with
  | some i => return .ofList [([i], 1)]
  | none => set (atoms.push e); return .ofList [([atoms.size], 1)]

private def write (type : Expr) (atoms : Array Expr) (sum : Sum) : MetaM Expr := do
  let number (n : Int) : MetaM Expr := do
    if n ≥ 0 then mkNumeral type n.toNat else mkAppM ``Neg.neg #[← mkNumeral type (-n).toNat]
  let products := sum.toArray.qsort fun (a, _) (b, _) => a.length > b.length || (a.length == b.length && a < b)
  let mut whole? : Option Expr := none
  for (m, n) in products do
    let isNegative := n < 0 && whole?.isSome
    let n := if isNegative then -n else n
    let factors := m.map (atoms[·]!)
    let e ← match factors with
      | [] => number n
      | first :: rest =>
        let first ← if n == 1 then pure first else mkAppM ``HMul.hMul #[← number n, first]
        rest.foldlM (fun e x => mkAppM ``HMul.hMul #[e, x]) first
    whole? ← match whole? with
      | none => pure (some e)
      | some whole => some <$> mkAppM (if isNegative then ``HSub.hSub else ``HAdd.hAdd) #[whole, e]
  whole?.getDM (mkNumeral type 0)

/-- `m` without the atoms in `d`, if it has all of them. -/
private def without? (m d : List Nat) : Option (List Nat) :=
  d.foldlM (init := m) fun m i => if m.contains i then some (m.erase i) else none

/-- `(l - r) / c`, if every product in it can be divided by `c`, which is a number or a variable. -/
def polynomialQuotient? (type l r c : Expr) : MetaM (Option Expr) := do
  let mut definitions := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, a, b) := (← instantiateMVars d.type).consumeMData.eq? | continue
    -- `n - 1 = 2 * k` says what `n` is, too.
    let (a, b) ← match a.getAppFnArgs with
      | (``HSub.hSub, #[T, _, _, _, x, c]) => if c.nat?.isSome && !T.isConstOf ``Nat then pure (x, ← mkAppM ``HAdd.hAdd #[b, c]) else pure (a, b)
      | (``HAdd.hAdd, #[T, _, _, _, x, c]) => if c.nat?.isSome && !T.isConstOf ``Nat then pure (x, ← mkAppM ``HSub.hSub #[b, c]) else pure (a, b)
      | _ => pure (a, b)
    let .fvar x := a.consumeMData | continue
    if b.containsFVar x || definitions.any (·.1 == x) then continue
    -- `k = k'` only gives another name to the same thing.
    unless b.isFVar do definitions := definitions.push (x, b)
  let both : PolyM (Sum × Sum) := do
    return (add (← read definitions l) (← read definitions r) (-1), ← read #[] c)
  let some ((sum, by_), atoms) ← both.run #[] |>.run | return none
  let #[(divisor, c)] := by_.toArray | return none
  let mut quotient : Sum := {}
  for (m, n) in sum.toArray do
    let some m := without? m divisor | return none
    unless n % c == 0 do return none
    quotient := quotient.insert m (n / c)
  -- A natural number is not negative, so its parts should not be either.
  if type.isConstOf ``Nat && quotient.toArray.any (·.2 < 0) then return none
  return some (← write type atoms quotient)

end Distill.English
