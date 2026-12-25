import Distill.Core.UsualInstances

/-!
# What a structure has only for Lean

Mathlib's `Monoid` has a field `npow : ℕ → M → M`, with the laws `npow 0 x = 1` and `npow (n + 1) x = npow n x * x`. They say what `npow` is, and
Lean fills in all three if an author does not. There is only one such function, so a reader who is told what a monoid is without it has been told
everything. A class such as `Field` has a dozen of these.

A part is only for Lean if this finds a reason for it, and not because of its name:

- Its type has at most one element, as "it can be decided whether a ≤ b" does.
- One law says what it is for all arguments, in terms of the rest: `a - b = a + -b`.
- Laws say what it is for `0` and for `n + 1` in terms of `n`, or for the integers, in terms of what is known already.

The laws have to be ones that Lean fills in, too. If an author has to prove one of them, then it is something to say.
-/

namespace Distill.Core

open Lean Meta

/-- A field of a structure, for one that is given. -/
structure Part where
  name : Name
  value : Expr
  type : Expr
  /-- Lean fills it in if it is left out. -/
  isFilledIn : Bool
  isLaw : Bool
  deriving Inhabited

/-- Everything that `self`, a structure or an instance of a class, consists of, also what it has from others. -/
def partsOf (self : Expr) : MetaM (Array Part) := do
  let env ← getEnv
  let some name := (← whnf (← inferType self)).getAppFn.constName? | return #[]
  (getStructureFieldsFlattened env name (includeSubobjectFields := false)).mapM fun field => do
    let value ← mkProjection self field
    let type ← instantiateMVars (← inferType value)
    -- A class can give a default to what it has from another one.
    let isFilledIn := type.getForallBody.isAutoParam || type.isAutoParam ||
      (name :: (← getAllParentStructures name).toList).any fun s =>
        (getEffectiveDefaultFnForField? env s field).isSome || (getAutoParamFnForField? env s field).isSome
    let type := if type.isAppOfArity ``autoParam 2 then type.appFn!.appArg! else type
    return { name := field, value, type, isFilledIn, isLaw := ← isProp type }

/-- What a law says about an argument of the function that it defines. -/
private inductive Pattern where
  | any (x : FVarId)
  | zero
  | succ (n : FVarId)
  /-- An integer that is a natural number `n`, or `n + 1` -/
  | ofNat (n : FVarId)
  | ofSucc (n : FVarId)
  | negative (n : FVarId)
  deriving Inhabited

private def succOf? (e : Expr) : Option FVarId := match e.consumeMData.getAppFnArgs with
  | (``Nat.succ, #[n]) => n.fvarId?
  | (``HAdd.hAdd, #[_, _, _, _, n, one]) => if one.nat? == some 1 then n.fvarId? else none
  | _ => none

private def patternOf? (e : Expr) : MetaM (Option Pattern) := do
  let e := e.consumeMData
  if let some x := e.fvarId? then return some (.any x)
  let type ← whnfR (← inferType e)
  if type.isConstOf ``Nat then
    if e.nat? == some 0 || e.isConstOf ``Nat.zero then return some .zero
    return (succOf? e).map .succ
  if type.isConstOf ``Int then
    if e.int? == some 0 then return some .zero
    if let (``Int.negSucc, #[n]) := e.getAppFnArgs then return n.fvarId?.map .negative
    -- `↑n`, in whichever way Lean writes that
    let #[.some n] := (e.getAppArgs.back?.toArray.map some) | return none
    unless (← whnfR (← inferType n)).isConstOf ``Nat && [``Int.ofNat, ``Nat.cast, ``IntCast.intCast, ``NatCast.natCast].contains (e.getAppFn.constName?.getD .anonymous) do return none
    if let some n := n.consumeMData.fvarId? then return some (.ofNat n)
    return (succOf? n).map .ofSucc
  return none

/-- The arguments of `f` in `e`, if `e` is an application of it. -/
private def argumentsOf? (f : Part) (e : Expr) : MetaM (Option (Array Expr)) := withNewMCtxDepth <| withReducibleAndInstances do
  let (xs, _, _) ← forallMetaTelescope f.type
  if xs.isEmpty then return if ← isDefEq f.value e then some #[] else none
  unless ← isDefEq (mkAppN f.value xs).headBeta e do return none
  let xs ← xs.mapM instantiateMVars
  return if xs.any (·.hasExprMVar) then none else some xs

/-- Every use of `f` in `e`. `none` if there may be more, under a binder. -/
private partial def usesOf (f : Part) (e : Expr) : MetaM (Option (Array (Array Expr))) := do
  let e := e.consumeMData
  if e.hasLooseBVars then return none
  if let some xs ← argumentsOf? f e then
    let mut found := #[xs]
    for x in xs do
      let some more ← usesOf f x | return none
      found := found ++ more
    return some found
  match e with
  | .app g a =>
    -- What `f` is given has been seen. The function itself is no use of it, unless it is `f`.
    let (some xs, some ys) := (← usesOf f g, ← usesOf f a) | return none
    return some (xs ++ ys)
  | .lam _ t b _ | .forallE _ t b _ =>
    let some xs ← usesOf f t | return none
    withLocalDeclD `x t fun x => do
      let some ys ← usesOf f (b.instantiate1 x) | return none
      return if ys.any (·.any (·.containsFVar x.fvarId!)) then none else some (xs ++ ys)
  | .letE .. => return none
  | .proj _ _ a => usesOf f a
  | _ => return some #[]

/-- A law `f x₁ … = r` about the function `f`, with what it says about each argument -/
private structure Equation where
  patterns : Array Pattern
  /-- What `f` is given on the right -/
  uses : Array (Array (Option Pattern))

private def equationOf? (f law : Part) : MetaM (Option Equation) :=
  forallTelescope law.type fun vars claim => do
    let claim := claim.consumeMData
    let some (l, r) := (claim.eq?.map (·.2)) <|> claim.iff? | return none
    let some args ← argumentsOf? f l | return none
    let some patterns := (← args.mapM patternOf?).mapM id | return none
    let names := patterns.filterMap fun | .any x | .succ x | .ofNat x | .ofSucc x | .negative x => some x | .zero => none
    -- With a condition, as in "if a ≠ 0, then f a = …", it says nothing about the other cases.
    unless names.toList.eraseDups.length == names.size && names.size == vars.size do return none
    let some uses ← usesOf f r | return none
    return some { patterns, uses := ← uses.mapM (·.mapM patternOf?) }

/-- Whether the `equations` say what the function is for all arguments. -/
private def determine (equations : Array Equation) : Bool := Id.run do
  let isAny : Pattern → Bool | .any _ => true | _ => false
  if equations.any fun e => e.uses.isEmpty && e.patterns.all isAny then return true
  let some first := equations[0]? | return false
  for k in [0:first.patterns.size] do
    -- Only the argument `k` is taken apart.
    let these := equations.filter fun e => e.patterns.zipIdx.all fun (p, i) => i == k || isAny p
    let has (p : Pattern → Bool) (smaller : Pattern → Option Pattern → Bool) : Bool := these.any fun e =>
      e.patterns[k]?.any p && e.uses.all fun xs => xs[k]?.any (smaller e.patterns[k]! ·)
    let never (_ : Pattern) (_ : Option Pattern) := false
    let isNotNegative (_ : Pattern) (x : Option Pattern) : Bool := x matches some (.ofNat _) | some (.ofSucc _) | some .zero
    let isBefore (p : Pattern) (x : Option Pattern) : Bool := match p, x with
      | .succ n, some (.any m) | .ofSucc n, some (.ofNat m) => n == m
      | _, _ => false
    let atZero := has (· matches .zero) never
    if atZero && has (· matches .succ _) isBefore then return true
    let positive := has (· matches .ofNat _) never || (atZero && has (· matches .ofSucc _) isBefore)
    if positive && has (· matches .negative _) isNotNegative then return true
  return false

/-- The parts of a structure that a reader has to know, and the ones that follow from these. -/
structure Determined where
  /-- What is said. -/
  said : Array Part
  /-- What the others determine, and the laws that say how. -/
  computed : Array Part
  deriving Inhabited

/-- Which of `parts` are only for Lean. -/
def determinedBy (parts : Array Part) : MetaM Determined := do
  let data := parts.filter (!·.isLaw)
  -- The laws that Lean fills in
  let laws := parts.filter fun p => p.isLaw && p.isFilledIn
  let mut computed : Array Part := #[]
  let mut because : Array (Part × Array Part) := #[]
  for f in data do
    if ← (try return (← synthInstance? (← mkAppM ``Subsingleton #[f.type])).isSome catch _ => return false) then
      because := because.push (f, #[])
      continue
    let equations ← laws.filterMapM fun law => return (← equationOf? f law).map (law, ·)
    if determine (equations.map (·.2)) then because := because.push (f, equations.map (·.1))
  -- `f` by `g` and `g` by `f` says nothing about either. So one after the other, in terms of what is known by then.
  let mut left := because
  let mut progress := true
  while progress do
    progress := false
    for (f, equations) in left do
      let others := left.filter (·.1.name != f.name)
      let isKnown ← equations.allM fun law => forallTelescope law.type fun _ claim => do
        others.allM fun (g, _) => return (← usesOf g claim).any (·.isEmpty)
      if isKnown then
        computed := computed.push f ++ equations.filter fun law => !computed.any (·.name == law.name)
        left := others
        progress := true
        break
  let names := computed.map (·.name)
  return { said := parts.filter fun p => !names.contains p.name, computed }

end Distill.Core
