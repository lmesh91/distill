import Distill.Core.UsualInstances

/-!
# What a structure has only for Lean

Mathlib's `Monoid` has a field `npow : ℕ → M → M`, with the laws `npow 0 x = 1` and `npow (n + 1) x = npow n x * x`. They say what `npow` is, and
Lean fills in all three if an author does not. There is only one such function, so a reader who is told what a monoid is without it has been told
everything. A class such as `Field` has a dozen of these.

A part is only for Lean if this finds a reason for it, and not because of its name:

- It decides whether something is so, as "it can be decided whether a ≤ b" does. There is only one answer.
- One law says what it is for all arguments, in terms of the rest: `a - b = a + -b`.
- Laws say what it is for `0` and for `n + 1` in terms of `n`, or for the integers, in terms of what is known already.

Only these laws are left out together with the part, and as few of them as possible. Another law about it says something about the rest: with
`f a = a * a` and `f a = 1`, everything squared is 1. Such a law is said, and then the part has to be said, too. The laws that are left out have to
be ones that Lean fills in. If an author has to prove one of them, then it is something to say.

To see which parts a law is about, the structure is put together from parts that nothing is known of. Then `a - b` is one of these parts with two
arguments, whichever way through twenty classes Lean took to find it. If a definition that is not taken apart is given the structure, it could be
about any part, and counts as if it were about all of them.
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

/-- A structure of the kind `type` that is put together from parts that nothing is known of. -/
private partial def withUnknownParts (type : Expr) (k : Expr → NameMap FVarId → MetaM α) (known : NameMap FVarId := {}) : MetaM α := do
  let type ← whnf type
  let .const name us := type.getAppFn | throwError "this is no structure"
  let some info := getStructureInfo? (← getEnv) name | throwError "'{name}' is no structure"
  let ctor := getStructureCtor (← getEnv) name
  let start := mkAppN (.const ctor.name us) type.getAppArgs
  let rec go (made : Expr) (fields : List Name) (known : NameMap FVarId) : MetaM α := match fields with
    | [] => k made known
    | field :: rest => do
      let .forallE _ needed _ _ ← whnf (← inferType made) | throwError "'{field}' is no field"
      let needed := if needed.isAppOfArity ``autoParam 2 || needed.isAppOfArity ``optParam 2 then needed.appFn!.appArg! else needed
      if (isSubobjectField? (← getEnv) name field).isSome then
        withUnknownParts needed (known := known) fun parent known => go (.app made parent) rest known
      else withLocalDeclD field needed fun x => go (.app made x) rest (known.insert field x.fvarId!)
  go start info.fieldNames.toList known

/-- Take `e` apart wherever it is about one of the `parts`, until the parts themselves are there. -/
private def exposed (parts : Array FVarId) (e : Expr) : MetaM Expr :=
  withReducibleAndInstances <| Meta.transform (skipConstInApp := true) e (pre := fun e => do
    unless e.hasAnyFVar parts.contains do return .done e
    let e' ← whnf e
    return if e' == e then .continue else .visit e')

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

private def Pattern.variable? : Pattern → Option FVarId
  | .any x | .succ x | .ofNat x | .ofSucc x | .negative x => some x
  | .zero => none

private def succOf? (e : Expr) : Option FVarId := match e.consumeMData.getAppFnArgs with
  | (``Nat.succ, #[n]) => n.fvarId?
  | (``HAdd.hAdd, #[_, _, _, _, n, one]) => if one.nat? == some 1 then n.fvarId? else none
  | _ => none

private def patternOf? (e : Expr) : MetaM (Option Pattern) := do
  let e := e.consumeMData
  if e.hasLooseBVars then return none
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
    unless [``Int.ofNat, ``Nat.cast, ``IntCast.intCast, ``NatCast.natCast].contains (e.getAppFn.constName?.getD .anonymous) do return none
    unless (← whnfR (← inferType n)).isConstOf ``Nat do return none
    if let some n := n.consumeMData.fvarId? then return some (.ofNat n)
    return (succOf? n).map .ofSucc
  return none

/-- What `f` is given in `e`, for each time that it is there -/
private partial def usesOf (f : FVarId) (e : Expr) : Option (Array (Array Expr)) := do
  if !e.containsFVar f then return #[]
  let (g, xs) := (e.getAppFn, e.getAppArgs)
  let inside ← (← xs.mapM (usesOf f)).flatten
  if g.fvarId? == some f then
    return inside.push xs
  match g with
  | .lam _ t b _ | .forallE _ t b _ => return inside ++ (← usesOf f t) ++ (← usesOf f b)
  | .mdata _ b | .proj _ _ b => return inside ++ (← usesOf f b)
  | .letE .. => none
  | _ => return inside

/-- A law `f x₁ … = r` about the function `f`, with what it says about each argument -/
private structure Equation where
  law : Name
  patterns : Array Pattern
  /-- What `f` is given on the right -/
  uses : Array (Array (Option Pattern))
  deriving Inhabited

private def equationOf? (f : FVarId) (arity : Nat) (law : Name) (type : Expr) : MetaM (Option Equation) :=
  forallTelescope type fun vars claim => do
    let claim := claim.consumeMData
    let some (l, r) := (claim.eq?.map (·.2)) <|> claim.iff? | return none
    unless l.getAppFn.fvarId? == some f && l.getAppNumArgs == arity do return none
    let some patterns := (← l.getAppArgs.mapM patternOf?).mapM id | return none
    let names := patterns.filterMap (·.variable?)
    -- With a condition, as in "if a ≠ 0, then f a = …", it says nothing about the other cases. And `x` in `f x` has to be anything at all.
    unless names.toList.eraseDups.length == names.size && names.size == vars.size && names.all (vars.contains <| .fvar ·) do return none
    let some uses := usesOf f r | return none
    return some { law, patterns, uses := ← uses.mapM (·.mapM patternOf?) }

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

/-- As few of the `equations` as are enough to say what the function is, if they are enough. -/
private def enoughOf? (equations : Array Equation) : Option (Array Equation) := Id.run do
  unless determine equations do return none
  let mut enough := equations
  for e in equations do
    let without := enough.filter (·.law != e.law)
    if determine without then enough := without
  return some enough

/-- The parts of a structure that a reader has to know, and the ones that follow from these. -/
structure Determined where
  /-- What is said. -/
  said : Array Part
  /-- What the others determine, and the laws that say how. -/
  computed : Array Part
  deriving Inhabited

/-- Which parts of `self` are only for Lean. -/
def determinedBy (self : Expr) : MetaM Determined := do
  let parts ← partsOf self
  let computed ← withUnknownParts (← inferType self) fun _ known => do
    let all := known.toList.toArray.map (·.2)
    let types ← known.toList.mapM fun (name, x) => return (name, x, ← exposed all (← x.getType))
    let types := types.toArray.filterMap fun (name, x, type) => (parts.find? (·.name == name)).map fun p => (p, x, type)
    unless types.size == parts.size do throwError "a part is missing"
    let isAnswer (type : Expr) : MetaM Bool := forallTelescopeReducing type fun _ type => return (← whnfR type).isAppOf ``Decidable
    let answers ← types.filterM fun (p, _, type) => pure (!p.isLaw) <&&> isAnswer type
    -- For each function, what Lean fills in and says what it is, if it is all there
    let mut left := #[]
    for (f, x, type) in types do
      if f.isLaw || answers.any (·.1.name == f.name) then continue
      let arity ← forallTelescopeReducing type fun xs _ => pure xs.size
      let equations ← types.filterMapM fun (law, _, claim) => do
        unless law.isLaw && law.isFilledIn do return none
        return (← equationOf? x arity law.name claim).map (·, claim)
      if determine (equations.map (·.1)) then left := left.push (x, equations)
    -- `f` by `g` and `g` by `f` says nothing about either. So one after the other, in terms of what is known by then.
    let mut computed : Array (FVarId × Array Name) := #[]
    let mut progress := true
    while progress do
      progress := false
      for (x, equations) in left do
        let unknown := left.filterMap fun (y, _) => if y == x then none else some y
        let equations := equations.filter fun (_, claim) => !claim.hasAnyFVar unknown.contains
        let some enough := enoughOf? (equations.map (·.1)) | continue
        computed := computed.push (x, enough.map (·.law))
        left := left.filter (·.1 != x)
        progress := true
        break
    -- What is said can be about something that is left out. Then that has to be said.
    let mut again := true
    while again do
      again := false
      let hidden := computed.flatMap (·.2)
      for (p, x, type) in types do
        if hidden.contains p.name || computed.any (·.1 == x) || answers.any (·.1.name == p.name) then continue
        let before := computed.size
        computed := computed.filter fun (y, _) => !type.containsFVar y
        if computed.size != before then
          again := true
          break
    return answers.map (·.1.name) ++ computed.flatMap fun (x, laws) =>
      (types.filterMap fun (p, y, _) => if y == x then some p.name else none) ++ laws
  return { said := parts.filter fun p => !computed.contains p.name, computed := parts.filter fun p => computed.contains p.name }

end Distill.Core
