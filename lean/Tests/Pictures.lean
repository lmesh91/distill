import Distill

/-!
# One picture, one meaning

What a reader sees of a formula hides conversions between kinds of numbers. If two formulas about the same variables look
alike, they have to be the same number, or true for the same numbers. This is tried for every formula of a certain size,
and not only for the ones that someone has thought of.
-/

namespace Distill.Tests.Pictures

open Lean Meta Elab Command Distill.Core

private inductive Kind where | nat | int | rat
  deriving BEq, Inhabited

private def Kind.type : Kind → Expr
  | .nat => mkConst ``Nat | .int => mkConst ``Int | .rat => mkConst ``Rat

/-- A formula about `a b : ℕ` with its value for each choice of these. -/
private structure Term where
  kind : Kind
  expr : Expr
  value : Nat → Nat → Rat
  deriving Inhabited

/-- The conversion as Lean writes it. -/
private def converted (t : Term) (kind : Kind) : MetaM Term := do
  if t.kind == kind then return t
  let .some e ← coerceSimple? t.expr kind.type | throwError "no conversion"
  return { t with kind, expr := e }

private def operate (op : Name) (s t : Term) : MetaM Term := do
  let e ← mkAppM op #[s.expr, t.expr]
  let f (x y : Rat) : Rat := match op, s.kind with
    | ``HAdd.hAdd, _ => x + y
    | ``HMul.hMul, _ => x * y
    | ``HSub.hSub, .nat => if x < y then 0 else x - y
    | ``HSub.hSub, _ => x - y
    | ``HDiv.hDiv, .rat => x / y
    | _, _ => if y == 0 then 0 else if y < 0 then (x / y).ceil else (x / y).floor
  return { kind := s.kind, expr := e, value := fun a b => f (s.value a b) (t.value a b) }

private def samples : List (Nat × Nat) := (List.range 4).flatMap fun a => (List.range 4).map (a, ·)

private def rounds (t : Term) (kinds : List Kind) : MetaM (List Term) := kinds.filterMapM fun k => do
  if t.kind == .rat && k != .rat || t.kind == .int && k == .nat then return none
  return some (← converted t k)

set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  withLocalDeclD `a (mkConst ``Nat) fun a => withLocalDeclD `b (mkConst ``Nat) fun b => do
    let kinds := [Kind.nat, .int, .rat]
    let numeral (n : Nat) (k : Kind) : MetaM Term := do
      return { kind := k, expr := ← mkNumeral k.type n, value := fun _ _ => n }
    let mut atoms : List Term := [⟨.nat, a, fun a _ => a⟩, ⟨.nat, b, fun _ b => b⟩]
    atoms := (← atoms.flatMapM (rounds · kinds)) ++ (← kinds.flatMapM fun k => [0, 1, 2].mapM (numeral · k))
    let mut once : List Term := []
    for op in [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv] do
      for s in atoms do for t in atoms do
        if s.kind == t.kind then once := (← operate op s t) :: once
    once := ← once.flatMapM (rounds · kinds)
    -- An operation inside of another one, on either side.
    let mut twice : List Term := []
    for op in [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv] do
      for s in once do for t in atoms do
        if s.kind == t.kind then
          twice := (← operate op t s) :: twice
          twice := (← operate op s t) :: twice
    let numbers := atoms ++ once ++ twice
    -- By itself, a formula may be a number that is said to be of another kind only if it is the same number.
    let mut seen : Std.HashMap String Term := {}
    let mut wrong := #[]
    let mut count := 0
    for t in numbers do
      let picture ← exprToLatex t.expr
      count := count + 1
      match seen[picture]? with
      | none => seen := seen.insert picture t
      | some s =>
        -- Only numerals have no kind of their own: "1 / 2" by itself is a fraction.
        if samples.any fun (a, b) => s.value a b != t.value a b then wrong := wrong.push s!"{picture}: {s.expr} and {t.expr}"
    -- Relations between two of them.
    let mut claims : Std.HashMap String (Term × Term × Name) := {}
    for r in [``Eq, ``LT.lt] do
      for s in once ++ atoms do for t in atoms do
        if s.kind != t.kind then continue
        let e ← mkAppM r #[s.expr, t.expr]
        let picture ← exprToLatex e
        count := count + 1
        let holds (s t : Term) (r : Name) (a b : Nat) := if r == ``Eq then s.value a b == t.value a b else s.value a b < t.value a b
        match claims[picture]? with
        | none => claims := claims.insert picture (s, t, r)
        | some (s', t', r') =>
          if samples.any fun (a, b) => holds s t r a b != holds s' t' r' a b then
            wrong := wrong.push s!"{picture}: {e} and {← mkAppM r' #[s'.expr, t'.expr]}"
    unless wrong.isEmpty do
      throwError "{wrong.size} of {count} pictures have two meanings:\n{"\n".intercalate (wrong.toList.take 40)}"
    if count < 1000 then throwError "only {count} formulas were tried"

end Distill.Tests.Pictures
