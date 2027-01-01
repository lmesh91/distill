import Distill

/-!
# Numbers of other kinds, and operations that nobody expects

`Tests/Pictures.lean` tries all formulas with the usual numbers. Here are finite types and machine integers, where a numeral is not
what a reader takes it for, and instances that make something else of `/`. Again two formulas that look alike have to be both true
or both false.
-/

namespace Distill.Tests.HiddenKinds

open Lean Meta Elab Command Distill.Core

/-- Whether a claim about numerals is true. -/
private def holds (claim : Expr) : MetaM Bool := do
  let value ← ofExceptKernelException (Kernel.whnf (← getEnv) {} (← mkDecide claim))
  if value.isConstOf ``true then return true
  if value.isConstOf ``false then return false
  throwError "not decided: {claim}"

private def noTwoMeanings (claims : Array Expr) (atLeast : Nat) : MetaM Unit := do
  let mut seen : Std.HashMap String (Expr × Bool) := {}
  let mut wrong := #[]
  for claim in claims do
    let (picture, now) := (← exprToLatex claim, ← holds claim)
    match seen[picture]? with
    | none => seen := seen.insert picture (claim, now)
    | some (other, wasTrue) => if now != wasTrue then wrong := wrong.push m!"{picture}: {claim} and {other}"
  unless wrong.isEmpty do
    throwError "{wrong.size} of {claims.size} pictures have two meanings:\n{MessageData.joinSep (wrong.toList.take 30) "\n"}"
  if claims.size < atLeast then throwError "only {claims.size} formulas were tried"

/-- Every kind, with the ways out of it. -/
private def kinds : TermElabM (List (Expr × List Name)) := do
  let fin (n : Nat) := mkApp (mkConst ``Fin) (mkNatLit n)
  return [(mkConst ``Nat, []), (mkConst ``Int, [``Int.toNat]), (fin 3, [``Fin.val]), (fin 4, [``Fin.val]), (fin 6, [``Fin.val]),
    (mkConst ``UInt8, [``UInt8.toNat]), (mkConst ``UInt16, [``UInt16.toNat]), (← Term.elabType (← `(BitVec 3)), [``BitVec.toNat])]

set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let mut claims := #[]
  for (kind, outs) in ← kinds do
    let numerals ← [0, 1, 2, 3, 5, 255].mapM (mkNumeral kind ·)
    -- A natural number that is converted to this kind.
    let converted ← [2, 5].filterMapM fun n => do
      if kind.isConstOf ``Nat then return none
      match ← observing? (coerceSimple? (mkNatLit n) kind) with | some (.some e) => return some e | _ => return none
    let atoms := numerals ++ converted
    let mut numbers := atoms
    for op in [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod] do
      for a in atoms do for b in numerals.take 4 do numbers := (← mkAppM op #[a, b]) :: numbers
    for a in numbers do
      for b in numerals do
        for relation in [``Eq, ``LT.lt] do claims := claims.push (← mkAppM relation #[a, b])
      for out in outs do for n in [0, 1, 2, 5] do
        claims := claims.push (← mkEq (← mkAppM out #[a]) (mkNatLit n))
  noTwoMeanings claims 15000

/-! ## Instances -/

section
local instance strangeDivision : HDiv Nat Nat Nat where hDiv _ _ := 7
local instance strangeOrder : LT Nat where lt a b := a = b
private abbrev strangeQuotient : Prop := (1 : Nat) / 2 = 7
private abbrev strangeInside : Prop := (1 : Nat) / 2 + 1 = 8
private abbrev strangeLess : Prop := (2 : Nat) < 2
end

-- An operation that is written out where it is used, and one from a hypothesis.
private abbrev ownQuotient : Prop := @HDiv.hDiv Nat Nat Nat ⟨fun _ _ => 7⟩ 1 2 = 7
private abbrev anyQuotient : Prop := ∀ [Div Nat], (1 : Nat) / 2 = 1 / 2
private abbrev usualQuotient : Prop := (1 : Nat) / 2 = 7
private abbrev usualLess : Prop := (2 : Nat) < 2

-- The operations of any structure are what the structure says, also if a usual number occurs in them.
private abbrev structures : Prop := ∀ (G : Type) [Mul G] [HPow G Int G] (a : G), a ^ (-1 : Int) * a = a

-- `⁻¹` is nothing that natural numbers have, so whoever sees it does not know what it is.
section
local instance strangeInverse : Inv Nat where inv _ := 7
private abbrev inverse : Prop := (2 : Nat)⁻¹ = 7
end

-- A new kind of numbers has its own operations. A second one is not what `+` stands for.
structure Colour where
  number : Nat
instance colourAdd : Add Colour := ⟨fun a b => ⟨a.number + b.number⟩⟩
private abbrev sums : Prop := ∀ a b : Colour, a + b = b + a

private def pictureOf (name : Name) : CommandElabM String :=
  liftTermElabM do exprToLatex ((← getConstInfo name).value!)

/-- info: \htmlData{says=overNat}{\lfloor 1 / 2 \rfloor} = 7
2 < 2
1 \mathbin{/_{\mathbb{N}, \mathrm{strangeDivision}}} 2 \mathrel{=_{\mathbb{N}}} 7
1 \mathbin{/_{\mathbb{N}, \mathrm{strangeDivision}}} 2 \mathbin{+_{\mathbb{N}}} 1 \mathrel{=_{\mathbb{N}}} 8
2 \mathrel{<_{\mathbb{N}, \mathrm{strangeOrder}}} 2
1 \mathbin{/_{\mathbb{N}, \mathrm{own}}} 2 \mathrel{=_{\mathbb{N}}} 7
1 \mathbin{/_{\mathbb{N}, \mathrm{inst}}} 2 \mathrel{=_{\mathbb{N}}} 1 \mathbin{/_{\mathbb{N}, \mathrm{inst}}} 2
\forall G, \forall a, a^{-1} a = a
(2^{-1})_{\mathbb{N}, \mathrm{strangeInverse}} \mathrel{=_{\mathbb{N}}} 7
\forall a, \forall b, a + b = b + a-/
#guard_msgs in
run_cmd do
  let names := [``usualQuotient, ``usualLess, ``strangeQuotient, ``strangeInside, ``strangeLess, ``ownQuotient, ``anyQuotient, ``structures, ``inverse, ``sums]
  logInfo ("\n".intercalate (← names.mapM pictureOf))

local instance otherAdd : Add Colour := ⟨fun a _ => a⟩

-- With two of them, both have to say which one they are.
/-- info: \forall a, \forall b, a \mathbin{+_{\mathrm{Colour}, \mathrm{colourAdd}}} b \mathrel{=_{\mathrm{Colour}}} b \mathbin{+_{\mathrm{Colour}, \mathrm{colourAdd}}} a -/
#guard_msgs in
run_cmd logInfo (← pictureOf ``sums)

/-! ## What is written for a reader -/

private abbrev shown : List Prop := [
  ((5 : Fin 5).val = 0), (∀ i j : Fin 5, (i + j).val = i.val), (∀ i : Fin 5, i.val < 5), (∀ n : Nat, (n : Int).toNat = n),
  (((255 : UInt8) + 1).toNat = 0), (∀ x : UInt8, (x + 1).toNat = 0), (Nat.succ 5 = 6), (Nat.log2 5 = 2)]

/-- info: 5_{\mathrm{Fin}(5)} = 0
\forall i, \forall j, i \mathbin{+_{\mathrm{Fin}(5)}} j \mathrel{=_{\mathbb{N}}} i
\forall i, i \mathrel{<_{\mathbb{N}}} 5
\forall n, \mathrm{toNat}(n) = n
\mathrm{toNat}(255 \mathbin{+_{\mathrm{UInt8}}} 1) = 0
\forall x, \mathrm{toNat}(x + 1) = 0
5 + 1 = 6
\mathrm{Nat.log2}(5) = 2-/
#guard_msgs in
run_cmd liftTermElabM do
  let some (_, claims) := (← getConstInfo ``shown).value!.listLit? | throwError "no list"
  logInfo ("\n".intercalate (← claims.mapM (exprToLatex ·)))

end Distill.Tests.HiddenKinds
