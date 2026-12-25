import Lean

/-!
# What a sentence claims has to be a claim

Everything that a sentence says goes through here once, before it is an expression that later checks compare with something. A mistake here
is a mistake that they cannot see. So this does not let Lean decide what only the author knows:

- **It is a proposition.** `K` is a type, and as an assumption or as a law it would be another object that nobody has mentioned.
- **Its numerals are among numbers that somebody has named.** Lean takes `2 + 2 ≠ 2` for natural numbers if nothing says otherwise. After
  "Let R be a ring", a reader takes it for elements of `R`. If `R` has these elements, then they are meant. If not, the author has to say
  what is.
-/

namespace Distill.English

open Lean Meta Elab

/-- `[P]`: `P`, which a sentence claims -/
syntax (name := assertionTerm) "distill_assertionTerm% " term : term

/-- `P`, as what the sentence `place` claims -/
def asserted (place : Syntax) (P : Term) : Term :=
  ⟨Syntax.node (match place.getRange? (canonicalOnly := true) with
    | some r => .synthetic r.start r.stop
    | none => .none) ``assertionTerm #[P]⟩

/-- What a type can have that makes its elements something to calculate with, or to compare -/
private def structures : List Name := [``Zero, ``One, ``Add, ``Mul, ``Neg, ``Sub, ``LE, ``LT]

private def has (cls : Name) (K : Expr) : MetaM Bool := do
  try return (← trySynthInstance (← mkAppM cls #[K])) matches .some _ catch _ => return false

/-- The sets in context that a numeral could be about: `R` after "Let R be a ring". -/
private def carriers : MetaM (Array Expr) := do
  let mut found := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let type ← instantiateMVars d.type
    unless type.isSort && !type.isProp do continue
    -- Only what somebody has said something about
    unless (← getLocalInstances).any fun i => i.fvar.fvarId! != d.fvarId do continue
    if ← structures.anyM (has · d.toExpr) then found := found.push d.toExpr
  return found

/-- The types of numbers that nothing in `e` determines, each with a numeral. In `a ^ 2`, it is no question what the exponent is. -/
private def undecided (e : Expr) : MetaM (Array (Expr × Expr)) := do
  let mut found := #[]
  let mut exponents := #[]
  let mut problems := #[]
  for m in ← getMVars e do problems := problems.push (← instantiateMVars (← m.getType)).consumeMData
  for p in problems do
    if let (``HPow, #[_, β, _]) := p.getAppFnArgs then exponents := exponents.push β
  -- An object without a type decides it later, as `x` does in "x + 2 = 5".
  let mut open_ := #[]
  for x in (collectFVars {} e).fvarIds do open_ := open_ ++ (← getMVars (← instantiateMVars (← x.getType)))
  for p in problems do
    if let (``OfNat, #[α, n]) := p.getAppFnArgs then
      if α.isMVar && !exponents.contains α && !open_.contains α.mvarId! then found := found.push (α, n)
  return found

private def numeralIn? (stx : Syntax) (n : Expr) : Option Syntax :=
  stx.find? fun s => s.isOfKind numLitKind && s.isNatLit? == n.rawNatLit?

/-- Decide which numbers the numerals in the claim `e` are among, or ask the author. -/
private def decideNumerals (stx : Syntax) (e : Expr) : TermElabM Unit := do
  if (← getMVars e).isEmpty then return
  let sets ← carriers
  if sets.isEmpty then return
  Term.synthesizeSyntheticMVars (postpone := .yes)
  let undecided ← undecided (← instantiateMVars e)
  let isIn (K n : Expr) : MetaM Bool := return (← trySynthInstance (← mkAppM ``OfNat #[K, n])) matches .some _
  for (α, n) in undecided do
    unless (← instantiateMVars α).isMVar do continue
    -- "1 = 2" is about elements of `K` only if both of them are.
    let together := (undecided.filter (·.1 == α)).map (·.2)
    let mut n := n
    if let #[K] := sets then
      match ← together.findM? fun n => return !(← isIn K n) with
      | none => if ← isDefEq α K then continue
      | some missing => n := missing
    let place := (numeralIn? stx n).getD stx
    let number := toString (n.rawNatLit?.getD 0)
    let names := " and ".intercalate (← sets.toList.mapM fun K => return s!"'{← ppExpr K}'")
    throwErrorAt place "this does not say which number '{number}' is. {if sets.size == 1 then s!"{names} has no element that is called \
      {number}" else s!"It could be about {names}"}. If it is a natural number, write '({number} : Nat)'"

@[term_elab assertionTerm] def elabAssertion : Term.TermElab := fun stx _ => do
  let e ← try Term.elabTermEnsuringType stx[0] (mkSort .zero) catch error =>
    -- Something that is no claim makes sense by itself.
    let what? ← observing? <| Term.withoutErrToSorry <| Term.withoutModifyingElabMetaStateWithInfo do
      let e ← Term.elabTerm stx[0] none
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      let type ← whnf (← inferType e)
      if type.isProp || e.hasSorry then throwError "it is something else"
      return if type.isSort then "a set or a kind of object" else "an object"
    let some what := what? | throw error
    throwErrorAt stx "this is {what}, and a sentence has to say something about it here"
  decideNumerals stx[0] e
  return e

end Distill.English
