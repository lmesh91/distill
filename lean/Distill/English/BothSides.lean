import Distill.English.Obligations

/-!
# Doing the same to both sides

`Subtracting 3 from both sides gives x = 2.` `Dividing by 3, we get a = b.` The sentence is about the last
equation or inequality for which this is so. What it claims has to be exactly what the operation gives, up to
algebra on each side: a true claim that comes from another operation is a mistake, and the sentence says so.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

declare_syntax_cat distill_operation (behavior := both)
scoped syntax (name := opAdd) (&"Adding " <|> &"adding ") operandParser &"to " ((&"both " &"sides") <|> (&"each " &"side")) : distill_operation
scoped syntax (name := opSub) (&"Subtracting " <|> &"subtracting ") operandParser (&"from " ((&"both " &"sides") <|> (&"each " &"side")))? : distill_operation
scoped syntax (name := opMul) (&"Multiplying " <|> &"multiplying ")
  ((((&"both " &"sides ") <|> (&"each " &"side ")) <|> ((&"the " <|> &"this ") (&"equation " <|> &"inequality "))) ((&"on " &"the ") (&"left " <|> &"right "))?)? "by " operandParser : distill_operation
scoped syntax (name := opDiv) (&"Dividing " <|> &"dividing " <|> &"Cancelling " <|> &"cancelling " <|> &"Canceling ")
  ((&"both " &"sides ") <|> (&"each " &"side ") <|> ((&"the " <|> &"this ") (&"equation " <|> &"inequality ")))? ("by ")? operandParser (&"from " ((&"both " &"sides") <|> (&"each " &"side")))? : distill_operation
scoped syntax (name := opSquare) (&"Squaring " <|> &"squaring ") ((&"both " &"sides") <|> (&"each " &"side")) : distill_operation
scoped syntax (name := opApply) (&"Applying " <|> &"applying ") operandParser &"to " ((&"both " &"sides") <|> (&"each " &"side")) : distill_operation

/-- "Subtracting 3 from both sides gives x = 2" -/
scoped syntax (name := dcBothSides)
  distill_operation (&"of " (&"this " <|> &"the ") (&"equation" <|> &"inequality"))? (", ")?
  (distill_link_word <|> (&"we " distill_adverb* (&"get" <|> &"have" <|> &"obtain" <|> &"see" <|> &"find" <|> &"conclude" <|> &"deduce") (&"that ")?))?
  distill_adverb* distill_prop : distill_clause

/-- The relation that a fact states, with its sides. -/
private def sides? (e : Expr) : Option (Name × Expr × Expr) :=
  match e.getAppFnArgs with
  | (``Eq, #[_, a, b]) => some (``Eq, a, b)
  | (``LT.lt, #[_, _, a, b]) => some (``LT.lt, a, b)
  | (``LE.le, #[_, _, a, b]) => some (``LE.le, a, b)
  | (``GT.gt, #[_, _, a, b]) => some (``LT.lt, b, a)
  | (``GE.ge, #[_, _, a, b]) => some (``LE.le, b, a)
  | _ => none

/-- Show `claim` with Lean that is written as text. -/
private def shown? (claim : Expr) (lean : String) : TacticM (Option Expr) := do
  let goals ← getGoals
  let saved ← saveState
  try
    let goal ← mkFreshExprSyntheticOpaqueMVar claim
    setGoals [goal.mvarId!]
    withCurrHeartbeats <| Term.withoutErrToSorry <| runWritten .missing lean
    unless (← getGoals).isEmpty do throwError "not shown"
    setGoals goals
    let pf ← instantiateMVars goal
    if pf.hasExprMVar || pf.hasSorry then throwError "not shown"
    return some pf
  catch _ =>
    undo saved
    return none

/-- `claim` from the fact `h`, if it is what `operation` gives: a function to apply to both sides, or with
`isUndone` one that gives `h` when it is applied to the claim. -/
private def apply? (type : Expr) (name : String) (claim : Expr) (operation : Expr) (isUndone : Bool) :
    TacticM (Option (Expr × String)) := withMainContext do
  let some (relation, l, r) := sides? type | return none
  let some (claimed, a, b) := sides? claim.consumeMData | return none
  if relation != claimed then return none
  let .forallE _ T _ _ ← whnf (← inferType operation) | return none
  let (from_, to) := if isUndone then ((a, b), (l, r)) else ((l, r), (a, b))
  unless ← isDefEq T (← inferType from_.1) do return none
  -- Each side has to be what the operation makes of it. An equation can be turned around.
  let ways := if relation == ``Eq then [(from_, to), (from_, (to.2, to.1))] else [(from_, to)]
  let result (x : Expr) := (mkApp operation x).headBeta
  -- One side as what the operation makes of it, and how that is shown
  let same? (claim : Expr) : TacticM (Option String) := do
    for algebra in "first | rfl | (simp only [Function.comp]; done) | omega | grobner | grind" :: (← powersOfMultiples claim).take 1 do
      if (← shown? claim algebra).isSome then return some algebra
    return none
  for ((x, y), (x', y')) in ways do
    let isFlipped := !(x' == to.1 && y' == to.2)
    let some algebra₁ ← same? (← mkEq (result x) x') | continue
    let some algebra₂ ← same? (← mkEq (result y) y') | continue
    if relation == ``Eq && !isUndone then
      let same (x x' : Expr) (algebra : String) : MetaM String := return s!"(show {← ppExprOneLine (← mkEq (result x) x')} by {algebra})"
      let lean := s!"exact {if isFlipped then "Eq.symm (" else "("}{← same x x' algebra₁}.symm.trans ((congrArg ({← ppExprOneLine operation}) \
        {name}).trans {← same y y' algebra₂}))"
      if let some pf ← shown? claim lean then return some (pf, lean)
    -- Cancelling needs that this does not lose anything, such as that the factor is not zero.
    let e := name
    let known := s!"first | omega | exact Int.eq_of_mul_eq_mul_left (by first | assumption | omega | exact Int.pow_ne_zero (by decide)) (h₁.trans ({e}.trans h₂.symm)) \
      | exact Nat.eq_of_mul_eq_mul_left (by first | assumption | omega | exact Nat.pow_pos (by decide)) (h₁.trans ({e}.trans h₂.symm)) | grind"
    let first ← ppExprOneLine (← mkEq (result x) x')
    let second ← ppExprOneLine (← mkEq (result y) y')
    let lean := s!"have h₁ : {first} := (by {algebra₁}); have h₂ : {second} := (by {algebra₂}); {known}"
    if let some pf ← shown? claim lean then return some (pf, lean)
  return none

/-- The parts of `P ∧ Q`, which "a = b and x ≠ 0" can be, each with the Lean for it -/
private partial def factsIn (fact : Expr) (name : String) : List (Expr × String) := match fact.consumeMData.and? with
  | some (p, q) => factsIn p s!"{name}.1" ++ factsIn q s!"{name}.2"
  | none => [(fact.consumeMData, name)]

@[distill_clause dcBothSides] def elabBothSides : ClauseElab := fun ref _ => do
  if (← getGoals).isEmpty then throwErrorAt ref "no goals to be solved"
  let operation := ref[0]
  let claim ← elabDistillProp ref.getArgs.back!
  let term? := operation.getArgs.find? fun s =>
    !(s.isAtom || s.isOfKind nullKind || s.isOfKind groupKind || s.getKind.getPrefix == `token)
  withMainContext do
    let some (_, a, _) := sides? claim.consumeMData
      | throwErrorAt ref.getArgs.back! "say what equation or inequality this gives"
    let known := (← getLCtx).decls.toArray.reverse.filterMap id
    let kind := operation.getKind
    for h in known do
      if h.isImplementationDetail || !(← isProp h.type) then continue
      for (fact, name) in factsIn (← instantiateMVars h.type) (toString h.userName) do
        let some (_, l, _) := sides? fact | continue
        let type ← inferType (if kind == ``opDiv then a else l)
        let make (f : Expr → Expr → MetaM Expr) (operand : Expr) : MetaM Expr :=
          withLocalDeclD `z type fun z => do mkLambdaFVars #[z] (← f z operand)
        let operand (type? : Option Expr) : TacticM Expr := do
          let some t := term? | throwErrorAt operation "say with what"
          instantiateMVars (← Term.withoutErrToSorry <| Tactic.elabTerm (valued ⟨t⟩) type?)
        let mul (a b : Expr) := mkAppM ``HMul.hMul #[a, b]
        let operations : TacticM (List Expr) := do
          match kind with
          | ``opAdd => return [← make (fun z t => mkAppM ``HAdd.hAdd #[z, t]) (← operand type)]
          | ``opSub => return [← make (fun z t => mkAppM ``HSub.hSub #[z, t]) (← operand type)]
          | ``opMul | ``opDiv =>
            let t ← operand type
            return [← make (fun z t => mul t z) t, ← make (fun z t => mul z t) t]
          | ``opSquare => return [← make (fun z _ => mul z z) l]
          | _ => return [← operand none]
        let ways ← try operations catch _ => pure []
        for f in ways do
          if let some (pf, lean) ← apply? fact name claim f (isUndone := kind == ``opDiv) then
            applyOrAssertClaim claim { pf, usedFVars := exprFVarIds pf, usedDefs := #[], recordedLean := .inr lean }
            return
    throwErrorAt ref "this is not what that gives for any equation or inequality before this step"

end Distill.English
