import Distill.Core.Universes

/-!
# Whether two theorems say the same

"Let n be a natural number" and `(n : ℕ)` can be compared by asking whether each theorem gives the other,
but that asks for too little: with an element of the empty type among its objects, a theorem says nothing,
and it still follows from the one without. So the objects of two theorems are matched one to one, each with
an object of the same type, and then the assumptions and the conclusion have to be the same.

An author does not say which objects come first, or whether `P` and `Q` are one assumption or two, and what the
universes are called does not matter. Only these differences are left out.
-/

namespace Distill.Core

open Lean Meta

/-- `P`, `Q` and `R` for `P ∧ Q ∧ R`. -/
partial def conjunctsOf (e : Expr) : Array Expr :=
  match e.consumeMData.and? with
  | some (p, q) => conjunctsOf p ++ conjunctsOf q
  | none => #[e]

/-- More ways to match objects are not tried. Theorems with so many alike objects are not in any book. -/
private def maxAttempts := 20000

/-- Whether the theorems `a` and `b` have the same objects, assumptions and conclusion, in any order.
`sameClaim` compares the conclusions. With `orMoreGeneral`, `b` may be about more universes: see `upToUniverses`. -/
partial def sameTheorem (a b : Expr) (sameClaim : Expr → Expr → MetaM Bool := isDefEq) (orMoreGeneral := false) :
    MetaM Bool := upToUniverses a b (orMoreGeneral := orMoreGeneral) fun b => do
  if ← withoutModifyingState (isDefEq a b) then return ← isDefEq a b
  forallTelescope a fun xs p => forallTelescope b fun ys q => do
    let (objects, facts) ← split xs
    let (others, given) ← split ys
    if objects.size != others.size then return false
    let claims (hs : Array Expr) : MetaM (Array Expr) :=
      return (← hs.mapM fun h => do instantiateMVars (← inferType h)).flatMap conjunctsOf
    let (supposed, wanted) := (← claims facts, ← claims given)
    if supposed.size != wanted.size then return false
    let attempts ← IO.mkRef 0
    -- `found` are the objects of `b` for the first ones of `a`.
    let rec go (found : Array Expr) : MetaM Bool := do
      attempts.modify (· + 1)
      if (← attempts.get) > maxAttempts then return false
      let inB (e : Expr) : MetaM (Option Expr) := do
        let mut e := (← instantiateMVars e).replaceFVars (objects.extract 0 found.size) found
        -- A type can depend on an assumption: then on the same one.
        for h in facts do
          if !e.containsFVar h.fvarId! then continue
          let type := (← instantiateMVars (← inferType h)).replaceFVars (objects.extract 0 found.size) found
          let some k ← given.findM? fun k => do isDefEq type (← inferType k) | return none
          e := e.replaceFVar h k
        return some e
      match objects[found.size]? with
      | some x =>
        let some type ← inB (← inferType x) | return false
        let name ← x.fvarId!.getUserName
        let free := others.filter (!found.contains ·)
        -- Usually they have the same names.
        let (alike, rest) := (← free.mapM fun y => return (y, (← y.fvarId!.getUserName) == name)).partition (·.2)
        for (y, _) in alike ++ rest do
          let saved ← saveState
          -- `Set α` is `α → Prop` for Lean, but not for a reader.
          if ← withReducible (isDefEq type (← inferType y)) then
            if (← x.fvarId!.getBinderInfo).isInstImplicit == (← y.fvarId!.getBinderInfo).isInstImplicit then
              if ← go (found.push y) then return true
          saved.restore
        return false
      | none =>
        let some p ← inB p | return false
        unless ← sameClaim p q do return false
        let mut left := wanted
        for fact in supposed do
          let some fact ← inB fact | return false
          let some i ← left.findIdxM? (isDefEq fact ·) | return false
          left := left.eraseIdxIfInBounds i
        return left.isEmpty
    go #[]
where
  split (xs : Array Expr) : MetaM (Array Expr × Array Expr) :=
    xs.foldlM (init := (#[], #[])) fun (objects, facts) x =>
      return if ← isProof x then (objects, facts.push x) else (objects.push x, facts)

end Distill.Core
