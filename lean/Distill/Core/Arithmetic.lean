import Distill.Core.TimeLimit
import Lean.Elab.Tactic.Omega

/-!
# What is clear from arithmetic

Whether a statement follows from some others alone, and from which of them. Nothing of the context is used, so the answer says what a sentence has to name.
-/

namespace Distill.Core

open Lean Meta

/-- Whether `claim` follows from `facts`, and nothing else, by arithmetic with whole numbers. -/
def isClearFrom (facts : Array Expr) (claim : Expr) : MetaM Bool := withoutModifyingState do
  try
    withTimeLimit 4000 do
      let goal : Expr := facts.foldr (fun fact goal => mkForall `h .default fact goal) claim
      let g ← mkFreshExprMVar goal
      let before ← getLCtx
      let (_, g) ← g.mvarId!.introNP facts.size
      let some g ← g.falseOrByContra | return true
      g.withContext do
        let new := (← getLCtx).decls.toArray.filterMap id |>.filter fun d => !before.contains d.fvarId
        Elab.Tactic.Omega.omega (new.map (·.toExpr)).toList g
      return true
  catch _ => return false

/-- A smallest choice among `facts` from which `claim` still follows. What is earlier is left out first. Nothing, if it does not follow at all. -/
def neededFor? [Inhabited α] (facts : Array α) (said : α → Expr) (claim : Expr) : MetaM (Option (Array α)) := do
  let follows (facts : Array α) := isClearFrom (facts.map said) claim
  unless ← follows facts do return none
  let mut left : Array α := #[]
  for i in [0:facts.size] do
    let fewer := left ++ facts.extract (i + 1)
    unless ← follows fewer do left := left.push facts[i]!
  return left

end Distill.Core
