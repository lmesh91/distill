import Lean

/-!
# Universes are part of what a theorem says

"Any two elements are equal" is true of the proofs of a proposition and false of a type. With `α : Sort u`, a theorem
is about both, so it may not count as the same as one with `α : Prop`, although `u` can be 0. The universes that a
theorem is about are therefore fixed when it is compared. Only their names do not matter.
-/

namespace Distill.Core

open Lean Meta

/-- The universes that `e` is about, in the order in which they occur. -/
def universesOf (e : Expr) : Array Name := (collectLevelParams {} e).params

/-- Compare `a` with `b`, after the universes of `b` have been given the names that they have in `a`. `isSame` is asked
about `b` with these names. What it finds counts only if each universe of `a` is one of `b`, and no two are the same.
With `orMoreGeneral`, `b` may be about more universes than `a`: then it gives `a`. It is never enough that `a` gives `b`. -/
def upToUniverses (a b : Expr) (isSame : Expr → MetaM Bool) (orMoreGeneral := false) : MetaM Bool := do
  let (us, vs) := (universesOf a, universesOf b)
  if us.size != vs.size && !orMoreGeneral then return false
  if vs.isEmpty then return us.isEmpty && (← isSame b)
  let inTheirOrder ← if us.size != vs.size then pure false else withoutModifyingState <| isSame (b.instantiateLevelParamsArray vs (us.map mkLevelParam))
  if inTheirOrder then return true
  let unknown ← vs.mapM fun _ => mkFreshLevelMVar
  unless ← isSame (b.instantiateLevelParamsArray vs unknown) do return false
  -- The universes of `a` have not been touched.
  if orMoreGeneral then return true
  let mut found : Array Name := #[]
  for u in unknown do
    let .param u ← instantiateLevelMVars u | return false
    if found.contains u || !us.contains u then return false
    found := found.push u
  return true

end Distill.Core
