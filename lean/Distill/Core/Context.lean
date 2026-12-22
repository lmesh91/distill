import Lean

/-!
# Looking up what a formula uses

A long proof has many hypotheses, but a step uses few of them. These helpers start from the
formula instead of going through the whole context, so that a step costs the same however long
the proof is.
-/

namespace Distill.Core

open Lean Meta

/-- The variables and hypotheses that `e` uses, in the order they were introduced. -/
def usedDecls (lctx : LocalContext) (e : Expr) : Array LocalDecl :=
  (collectFVars {} e).fvarIds.filterMap lctx.find? |>.qsort (·.index < ·.index)

/-- The part of `lctx` that `e` and `also` depend on. -/
def relevantLCtx (lctx : LocalContext) (e : Expr) (also : Array FVarId := #[]) :
    LocalContext := Id.run do
  let mut used := also.foldl (·.add ·) (collectFVars {} e)
  let mut i := 0
  while i < used.fvarIds.size do
    if let some d := lctx.find? used.fvarIds[i]! then
      used := collectFVars used d.type
      if let some v := d.value? (allowNondep := true) then used := collectFVars used v
    i := i + 1
  -- A variable can be collected twice. Printed from a context that has it twice, it looks hidden.
  return (used.fvarIds.filterMap lctx.find? |>.qsort (·.index < ·.index)).foldl (init := {})
    fun out d => if out.contains d.fvarId then out else out.addDecl d

end Distill.Core
