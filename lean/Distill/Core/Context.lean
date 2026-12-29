import Lean

/-!
# Looking up what a formula uses

A long proof has many hypotheses, but a step uses few of them. These helpers start from the
formula instead of going through the whole context, so that a step costs the same however long
the proof is.
-/

namespace Distill.Core

open Lean Meta

/-- The declarations of `ids`, each once, in the order they were introduced. `collectFVars` can list a
variable several times. -/
private def declsInOrder (lctx : LocalContext) (ids : Array FVarId) : Array LocalDecl :=
  let decls := ids.filterMap lctx.find? |>.qsort (·.index < ·.index)
  decls.foldl (init := #[]) fun out d => if out.back?.any (·.fvarId == d.fvarId) then out else out.push d

/-- The variables and hypotheses that `e` uses, in the order they were introduced. -/
def usedDecls (lctx : LocalContext) (e : Expr) : Array LocalDecl :=
  declsInOrder lctx (collectFVars {} e).fvarIds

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
  -- Lean looks up the full name of what is being proved, if that is one of them.
  return (declsInOrder lctx used.fvarIds).foldl (·.addDecl ·) { auxDeclToFullName := lctx.auxDeclToFullName }

end Distill.Core
