import Distill

/-!
# The plan holds mathematics, not text

`Distill.Informalize.Plan` decides what each step of a proof means. It must hand formulas on as
expressions, so that rendering can still regroup, compare or rephrase them. This fails if anything
there prints one.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let printing : NameSet := NameSet.ofList [
    ``Meta.ppExpr, ``Meta.ppGoal, ``PrettyPrinter.ppExpr, ``Distill.Core.ppExprClean,
    ``Distill.Core.ppInWords, ``Distill.Core.Formula.print, ``Distill.Core.Formula.phrase,
    ``Distill.Core.Formula.asFact, ``Distill.Core.listFormulas, ``Distill.Core.Move.say]
  let some plan := env.getModuleIdx? `Distill.Informalize.Plan | throwError "no such module"
  let mut checked : Nat := 0
  for name in env.header.moduleData[plan]!.constNames do
    let some value := (env.find? name).bind (·.value? (allowOpaque := true)) | continue
    checked := checked + 1
    for used in value.getUsedConstants do
      if printing.contains used then throwError "{name} prints a formula, with {used}"
  if checked < 50 then throwError "only {checked} definitions checked"
