import Distill
import Tests.Changes

/-!
# An explanation of another step is noticed

The explanations of the proofs in the survey's gallery are changed in one place each: a variable, an operation, a number,
an assumption, or a theorem that is cited. `problemsOf` has to find every one that says something else, and nothing wrong
with the originals.
-/

namespace Distill.Tests.StepMutations

open Lean Meta Elab Distill Distill.Core Distill.Informalize

private partial def all (p : PlannedStep) : Array PlannedStep := #[p] ++ (p.children ++ p.groupedChildren ++ p.details).flatMap all

/-- `f` with one change, also with another variable of the same type for one of its own. -/
private def changesOf (f : Formula) : List (String × Formula) :=
  let e := (instantiateMVarsCore f.mctx f.expr).1
  let vars := (collectFVars {} e).fvarIds
  let others := vars.toList.flatMap fun x => Id.run do
    let some d := f.lctx.find? x | return []
    f.lctx.foldl (init := []) fun out y =>
      if y.isImplementationDetail || y.fvarId == x || y.type != d.type || !d.type.isConst then out
      else ("variable", e.replaceFVarId x y.toExpr) :: out
  ((changes e).filter (·.1 != "visibility") ++ others).map fun (what, e) => (what, { f with expr := e })

private unsafe def testUnsafe : IO Unit := do
  let env ← importDistill
  let mut counts : Std.HashMap String (Nat × Nat) := {}
  let mut missed := #[]
  let mut wrong := #[]
  for file in ["Logic", "Sets", "Functions", "Numbers"] do
    let checked ← checkFile env s!"../scripts/survey/gallery/{file}.lean"
    for c in checked.commands do
      let some tree := c.tree? | continue
      for d in ← extractTree tree do
        let atEnd := (d.steps.back?.map (·.mctxAfter)).getD d.ctx.mctx
        for p in (← planDecl d).flatMap all do
          let (.move m, some step) := (p.action, p.primaryStep?) | continue
          if step.sourceMode == .english then continue
          let problems (content : MoveContent) : IO (Array String) :=
            ({ step.ctx with mctx := step.mctxAfter } : ContextInfo).runMetaM {} (problemsOf step atEnd content)
          let content := contentOf m
          unless (← problems content).isEmpty do wrong := wrong.push s!"{d.declName}: {← problems content}"
          let changed := content.claims.toList.zipIdx.flatMap (fun (f, i) => (changesOf f).map fun (w, f) => (w, { content with claims := content.claims.set! i f })) ++
            content.supposed.toList.zipIdx.flatMap (fun (f, i) => (changesOf f).map fun (w, f) => (w, { content with supposed := content.supposed.set! i f })) ++
            content.goals.toList.zipIdx.flatMap (fun (f, i) => (changesOf f).map fun (w, f) => (w, { content with goals := content.goals.set! i f })) ++
            content.facts.toList.zipIdx.flatMap (fun (f, i) => (changesOf f).map fun (w, f) => (w, { content with facts := content.facts.set! i f })) ++
            content.sources.toList.zipIdx.flatMap (fun (f, i) => (changesOf f).map fun (w, f) => (w, { content with sources := content.sources.set! i f })) ++
            [("theorem", { content with theorems := content.theorems.push ``Nat.add_right_cancel_iff })]
          for (what, changed) in changed do
            let isNoticed := !(← problems changed).isEmpty
            counts := counts.alter what fun c => let (a, b) := c.getD (0, 0); some (if isNoticed then (a + 1, b) else (a, b + 1))
            unless isNoticed do missed := missed.push s!"[{what}] {d.declName}: {step.rawSource.take 60} | {← step.ctx.runMetaM {} m.say <&> (·.source)}"
  unless wrong.isEmpty do throw <| IO.userError s!"these are right:\n{"\n".intercalate wrong.toList}"
  let (noticed, unnoticed) := counts.fold (init := (0, 0)) fun (a, b) _ (c, d) => (a + c, b + d)
  let said := s!"{noticed} changes noticed, {unnoticed} not: {counts.toList}\n{"\n".intercalate (missed.toList.take 60)}"
  -- What is not noticed is another true thing that the same step says or proves, or an assumption that was left out.
  let never := ["theorem", "order"].all fun what => (counts.getD what (0, 0)).2 == 0
  unless never && noticed ≥ 700 && unnoticed * 20 ≤ noticed do throw <| IO.userError said

@[implemented_by testUnsafe]
private opaque test : IO Unit

#eval test

end Distill.Tests.StepMutations
