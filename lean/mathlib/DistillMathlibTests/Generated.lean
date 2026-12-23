import DistillMathlib

/-!
# Theorems that Lean makes from others

`@[to_additive]` proves two theorems in one command. The steps are only for the one that is written.
-/

open Lean Elab Command

set_option Elab.async false in
#eval show CommandElabM Unit from do
  let src := "@[to_additive]
theorem my_mul {G : Type} [Group G] (a b : G) (h : a = b) : b = a := by
  have k : b = a := h.symm
  exact k"
  let state := { Command.mkState (← getEnv) {} {} with infoState := { enabled := true } }
  let s ← IO.processCommands (Parser.mkInputContext src "generated.lean") {} state
  let s := s.commandState
  if s.messages.hasErrors then throwError "does not elaborate"
  let doc ← Distill.inspectTreesWithMessages s.infoState.trees.toArray s.messages
  let stepsOf (name : String) := (doc.declarations.find? (·.declName == name)).map fun d =>
    d.steps.toList.map (·.englishSource?.getD "")
  let expect (name : String) (steps : List String) :=
    unless stepsOf name == some steps do throwError "{name}: {stepsOf name}"
  expect "my_mul" ["Because a = b, we have that b = a by Eq.symm.", "Therefore, b = a."]
  expect "my_add" ["Because a = b, we have that b = a by Eq.symm.", "Therefore, b = a."]
