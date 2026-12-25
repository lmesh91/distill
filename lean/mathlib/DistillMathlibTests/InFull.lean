import DistillMathlib

/-!
# What a reader sees of Mathlib's field

The definition is said as Mathlib has it, and who asks what a field is sees the laws. Both have to stay the same definition: the first one is
read again, and for the second one there is a proof (`DistillMathlib/InFull/Field.lean`).
-/

open Lean Elab Command Distill Distill.Core Distill.Informalize

private def text (t : RichText) : String := String.join <| t.toList.map fun | .text s | .code s | .math s _ => s | _ => "?"

private def sourceOf (name : Name) : CommandElabM String := do
  let some said ← liftTermElabM (sayTextbook? name) | throwError "{name} is not said"
  return "\n".intercalate (said.lines.toList.map (·.2.source))

run_cmd do
  let said ← sourceOf ``Field
  unless said == "A field is a commutative ring K that is also a division ring." do throwError said

run_cmd do
  let e ← liftTermElabM (explain .definition "field" ``Field)
  let some said := e.meaning?.map text | throwError "nothing is said"
  let expected := "A field is a set K with binary operations + and * and distinct elements 0 and 1 such that for all a, b, c ∈ K:
  Addition.
  - (a + b) + c = a + (b + c).
  - a + b = b + a.
  - a + 0 = a.
  - There exists b ∈ K such that a + b = 0.
  Multiplication.
  - (a * b) * c = a * (b * c).
  - a * b = b * a.
  - a * 1 = a.
  - If a ≠ 0, then there exists b ∈ K such that a * b = 1.
  Distributivity.
  - a * (b + c) = a * b + a * c."
  unless said == expected do throwError said

/-- info: 'DistillMathlib.field_in_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DistillMathlib.field_in_full

-- Mathlib's theorems about fields are about what the text says.
run_cmd do
  let declaration := "theorem t (K : Type u) [Field K] (a b : K) (h : b ≠ 0) : a / b * b = a := by exact div_mul_cancel₀ a h"
  let state := { Command.mkState (← getEnv) {} {} with infoState := { enabled := true } }
  let s := (← IO.processCommands (Parser.mkInputContext declaration "t.lean") {} state).commandState
  if s.messages.hasErrors then throwError "{← s.messages.toList.mapM (·.toString)}"
  let #[d] := (← inspectTreesWithMessages s.infoState.trees.toArray s.messages (← getEnv)).declarations | throwError "no theorem"
  unless (d.englishText.splitOn "Let K be a field.").length == 2 && d.englishHeader?.any (· matches .exact ..) do throwError "{d.englishText}\n{(toJson d.englishHeader?).pretty}"
