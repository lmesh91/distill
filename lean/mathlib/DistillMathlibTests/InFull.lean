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
  let e ← liftTermElabM («explain» .definition "field" ``Field)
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

/-! ## Without a proof by hand

Each of these is one definition that Distill writes by itself, and that is checked: it says every law, and what it leaves out follows. -/

run_cmd do
  let ctx : ContextInfo := { env := ← getEnv, fileMap := default, ngen := {}, options := {} }
  let mut wrong := #[]
  for (name, expected) in [
      (``Semigroup, "A semigroup is a set G with a binary operation * such that for all a, b, c ∈ G:"),
      (``Monoid, "A monoid is a set M with a binary operation * and an element 1 such that for all a, b, c ∈ M:"),
      (``_root_.Group, "A group is a set G with a binary operation *, an element 1, and a unary operation ⁻¹ such that for all a, b, c ∈ G:"),
      (``CommGroup, "An abelian group is a set G with a binary operation *, an element 1, and a unary operation ⁻¹ such that for all a, b, c ∈ G:"),
      (``Ring, "A ring is a set R with binary operations + and *, elements 0 and 1, and a unary operation - such that for all a, b, c ∈ R:"),
      (``CommRing, "A commutative ring is a set α with binary operations + and *, elements 0 and 1, and a unary operation - such that for all a, b, c ∈ α:"),
      (``DivisionRing, "A division ring is a set K with binary operations + and *, elements 0 and 1, and unary operations - and ⁻¹ such that for all a, b, c ∈ K:"),
      (``Field, "A field is a set K with binary operations + and *, elements 0 and 1, and unary operations - and ⁻¹ such that for all a, b, c ∈ K:"),
      (``Preorder, "A preordered set is a set α with a relation ≤ such that for all a, b, c ∈ α:"),
      (``PartialOrder, "A partially ordered set is a set α with a relation ≤ such that for all a, b, c ∈ α:"),
      (``LinearOrder, "A linearly ordered set is a set α with a relation ≤ such that for all a, b, c ∈ α:")] do
    let some (said, _) ← sayAgainInFull? ctx name | wrong := wrong.push s!"{name} is not said"
    let first := (said.lines[0]?.map (·.2.source)).getD ""
    unless first == expected do wrong := wrong.push s!"{name}: {first}"
    for (_, line) in said.lines do
      for ofLean in [" : ", "autoParam", "∀", "∃", "→", "nsmul", "npow", "Cast"] do
        if (line.source.splitOn ofLean).length > 1 then wrong := wrong.push s!"{name}: {line.source}"
  unless wrong.isEmpty do throwError "{"\n".intercalate wrong.toList}"
