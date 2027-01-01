import Distill
import Distill.Course

/-!
# Proofs that Distill has found

What a sentence leaves to Distill is a proof that a reader can open: with the parts that a definition asks for, with no lemma that is not used, and with `by omega`
where Lean's own arithmetic would print what it does inside.
-/

namespace Distill.Tests.FoundProofs

open Lean Elab Command Distill Distill.Core

private def triples : String := "
open Distill Distill.English

distill def Pythagorean triple
  Let a, b, and c be integers.
  We say that a, b, and c form a Pythagorean triple if a^2 + b^2 = c^2.

distill def primitive Pythagorean triple
  Let a, b, and c be integers.
  We say that a, b, and c form a primitive Pythagorean triple if a, b, and c form a Pythagorean triple and there is no integer d > 1 such that d ∣ a and d ∣ b and d ∣ c.

distill theorem swapped
  Let a, b, and c be integers. Suppose that a, b, and c form a primitive Pythagorean triple. Then b, a, and c form a primitive Pythagorean triple.
proof
  Then b, a, and c form a primitive Pythagorean triple because a, b, and c form a primitive Pythagorean triple.
"

private def translatedIn (isAsync : Bool) (text : String) : CommandElabM DocumentInspection := do
  let state := { Command.mkState (← getEnv) {} (Elab.async.set {} isAsync) with infoState := { enabled := true } }
  let input := Parser.mkInputContext text "found"
  let checked ← IO.processCommandsIncrementally input {} state none
  let commands := CheckedCommand.allFrom input.fileMap checked.initialSnap
  let document ← ({} : TranslatedDocument).update commands (first? := state.env)
  for c in commands do
    for m in c.state.messages.toList do if m.severity matches .error then throwError "{← m.data.toString}\nin\n{text}"
  for d in document.inspection.declarations do
    unless d.verification.status matches .verified do throwError "{d.declName} is not proved in\n{text}"
  return document.inspection

/-- In the editor, Lean checks proofs beside each other, and nothing may add what belongs to another one. Its explanations have to be those of the command line. -/
private def translated (text : String) : CommandElabM DocumentInspection := do
  let (here, inEditor) := (← translatedIn false text, ← translatedIn true text)
  for (a, b) in here.declarations.zip inEditor.declarations do
    let (a, b) := ((toJson a.steps).compress, (toJson b.steps).compress)
    unless a == b do throwError "the editor has\n{b}\nand the command line\n{a}"
  return here

private def stepsOf (text name : String) : CommandElabM (Array InteractiveStep) := do
  let some d := (← translated text).declarations.find? (·.declName == name) | throwError "no {name} in\n{text}"
  return d.steps

private partial def withInside (step : InteractiveStep) : Array InteractiveStep := #[step] ++ step.children.flatMap withInside

private def english (step : InteractiveStep) : String := step.englishSource?.getD ""

/-! ## The parts that a definition asks for -/

run_cmd do
  let steps ← stepsOf triples "swapped"
  let some step := steps[0]? | throwError "no step"
  unless step.children.map english == #[
      "We show that b, a, and c form a Pythagorean triple.",
      "We show that there is no integer d > 1 such that d ∣ b and d ∣ a and d ∣ c.",
      "Since b, a, and c form a Pythagorean triple, and there is no integer d > 1 such that d ∣ b and d ∣ a and d ∣ c, b, a, and c form a primitive Pythagorean triple by the definition of primitive Pythagorean triple."] do
    throwError "{step.children.map english}"
  let all := (withInside step).map english
  for sentence in ["Since a ^ 2 + b ^ 2 = c ^ 2, b ^ 2 + a ^ 2 = c ^ 2 by arithmetic.",
      "Because d > 1 and d ∣ b and d ∣ a and d ∣ c, we have that there exists an integer y > 1 such that y ∣ a and y ∣ b and y ∣ c."] do
    unless all.contains sentence do throwError "no '{sentence}' in {all}"
  -- `h.right` of `h : P ∧ Q ∧ R` is there to be read.
  for sentence in all do
    if sentence.startsWith "In particular" then throwError "{sentence}"
  for s in withInside step do
    if ((s.leanSource?.getD "").splitOn "Lean.Omega").length > 1 then throwError "{s.leanSource?}"

private def evens : String := "
open Distill Distill.English

distill theorem together
  Let a, b, and c be integers. Suppose that a and b are even. Suppose that c is even. Then b is even and c is even.
proof
  Then b is even and c is even.
"

private def twoClaims : String := "
open Distill Distill.English

distill theorem two claims
  Let n and k be integers. Suppose n = 4k. Then n is even.
proof
  Then n = 2(2k), so n is even.
"

private def differences : String := "
open Distill Distill.English

distill theorem differences
  Let A, B, and C be sets. Then A \\ (B ∪ C) = (A \\ B) ∩ (A \\ C).
proof
  Let x ∈ A \\ (B ∪ C).
  Then x ∈ (A \\ B) ∩ (A \\ C).
  Conversely, let x ∈ (A \\ B) ∩ (A \\ C).
  Then x ∈ A \\ (B ∪ C).
"

-- What is recorded for the first of two claims has nothing in it about the second one.
run_cmd do
  for step in ← stepsOf twoClaims "two_claims" do for detail in withInside step do
    if english detail == "Since n = 4 * k, we have that n = 2 * (2 * k)." then
      if detail.children.any fun c => ((english c).splitOn "even").length > 1 then throwError "{detail.children.map english}"

-- What `simp` leaves behind is a proof for Lean, and its parts say nothing to a reader.
run_cmd do
  for step in ← stepsOf differences "differences" do for detail in withInside step do
    for word in ["A.mem", "∧", "casesOn", "._simp", "._proof"] do
      if ((english detail ++ detail.leanSource?.getD "").splitOn word).length > 1 then throwError "{word}: {english detail}\n{detail.leanSource?}"

private def unions : String := "
open Distill Distill.English

distill theorem two members
  Let A and B be sets. Suppose x ∈ A. Then x ∈ A ∪ B.
proof
  Since x ∈ A, x ∈ A ∪ B.
"

-- What a definition says is said in the words of the reader, and not with a field of a structure.
run_cmd do
  let some step := (← stepsOf unions "two_members")[0]? | throwError "no step"
  unless step.children.map english == #["Because x ∈ A, we have that x ∈ A or x ∈ B.",
      "Since x ∈ A or x ∈ B, x ∈ A ∪ B by the definition of union."] do throwError "{step.children.map english}"
  -- The typeset formulas say the same.
  if ["{mem}", "A.mem"].any fun s => (((toJson step.children).compress).splitOn s).length > 1 then throwError (toJson step.children).pretty

private def fieldAfterDetail : String := "
open Distill Distill.English

distill theorem field after a detail
  Let A and B be sets. Suppose x ∈ A. Then x ∈ A ∪ B and 1 = 1.
proof
  We show that x ∈ A ∪ B.
    Since x ∈ A, x ∈ A ∪ B.
  have h3 : x ∈ A ↔ A.mem x := Iff.rfl
  Then 1 = 1.
"

-- The same formula in a detail and in a step of the author, who means the field
run_cmd do
  let steps := (← stepsOf fieldAfterDetail "field_after_a_detail").flatMap withInside
  unless steps.any fun s => ((english s).splitOn "x ∈ A or x ∈ B").length > 1 do throwError "no detail in {steps.map english}"
  unless steps.any fun s => ((english s).splitOn "A.mem x").length > 1 do throwError "no field in {steps.map english}"

-- An author who writes about the field means the field.
run_cmd do
  for (text, name) in [("open Distill\ntheorem field {α : Type} (A : Set α) (x : α) : x ∈ A ↔ A.mem x := Iff.rfl", "field"),
      ("structure Space (α : Type) where\n  isOpen : (α → Prop) → Prop\ninstance : Membership (α → Prop) (Space α) where\n  mem T U := T.isOpen U\ntheorem s (T : Space Int) (U : Int → Prop) (h : T.isOpen U) : T.isOpen U := h", "s")] do
    let some d := (← translated text).declarations.find? (·.declName == name) | throwError "no {name}"
    let lean := (d.leanHeader?.map (·.source)).getD ""
    unless (lean.splitOn "A.mem").length > 1 || (lean.splitOn "T.isOpen").length > 1 do throwError "{name}: '{lean}'"

-- Facts that are only put together need no explanation.
run_cmd do
  let steps ← stepsOf evens "together"
  for step in steps do for detail in withInside step do
    unless detail.children.size ≤ 1 do throwError "{detail.children.map english}"

/-! ## A claim about objects that nobody has introduced -/

private def ofAnything : String := "
open Distill Distill.English

distill theorem of anything
  Let n be an integer. Then n = n.
proof
  If x ∈ A, then x ∈ A ∪ B.
  Suppose for contradiction that n ≠ n.
  Then n = n, which is a contradiction.
"

-- The statement has no universe, so there is none that the Lean of the step could name.
run_cmd do
  let some step := (← stepsOf ofAnything "of_anything")[0]? | throwError "no step"
  let lean := step.leanSource?.getD ""
  unless lean.startsWith "have h1 : ∀ (α : Type) (A : Set α) (x : α) (B : Set α), x ∈ A → x ∈ A ∪ B := by" do throwError lean

/-! ## Only what is used -/

private def parities : String := "
open Distill Distill.English

distill theorem parity
  Let a and b be integers. Suppose that it is not the case that (a is odd and b is odd) or (a is even and b is even). Then (a is odd and b is even) or (a is even and b is odd).
proof
  Then (a is odd and b is even) or (a is even and b is odd).
"

run_cmd do
  let steps ← stepsOf parities "parity"
  let lean := "\n".intercalate (steps.toList.map (·.leanSource?.getD ""))
  let has (s : String) := (lean.splitOn s).length > 1
  if has "exists_or" || has "at *" || !has "omega" then throwError lean

/-! ## A definition is a definition, wherever it is -/

-- Lean checks proofs on other threads, and what these add does not belong to the definition below them.
run_cmd do
  let above := "
open Distill Distill.English

distill lemma above
  If n is odd, then n^2 is odd.
proof
  Suppose that n is odd.
  Then by the definition of odd, there exists an integer k such that n = 2k + 1.
  Therefore n^2 = (2k+1)^2 = 4k^2+4k+1 = 2(2k^2+2k)+1 by arithmetic.
  Hence by the definition of odd, n^2 is odd.
"
  for async in [true, false] do
    let state := { Command.mkState (← getEnv) {} (Elab.async.set {} async) with infoState := { enabled := true } }
    let checked ← IO.processCommands (Parser.mkInputContext (above ++ triples.replace "open Distill Distill.English" "") "below") {} state
    let inspection ← inspectTreesWithMessages checked.commandState.infoState.trees.toArray checked.commandState.messages
    for name in ["pythagorean_triple", "primitive_pythagorean_triple"] do
      let some d := inspection.declarations.find? (·.declName == name) | throwError "no {name}"
      unless (d.leanHeader?.any (·.source.startsWith "@[distill_name")) do throwError "{name} has no Lean text of its own"

/-! ## Lean can print its own proofs -/

-- Distill reads the block after `by` itself, but it is Lean's block all the same.
/-- info: by omega -/
#guard_msgs in run_meta do logInfo m!"{← PrettyPrinter.ppTerm (← `(by omega))}"

end Distill.Tests.FoundProofs
