import Tests.CodeViewLib
import Distill.Informalize.ShownLean

/-!
# What the gate for the shown Lean lets through

`Informalize/ShownLean.lean` runs the Lean that a step has written, where the step began. Here it is given texts that are wrong in one way each.
-/

namespace Distill.Tests.ShownLean

open Lean Elab Command Meta Distill Distill.Core Distill.Informalize

/-- The first step of `proof`, and what the gate says about `text` in the place of what is written for it. -/
private def through (statement proof text : String) : CommandElabM (Option Informalize.ShownLean) := do
  let source := s!"open Distill Distill.Set Distill.English\n{statement} := by\n  {proof}\n"
  let state := { Command.mkState (← getEnv) {} (Elab.async.set {} true) with infoState := { enabled := true } }
  let s ← liftIO <| IO.processCommands (Parser.mkInputContext source "gate.lean") {} state
  if s.commandState.messages.hasErrors then throwError "{← s.commandState.messages.toList.mapM (·.toString)}"
  for tree in s.commandState.infoState.trees do
    for step in ← extractAtomicSteps tree (FileMap.ofString source) do
      return ← liftIO <| shownLean? step.ctx step.mctxBefore step.mctxAfter step.goalsBefore step.goalsAfter text
  throwError "there is no step in {proof}"

run_cmd do
  let mut wrong := #[]
  let claim := ("theorem t (a b : Int) (h : a = 1) (k : b = 2) : a + b = 3", "have h1 : a = 1 := h\n  omega")
  for (what, statement, proof, text, expected?) in [
      ("the same", claim.1, claim.2, "have h1 : a = 1 := h", some "have h1 : a = 1 := h"),
      ("another way to it", claim.1, claim.2, "have h1 : a = 1 := by omega", some "have h1 : a = 1 := by omega"),
      ("more than it needs", claim.1, claim.2, "have h0 := k\nhave h1 : a = 1 := h", some "have h0 := k\nhave h1 : a = 1 := h"),
      -- What is wrong is written out from the proof that was found.
      ("another name", claim.1, claim.2, "have h2 : a = 1 := h", some "have h1 : "),
      ("another claim", claim.1, claim.2, "have h1 : b = 2 := k", some "have h1 : "),
      ("no Lean", claim.1, claim.2, "have h1 a = 1 := h", some "have h1 : "),
      ("a name that is not there", claim.1, claim.2, "have h1 : a = 1 := h7", some "have h1 : "),
      ("too much", claim.1, claim.2, "omega", some "have h1 : "),
      ("too little", "theorem t (a : Int) (h : a = 1) : a = 1", "exact h", "have h1 := h", some "exact "),
      ("another thing to show", claim.1, claim.2, "have h1 : a = 1 := h\nexfalso", some "have h1 : "),
      ("no proof", claim.1, claim.2, "have h1 : a = 1 := sorry", some "have h1 : "),
      ("other numbers", "theorem t (a : Int) : (1 : Int) + 1 = 2", "have h1 : (1 : Int) + 1 = 2 := rfl\n  exact h1", "have h1 : 1 + 1 = 2 := rfl", some "have h1 : "),
      ("another value", "theorem t : ∃ n : Int, n > 5", "let n : Int := 6\n  exact ⟨n, by decide⟩", "let n : Int := 7", none),
      ("not equal, in other words", "theorem t (a : Int) (h : ¬a = 1) : a ≠ 1 ∧ True", "have h1 : a ≠ 1 := h\n  exact ⟨h1, trivial⟩", "have h1 : ¬a = 1 := h", some "have h1 : ¬a = 1 := h"),
      ("a guess", "theorem t (a : Int) (h : a = 1) : 1 = a", "exact h.symm", "assumption", some "exact ")] do
    let found := (← through statement proof text).map (·.text)
    let isExpected := match found, expected? with
      | some found, some expected => found.startsWith expected && (found == text) == (expected == text)
      | none, none => true
      | _, _ => false
    unless isExpected do wrong := wrong.push s!"{what}: {found}"
  -- A fact that is taken apart is gone in Lean, and in English it is still known.
  let cases ← through "theorem t (P Q : Prop) (h : P ∨ Q) : Q ∨ P" "have h' := h\n  exact h.symm" "have h' := h\nrcases h with a | a"
  if cases.isSome && (cases.get!.text.splitOn "rcases").length > 1 then wrong := wrong.push s!"two goals for one: {cases.get!.text}"
  unless wrong.isEmpty do throwError ("\n".intercalate wrong.toList)

run_cmd below "open Distill Distill.Set Distill.English\nset_option linter.unusedVariables false\n" do
  let source := "distill theorem t\n  Let A, B and C be sets.\n  Suppose that A ⊆ B.\n  Then A ∪ C ⊆ B ∪ C.\nproof
  Let x ∈ A ∪ C.\n  Since x ∈ A ∪ C, we consider two cases.\n  Case 1: x ∈ A.\n    Then x ∈ B.\n    "
  let rest := "Hence x ∈ B ∪ C.\n  Case 2: x ∈ C.\n    Hence x ∈ B ∪ C."
  for (what, more, keeps) in [("not named again", "", false), ("named again", "Since x ∈ A ∪ C, x ∈ C or x ∈ A.\n    ", true)] do
    if let some problem ← codeViewProblem? (← read) (source ++ more ++ rest) then throwError "{what}: {problem}"
    let lean ← codeViewOf (← read) (source ++ more ++ rest)
    unless ((lean.splitOn "rcases id ").length > 1) == keeps do throwError "{what}:\n{lean}"

/-! ## "Suppose for contradiction that a ≠ b"

Lean writes ¬a = b for what is supposed then. The step was left out of Code view without a word, and the page still said "Verified". -/

run_cmd below "open Distill Distill.Set Distill.English\nset_option linter.unusedVariables false\n" do
  for (statement, suppose, rest) in [
      ("Let n be an integer.\n  Suppose that n + n = 0.\n  Then n = 0.", "n ≠ 0", "Then n + n ≠ 0."),
      ("Let n be an integer.\n  Suppose that n + n = 0.\n  Then n = 0.", "it is not the case that n = 0", "Then n + n ≠ 0."),
      ("Let A be a set.\n  Let x, y ∈ A.\n  Suppose that x = y.\n  Then y = x.", "y ≠ x", "Then x ≠ y.")] do
    let source := s!"distill theorem t\n  {statement}\nproof\n  Suppose for contradiction that {suppose}.\n  {rest}\n  This is a contradiction."
    let found ← (← read).messagesOf source
    unless found.isEmpty do throwError "{suppose}: {found}"
    if let some problem ← codeViewProblem? (← read) source then throwError "{suppose}: {problem}"

end Distill.Tests.ShownLean
