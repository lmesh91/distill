import Tests.SharedNamesLib
import Tests.SharedNamesOtherLib

/-!
# One name for several things

Libraries that do not know each other use the same words: a set and a function can both be
bounded. The step decides which is meant, and Distill asks when it cannot tell.
-/

namespace Distill.Tests.SharedNames

open Lean Elab Command Distill Distill.Core

private def errorsOf (lines : List String) : CommandElabM (List String × DocumentInspection) := do
  let src := "\n".intercalate ("open Distill Distill.English Distill.Tests.SharedNames" :: lines)
  let cs := { Command.mkState (← getEnv) {} (Elab.async.set {} true) with infoState := { enabled := true } }
  let s ← IO.processCommands (Parser.mkInputContext src "shared.lean") {} cs
  let msgs := s.commandState.messages
  let errors ← (msgs.toList.filter (·.severity == .error)).mapM (·.data.toString)
  return (errors, ← inspectTreesWithMessages s.commandState.infoState.trees.toArray msgs)

private def expect (cond : Bool) (msg : String) : CommandElabM Unit :=
  unless cond do throwError msg

run_cmd expect ((findByPhrase (← getEnv) "bounded").size == 2) "both meanings must be registered"

-- The same words mean the property of sets in one proof, and of functions in the other.
run_cmd do
  let (errors, insp) ← errorsOf [
    "distill theorem a bounded set", "  Let A : Set Nat.", "  Suppose that BoundedSet A.",
    "  Then ∃ b, ∀ x, x ∈ A → x ≤ b.", "proof",
    "  Since BoundedSet A, ∃ b, ∀ x, x ∈ A → x ≤ b by the definition of bounded.", "",
    "distill theorem a bounded function", "  Let f : Nat → Nat.", "  Suppose that BoundedFunction f.",
    "  Then ∃ b, ∀ n, f n ≤ b.", "proof",
    "  Since BoundedFunction f, ∃ b, ∀ n, f n ≤ b by the definition of bounded."]
  expect errors.isEmpty s!"the step must decide what 'bounded' means: {errors}"
  expect (insp.declarations.all (·.verification.status == .verified)) "both must verify"
  let hovered := insp.declarations.map fun d => (toJson d.steps[0]!.text).compress
  expect ((hovered[0]!.splitOn "SharedNames.BoundedSet").length > 1) s!"hover: {hovered[0]!}"
  expect ((hovered[1]!.splitOn "SharedNames.BoundedFunction").length > 1) s!"hover: {hovered[1]!}"

-- Neither meaning, or no way to tell, is an error that names both.
run_cmd do
  let (errors, _) ← errorsOf [
    "distill theorem t", "  Let P be a proposition.", "  Suppose that P.", "  Then P.", "proof",
    "  Since P, P by the definition of bounded.",
    "distill theorem u", "  Let X be a collection.", "  Then X = X.", "proof", "  Proof omitted."]
  let all := "\n".intercalate errors
  for part in ["'bounded' can mean", "'collection' can mean", "SharedNames.BoundedSet or",
      "SharedNames.ListCollection"] do
    expect ((all.splitOn part).length > 1) s!"missing '{part}' in:\n{all}"

-- What a file names itself comes before what it imports.
run_cmd do
  let (errors, _) ← errorsOf [
    "@[distill_name bounded] def Small (n : Nat) : Prop := n ≤ 3",
    "distill theorem t", "  Let n be a natural number.", "  Suppose that Small n.", "  Then n ≤ 3.",
    "proof", "  Since Small n, n ≤ 3 by the definition of bounded."]
  expect errors.isEmpty s!"a file's own name must win: {errors}"

-- `⊆` between lists is not the subset relation on sets.
run_cmd do
  let (errors, insp) ← errorsOf [
    "theorem t (a b : List Nat) (h : ∀ x, x ∈ a → x ∈ b) : a ⊆ b := by", "  intro x hx",
    "  exact h x hx"]
  let english := (insp.declarations[0]!.fullEnglish?).getD ""
  expect (errors.isEmpty && (english.splitOn "definition of subset").length == 1)
    s!"lists are not sets: {errors}\n{english}"

end Distill.Tests.SharedNames
