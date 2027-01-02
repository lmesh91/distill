import Distill
import Distill.Course
import Tests.Reasons

/-!
# What is only checked has the same verdict

The page asks Lean about the text of Code view after every edit, and nobody reads the answer, so it comes without steps and formulas (`onlyChecked?`). What each theorem
means and whether it is proved must be what the whole translation says, for files with every kind of gap. The page also shows a draft before everything is confirmed
(`draft?`), and `Distill.confirm` has to give what an answer without a draft would have said.
-/

namespace Distill.Tests.OnlyChecked

open Lean Elab Command Distill Distill.Core

private def verdicts (d : DocumentInspection) : List String :=
  s!"verified: {d.isVerified}, {(toJson d.accounting).compress}" :: d.declarations.toList.map fun d =>
    s!"{d.declName} ({d.role}) means {d.meaning?}: {(toJson d.verification).compress}"

private def sameVerdict (name text : String) : CommandElabM Bool := do
  let source := "\n".intercalate ((text.splitOn "\n").map fun l => if l.startsWith "import " then "" else l)
  let input := Parser.mkInputContext source name
  let state := { Command.mkState (← getEnv) {} (Elab.async.set {} false) with infoState := { enabled := true } }
  let checked ← IO.processCommandsIncrementally input {} state none
  let commands := CheckedCommand.allFrom input.fileMap checked.initialSnap
  let whole ← ({} : TranslatedDocument).update commands (first? := state.env)
  let only ← ({} : TranslatedDocument).update commands (first? := state.env) (isOnlyChecked := true)
  unless verdicts whole.inspection == verdicts only.inspection do
    throwError "[{name}] {verdicts whole.inspection}\n\nbut only checked: {verdicts only.inspection}"
  -- What was read by somebody is not taken for what is only checked, and the other way round.
  let again ← whole.update commands (first? := state.env) (isOnlyChecked := true)
  let back ← only.update commands (first? := state.env)
  let same (a b : TranslatedDocument) := (toJson a.inspection).compress == (toJson b.inspection).compress
  unless same again only && same back whole do throwError "[{name}] is taken from the other kind"
  -- A draft says nothing about what is checked, and once it is confirmed, it is the same as if nobody had seen a draft.
  let draft ← ({} : TranslatedDocument).update commands (first? := state.env) (isDraft := true)
  if draft.inspection.isVerified || draft.inspection.accounting.isVerified then throwError "[{name}] a draft is verified"
  unless same (← draft.confirm (first? := state.env)) whole do throwError "[{name}] is confirmed as something else"
  unless same (← draft.update commands (first? := state.env)) whole do throwError "[{name}] is translated in another way after a draft"
  -- The verdict comes first. It is the final one, and the Lean that comes after it changes nothing in it.
  let judged ← draft.judge (base? := state.env)
  unless verdicts judged.inspection == verdicts whole.inspection do throwError "[{name}] {verdicts judged.inspection}\n\nbut in the end: {verdicts whole.inspection}"
  unless same (← judged.confirm (first? := state.env)) whole do throwError "[{name}] is confirmed as something else after its verdict"
  unless same (← judged.update commands (first? := state.env)) whole do throwError "[{name}] is translated in another way after a verdict"
  return whole.inspection.isVerified

private partial def leanFiles (dir : System.FilePath) : IO (Array System.FilePath) := do
  (← dir.readDir).flatMapM fun entry => do
    if ← entry.path.isDir then leanFiles entry.path else return if entry.path.extension == some "lean" then #[entry.path] else #[]

/-- Lean keeps a command if only the space below it changes. The draft and its confirmation have to agree that nothing is left out there. -/
private def spaceBelow : CommandElabM Unit := do
  let state := { Command.mkState (← getEnv) {} (Elab.async.set {} false) with infoState := { enabled := true } }
  let read (text : String) := do
    let input := Parser.mkInputContext text "space"
    let checked ← IO.processCommandsIncrementally input {} state none
    return CheckedCommand.allFrom input.fileMap checked.initialSnap
  let before ← read "theorem a : 1 = 1 := rfl\ntheorem b : 2 = 2 := rfl"
  let after ← read "theorem a : 1 = 1 := rfl\n\n\ntheorem b : 2 = 2 := rfl"
  let some first := before[0]? | throwError "nothing is read"
  let after := after.mapIdx fun i c => if i == 0 then { c with state := first.state } else c
  let old ← ({} : TranslatedDocument).update before (first? := state.env)
  let draft ← old.update after (first? := state.env) (isDraft := true)
  unless (← draft.confirm (first? := state.env)).inspection.isVerified do throwError "the space below a command counts as something that Lean has not read"

run_cmd spaceBelow

/-- Gaps at every depth -/
private def gaps : List String := [
  "theorem a : 1 = 1 := by\n  have h : 2 = 2 := by\n    sorry\n  rfl",
  "theorem a : 1 = 1 := by\n  have h : 2 = 2 := by\n    have : 3 = 4 := by\n      sorry\n    rfl\n  rfl",
  "theorem a : 1 = 1 := have h : 2 = 3 := sorry; rfl",
  "theorem a : 1 = 1 ∧ 2 = 2 := ⟨rfl, by\n  have : 5 = 5 := by sorry\n  rfl⟩",
  "theorem a (h : p ∨ q) : q ∨ p := by\n  cases h with\n  | inl h => sorry\n  | inr h => exact Or.inl h",
  "example : 1 = 2 := by\n  sorry",
  "theorem a : 1 = 1 := by\n  exact foo",
  "axiom bad : 1 = 2\ntheorem a : 1 = 2 := bad",
  "theorem a : 1 = 2 := by\n  sorry\ntheorem b : 1 = 2 := a",
  "theorem a (n : Nat) : n + 0 = n := by\n  induction n with\n  | zero => rfl\n  | succ n ih => rfl",
  "open Distill Distill.English\ndistill lemma X\n  Let n be an integer. If n is even, then n^2 is even.\nproof\n  Suppose n is even. Then n = 2k for some integer k.\n  sorry",
  "open Distill Distill.English\ndistill lemma X\n  Let n be an integer. If n is even, then n^2 is even.\nproof\n  Suppose n is even. Then n = 2k for some integer k. So n^2 = 2(2k^2). Hence n^2 is even."]

/-- Steps that cannot be written as Lean: a notation of the author's has the name that a step has for a fact, or an option changes how Lean prints. The proofs are right, and so they are
verified, before the Lean is there and after it. The Lean says at that step that it is missing. -/
private def unsaid : List String := [
  "notation \"h1\" => (5 : Int)\ndistill theorem t\n  Let n be an integer. Then n(n + 1) is even.\nproof\n  Case 1: n is even. Hence n(n + 1) is even.\n  Case 2: n is odd. Then n + 1 is even. Hence n(n + 1) is even.",
  "notation \"h1\" => (5 : Int)\ndistill theorem t\n  Let n be an integer. Suppose that n + n = 0. Then n = 0.\nproof\n  Suppose for contradiction that n ≠ 0. Then n + n ≠ 0. This is a contradiction.",
  "notation \"hm\" => (5 : Int)\ndistill theorem t\n  Let n be an integer. Suppose n is even. Then n^2 is even.\nproof\n  Since n is even, n = 2k for some integer k. Let m = 2k^2. Then n^2 = 2m. Hence n^2 is even.",
  "set_option pp.coercions false\ndistill theorem t\n  Let n be an integer. Suppose n is even. Then n^2 is even.\nproof\n  Since n is even, n = 2k for some integer k. Let m = 2k^2. Then n^2 = 2m. Hence n^2 is even."]

private partial def leanOf (s : InteractiveStep) : List String := s.leanSource?.toList ++ s.children.toList.flatMap leanOf

run_cmd
  for text in unsaid, i in [0:unsaid.length] do
    let text := "open Distill Distill.Set Distill.English\n" ++ text
    unless ← sameVerdict s!"unsaid {i}" text do throwError "what is proved is not verified, because a step cannot be written as Lean:\n{text}"
    let inspection ← Reasons.inspect text
    let lean := inspection.declarations.toList.flatMap fun d => d.steps.toList.flatMap leanOf
    unless lean.any (·.startsWith Distill.Informalize.unsaidStep) do throwError "the Lean does not say that a step is missing:\n{lean}"

run_cmd
  let mut proved : Nat := 0
  for text in gaps, i in [0:gaps.length] do if ← sameVerdict s!"gap {i}" text then proved := proved + 1
  let files ← leanFiles "../tests/review"
  for file in files do if ← sameVerdict file.toString (← IO.FS.readFile file) then proved := proved + 1
  unless files.size > 30 && proved > 5 do throwError "{files.size} files, {proved} verified: this says too little"

end Distill.Tests.OnlyChecked
