import Distill

/-!
# Moves that can need more than the writer said

Naming an object that exists, contradiction, contraposition, cases, induction, and "without loss of
generality". Each proof here is read and checked, the Lean that Code view shows for it checks by
itself, and so does the English that Distill writes for it. A step that is wrong, or that needs
something Distill cannot prove, is reported where it is.
-/

namespace Distill.Tests.AskingMoves

open Lean Elab Command Distill Distill.Core

private structure Outcome where
  inspection : DocumentInspection
  /-- The errors and warnings, with their lines. The theorem starts at line 1. -/
  problems : List (Nat × String)

private def run (src : String) (opened := "Distill Distill.English") : CommandElabM Outcome := do
  let input := Parser.mkInputContext s!"open {opened}\n{src}" "moves.lean"
  let start := { Command.mkState (← getEnv) {} {} with infoState := { enabled := true } }
  let s := (← IO.processCommands input {} start).commandState
  let problems ← s.messages.toList.filter (·.severity != .information) |>.mapM fun m =>
    return (m.pos.line - 1, (← m.data.toString).trimAscii.toString)
  return { problems, inspection := ← inspectTreesWithMessages s.infoState.trees.toArray s.messages }

/-- What Code view shows. -/
private def leanView (d : InteractiveDecl) : String :=
  let lines := d.steps.toList.filterMap (·.leanSource?) |>.flatMap fun s =>
    (s.splitOn "\n").map ("  " ++ ·)
  let header := (d.leanHeader?.getD "").replace "@[distill_name " "-- @[distill_name "
  "\n".intercalate (header :: lines)

/-- The proof checks, and so do the Lean and the English that Distill writes for it. The Lean has
all of `contains` in it. -/
private def accept (name src : String) (contains : List String := []) : CommandElabM Unit := do
  let o ← run src
  unless o.problems.isEmpty do throwError "[{name}] {o.problems}\n{src}"
  let some d := o.inspection.declarations[0]? | throwError "[{name}] has no declaration"
  unless d.verification.status == .verified do throwError "[{name}] is {repr d.verification.status}"
  let lean := leanView d
  let again ← run lean "Distill"
  unless again.problems.isEmpty do throwError "[{name}] the Lean view: {again.problems}\n{lean}"
  for part in contains do
    unless lean.contains part do throwError "[{name}] the Lean view has no '{part}':\n{lean}"
  let english := d.fullEnglish?.getD ""
  let again ← run english
  unless again.problems.isEmpty do throwError "[{name}] in English: {again.problems}\n{english}\n{lean}"

/-- The proof has exactly one problem, at `line`, and the message starts with `message`. -/
private def reject (name src : String) (line : Nat) (message : String) : CommandElabM Unit := do
  let { problems, .. } ← run src
  match problems.filter (·.2 != "declaration uses `sorry`") with
  | [(l, m)] =>
    unless l == line && m.startsWith message do throwError "[{name}] line {l}: {m}"
  | _ => throwError "[{name}] {problems}"

/-! ## Objects that exist -/

run_cmd do
  accept "an element of a set" "theorem t {α : Type} (A B : Set α) (h : ∃ x, x ∈ A ∧ x ∈ B) : ∃ x, x ∈ B := by
  Choose x ∈ A such that x ∈ B.
  We claim that x = x works." ["obtain ⟨x, hxA, hxB⟩ := h"]
  accept "an even number" "theorem t (n : Nat) (h : ∃ k, n = 2 * k) : ∃ m, n = 2 * m := by
  Since ∃ k, n = 2 * k, we can choose k such that n = 2 * k.
  Take m = k.
  Therefore, n = 2 * m." ["obtain ⟨k,", "let m : Nat := k"]
  accept "after a claim" "theorem t {α : Type} (P Q : α → Prop) (h : ∀ x, P x → Q x) (k : ∃ x, P x) : ∃ y, Q y := by
  Let a be such an element.
  Since P a, we have that Q a.
  Take y = a.
  Therefore, Q y."
  accept "shown below" "theorem t (P : Nat → Prop) (h : P 7) : ∃ n, P n := by
  Choose m such that P m.
    Take m = 7.
    Therefore, P m.
  We claim that n = m works." ["obtain ⟨m,"]
  accept "the smallest" "theorem t : ∃ n : Nat, n + 2 = 5 := by
  We claim that n = 3 works."

run_cmd do
  reject "nothing exists" "theorem t (P : Nat → Prop) (h : ∀ n, P n) : P 1 := by
  Choose k such that ¬ P k.
  Therefore, P 1." 2 "This step needs a proof that"
  reject "wrong value" "theorem t : ∃ n : Nat, n + 2 = 5 := by
  We claim that n = 4 works." 2 "This step needs a proof that"
  reject "no such goal" "theorem t (P : Prop) (h : P) : P := by
  Take n = 4.
  Therefore, P." 2 "the goal P does not say that something exists"

end Distill.Tests.AskingMoves
