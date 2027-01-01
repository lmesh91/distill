import Distill
import Distill.Course

/-!
# What is known at a place in a proof

"You know" says what holds where the cursor is, and not what holds after the step around it. In an English proof it leaves out a fact that a later one makes
trivial, and nothing else. In Lean every fact is there, since a tactic can name it.
-/

namespace Distill.Tests.WhatIsKnown

open Lean Elab Command Meta Distill Distill.Core Distill.Informalize

private def definitions : String := "
open Distill Distill.English
distill def Pythagorean triple
  Let a, b, and c be integers.
  We say that a, b, and c form a Pythagorean triple if a^2 + b^2 = c^2.

distill def primitive Pythagorean triple
  Let a, b, and c be integers.
  We say that a, b, and c form a primitive Pythagorean triple if a, b, and c form a Pythagorean triple and there is no integer d > 1 such that d ∣ a and d ∣ b and d ∣ c.
"

private partial def said (text : RichText) : String := String.join <| text.toList.map fun
  | .text a | .code a => a
  | .math a _ => a
  | .atom _ children => said children

private def treesOf (text : String) : CommandElabM (Array InfoTree) := do
  let state := { Command.mkState (← getEnv) {} (Elab.async.set {} false) with infoState := { enabled := true } }
  let state ← IO.processCommands (Parser.mkInputContext text "known") {} state
  for m in state.commandState.messages.toList do
    if m.severity matches .error then throwError "{← m.data.toString}\nin{text}"
  return state.commandState.infoState.trees.toArray

/-- After the line that begins with `line`: these facts are shown in English, these are left out, and this is still to show. -/
private def atLine (text line : String) (shown left : List String) (goal : String) : CommandElabM Unit := do
  let lines := text.splitOn "\n"
  let some i := lines.findIdx? (·.trimAscii.startsWith line) | throwError "no line {line}"
  let state ← goalAtTrees (← treesOf text) i (lines[i]!).length
  let some after := state.goalsAfter[0]? | throwError "{line}: no goal"
  let facts (hidden : Bool) := (after.englishItems.toList.filter (·.isSuperseded == hidden)).map (said ·.text)
  unless (facts false, facts true, said after.targetEnglish) == (shown, left, goal) do
    throwError "{line}\nshown: {facts false}\nleft out: {facts true}\nto show: {said after.targetEnglish}"

/-! ## Inside of a step -/

private def inside : String := "
open Distill
theorem x (n : Int) (h : Even n) : Even (n + 2) ∧ 1 = 1 := by
  have h2 : Even (n + 2) := by
    have ⟨k, hk⟩ : ∃ k, n = 2 * k := h
    have h3 : n + 2 = 2 * (k + 1) := by
      omega
    exact ⟨k + 1, h3⟩
  exact ⟨h2, rfl⟩"

-- What the `have` proves is not known on its first line, but it is after its last one.
run_cmd atLine inside "have h2" ["n is an integer", "n is even"] [] "n + 2 is even"
run_cmd atLine inside "have h3" ["n and k are integers", "n is even", "n = 2 * k"] [] "n + 2 = 2 * (k + 1)"

/-- After the line that begins with `line`, this is left to show, one part after the other. -/
private def leftAt (text line : String) (goals : List String) : CommandElabM Unit := do
  let lines := text.splitOn "\n"
  let some i := lines.findIdx? (·.trimAscii.startsWith line) | throwError "no line {line}"
  let state ← goalAtTrees (← treesOf text) i (lines[i]!).length
  unless state.goalsAfter.toList.map (·.targetLean) == goals do throwError "{line}: {state.goalsAfter.map (·.targetLean)}"

-- Every part that a step leaves for the lines below it, and not only the first one
run_cmd leftAt "theorem x (P Q : Prop) (h : P) (h2 : Q) : P ∧ Q := by\n  constructor <;>\n    assumption" "constructor" ["P", "Q"]
run_cmd leftAt "theorem x (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by\n  cases h with\n  | inl h => exact .inr h\n  | inr h => exact .inl h" "cases" ["Q ∨ P", "Q ∨ P"]
run_cmd leftAt "theorem x (n : Nat) : 0 + n = n := by\n  induction n with\n  | zero => rfl\n  | succ n h => omega" "induction" ["0 + 0 = 0", "0 + (n + 1) = n + 1"]
run_cmd leftAt "theorem x (P Q : Prop) (h : P) (h2 : Q) : P ∧ Q := by\n  constructor\n  · exact h\n  · exact h2" "constructor" ["P", "Q"]
run_cmd leftAt "theorem x (P Q : Prop) (h : P) (h2 : Q) : P ∧ Q := by\n  have h3 : Q := by\n    skip\n    exact h2\n  exact ⟨h, h3⟩" "have" ["Q"]
-- The bracket at its end is no step.
run_cmd leftAt "theorem x (a b : Nat) (h : a = b) (h2 : b = 3) : a = 3 := by\n  rw [h,\n    h2]" "rw" []

/-! ## Which facts a later one makes trivial -/

private def leavesOut (binders : String) (expected : List Bool) : CommandElabM Unit := do
  let text := definitions ++ s!"\ntheorem facts {binders} : True := by\n  trivial"
  let env ← do
    let state := { Command.mkState (← getEnv) {} (Elab.async.set {} false) with infoState := { enabled := true } }
    let state ← IO.processCommands (Parser.mkInputContext text "facts") {} state
    for m in state.commandState.messages.toList do if m.severity matches .error then throwError "{← m.data.toString}"
    pure state.commandState.env
  let saved ← getEnv
  setEnv env
  try liftTermElabM do
    let some info := env.find? `facts | throwError "?"
    forallTelescope info.type fun xs _ => do
      let facts ← (← xs.filterM fun x => return (← isProp (← inferType x))).mapM (inferType ·)
      let found ← superseded facts
      unless found.toList == expected do throwError "{binders}: {found}"
  finally setEnv saved

-- "P or Q", once one of them is known, and "P", once "P and Q" is
run_cmd leavesOut "(P Q : Prop) (h : P ∨ Q) (hp : P)" [true, false]
run_cmd leavesOut "(P Q : Prop) (h : P ∨ Q) (hq : Q)" [true, false]
run_cmd leavesOut "(P Q : Prop) (hp : P) (hq : Q) (h : P ∧ Q)" [true, true, false]
run_cmd leavesOut "(P Q : Prop) (h : P ∧ Q) (hp : P) (hq : Q)" [true, false, false]
run_cmd leavesOut "(P Q : Prop) (h : P ∧ Q) (hp : P)" [false, false]
-- What comes before does not count: a sentence has said it again for a reason.
run_cmd leavesOut "(P Q : Prop) (hp : P) (h : P ∨ Q)" [false, false]
-- "There is a k with n = 2k", once such a k is known. Another equation is no example.
run_cmd leavesOut "(n : Int) (h : ∃ k, n = 2 * k) (k : Int) (hk : n = 2 * k)" [true, false]
run_cmd leavesOut "(n : Int) (h : ∃ k, n = 2 * k) (k : Int) (hk : n = 3 * k)" [false, false]
-- That P holds does not say that α has an element.
run_cmd leavesOut "(P Q : Prop) (h : ∃ _ : P, Q) (hq : Q)" [false, false]
run_cmd leavesOut "(α : Type) (P : Prop) (h : ∃ _ : α, P) (hp : P)" [false, false]
-- Each definition says more than the one before it.
run_cmd leavesOut "(a b c : Int) (h : a ^ 2 + b ^ 2 = c ^ 2) (h2 : pythagorean_triple a b c) (h3 : primitive_pythagorean_triple a b c)" [true, true, false]
run_cmd leavesOut "(a b c : Int) (h : a ^ 2 + b ^ 2 = c ^ 2) (h3 : primitive_pythagorean_triple b a c)" [false, false]
-- A word stays if only its definition was spelled out. Theorems are about the word.
run_cmd leavesOut "(n : Int) (h : Odd n) (k : Int) (hk : n = 2 * k + 1)" [false, false]
-- What does not follow by reading stays, however easy it is.
run_cmd leavesOut "(n : Int) (h : n > 0) (h2 : n > 1)" [false, false]
run_cmd leavesOut "(P Q : Prop) (hp : P) (h : ¬ (P ∧ Q)) (h2 : ¬ P)" [false, false, false]

end Distill.Tests.WhatIsKnown
