import Distill

/-!
# `example`

An `example` has no name that Lean remembers, so where it is and what proves it is known from what was written.
Every one that proves something has English of its own, and its header and its proof are where they are written.
-/

namespace Distill.Tests.Examples

open Lean Elab Command Distill Distill.Core

/-- What is written, its header and its proof (nothing for one proof for each pattern), and the first line of the
English proof. -/
private def cases : List (String × String × String × String) := [
  ("example : True := by trivial", "example : True := by", "trivial", "Therefore, True."),
  ("example : True := trivial", "example : True :=", "trivial", "Therefore, True."),
  ("example : 1 + 1 = 2 := by\n  rfl", "example : 1 + 1 = 2 := by", "rfl", "Therefore, 1 + 1 = 2."),
  ("/-- Words. -/\nexample (x : Nat) : x = x := rfl", "/-- Words. -/\nexample (x : Nat) : x = x :=", "rfl",
    "Therefore, x = x."),
  ("example (P Q : Prop) (h : P ∧ Q) : Q ∧ P := ⟨h.2, h.1⟩ -- a comment", "example (P Q : Prop) (h : P ∧ Q) : Q ∧ P :=",
    "⟨h.2, h.1⟩", "Since P and Q, Q and P."),
  ("example (P Q : Prop) (h : P ∧ Q) : Q ∧ P := ⟨by exact h.2, h.1⟩", "example (P Q : Prop) (h : P ∧ Q) : Q ∧ P :=",
    "⟨by exact h.2, h.1⟩", "Since P and Q, Q and P."),
  ("example : ∀ n : Nat, n + 0 = n\n  | 0 => rfl\n  | n + 1 => rfl", "example : ∀ n : Nat, n + 0 = n\n  | 0 => rfl\n  | n + 1 => rfl",
    "", "Let n be a natural number."),
  ("example : 1 = 2 := sorry", "example : 1 = 2 :=", "sorry", "Proof omitted.")]

private def inspect (src : String) : CommandElabM DocumentInspection := do
  let cs := { Command.mkState (← getEnv) {} (Elab.async.set {} true) with infoState := { enabled := true } }
  let s ← IO.processCommands (Parser.mkInputContext src "examples.lean") {} cs
  inspectTreesWithMessages s.commandState.infoState.trees.toArray s.commandState.messages

private def textAt (src : String) (s : RpcSpan) : String :=
  let fm := src.toFileMap
  let at_ (line char : Nat) := fm.lspPosToUtf8Pos { line, character := char }
  String.Pos.Raw.extract src (at_ s.startLine s.startChar) (at_ s.endLine s.endChar)

run_cmd do
  -- Alone, and with another one before it on the same line.
  for before in ["", "example : 2 = 2 := rfl "] do
    for (src, header, proof, english) in cases do
      -- Lean itself does not take this: `rfl` would be to the left of its `example`.
      if !before.isEmpty && src.contains '\n' then continue
      let all := before ++ src
      let ds := (← inspect all).declarations
      unless ds.size == (if before.isEmpty then 1 else 2) do throwError "{ds.size} declarations in\n{all}"
      let d := ds.back!
      let header' := d.headerSpan?.elim "" (textAt all)
      let proof' := d.bodySpan?.elim "" (textAt all)
      unless header' == header && proof' == proof do throwError "of\n{all}\nthe header is\n{header'}\nand the proof\n{proof'}"
      let full := d.fullEnglish?.getD ""
      let said := ((full.splitOn "\nproof\n").getLastD "").splitOn "\n" |>.map (·.trimAscii.toString)
      unless said.head? == some english do throwError "the proof of\n{all}\nis\n{full}"

-- An object that is given as an example is no proof.
run_cmd do
  let ds := (← inspect "example : Nat := 3\nexample (n : Nat) : Fin (n + 1) := 0").declarations
  unless ds.isEmpty do throwError "a number was translated as a proof"

-- Each has an id of its own, and so has each of its steps, so that no edit of one is taken for one of another.
run_cmd do
  let ds := (← inspect "example (P : Prop) (h : P) : P ∧ True := by\n  constructor\n  exact h\n  trivial\nexample : True := by trivial\nexample : True := by trivial\ntheorem twice : True := by trivial\ntheorem twice : 1 = 1 := by rfl").declarations
  let rec stepIds (s : InteractiveStep) : List String := s.id :: s.children.toList.attach.flatMap fun ⟨c, _⟩ => stepIds c
  let ids := ds.toList.flatMap fun d => d.id :: d.steps.toList.flatMap stepIds
  unless ds.size ≥ 4 && ids.eraseDups == ids do throwError "{ids}"

end Distill.Tests.Examples
