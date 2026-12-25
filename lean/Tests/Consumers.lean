import Distill

/-!
# Whoever uses a declaration cannot tell its language

Each declaration here is written in Lean and used below in a way that depends on everything about it: the order of its
arguments, how each is given, their names and default values. Its English takes its place, and then the Lean for that
English, and what is below still has to work. The uses were written for the original, and are not made by Distill.
-/

namespace Distill.Tests.Consumers

open Lean Meta Elab Command Distill Distill.Core

private def run (source : String) : CommandElabM (Array InteractiveDecl × List String) := do
  let cs := { Command.mkState (← getEnv) {} (Elab.async.set {} true) with infoState := { enabled := true } }
  let s ← IO.processCommands (Parser.mkInputContext ("open Distill Distill.Set Distill.English\nset_option warn.sorry false\n" ++ source) "consumers.lean") {} cs
  let errors ← (s.commandState.messages.toList.filter (·.severity == .error)).mapM (·.toString)
  let doc ← inspectTreesWithMessages s.commandState.infoState.trees.toArray s.commandState.messages
  return (doc.declarations, errors)

/-- What is before the declaration, its header, its proof if it has one, and what uses it. -/
private def declarations : List (String × String × String × String) := [
  ("", "theorem aa (a : Nat) (p : Int) (b : Nat) : a + b = a + b := by", "rfl", "example : 1 + 3 = 1 + 3 := aa 1 2 3"),
  ("", "theorem aa (a : Nat) (p : Bool) (b : Nat) : (a, p, b) = (a, p, b) := by", "rfl", "example : (1, true, 2) = (1, true, 2) := aa 1 true 2"),
  ("", "theorem aa ⦃n : Nat⦄ (h : n = 0) : n = 0 := by", "exact h", "example : ∀ ⦃n : Nat⦄, n = 0 → n = 0 := aa\nexample : 0 = 0 := aa rfl"),
  ("", "theorem aa (n : Nat := 0) : n = n := by", "rfl", "example : 0 = 0 := aa"),
  ("", "theorem aa (h : 1 < n) (n' : Nat) (k : n < n') : 1 < n' := by", "omega", "example : 1 < 3 := aa (n := 2) (by decide) 3 (by decide)"),
  ("", "theorem aa (n : Nat) {α : Type} (x : α) : (n, x) = (n, x) := by", "rfl", "example : (1, 'a') = (1, 'a') := @aa 1 Char 'a'"),
  ("", "theorem aa {α : Type u} [DecidableEq α] (x y : α) : x = y ∨ x ≠ y := by", "exact Decidable.em _",
    "example : 1 = 2 ∨ 1 ≠ 2 := aa 1 2\nexample : 1 = 2 ∨ 1 ≠ 2 := @aa Nat inferInstance 1 2"),
  ("variable (k : Nat) {m : Nat}", "theorem aa (h : k < m) : k ≤ m := by", "omega", "example : 1 ≤ 2 := aa 1 (by decide)"),
  ("", "/-- Two sums. -/\n@[simp] protected theorem Foo.aa (z : Int) (n : Nat) (h : n = 0) : z + n = z := by", "omega",
    "example : (5 : Int) + (0 : Nat) = 5 := Foo.aa 5 0 rfl\nexample : (5 : Int) + (0 : Nat) = 5 := by simp only [Foo.aa]"),
  ("", "def aa (a : Nat) (p : Int) (b : Nat) : Int := a + p - b", "", "example : aa 1 2 3 = 0 := by decide"),
  ("", "def aa {n : Nat} (h : n = n) : Nat := n + 1", "", "example : aa (n := 3) rfl = 4 := rfl"),
  ("", "structure aa where\n  low : Nat\n  high : Nat := 7", "", "example : ({ low := 1 } : aa).high = 7 := rfl\nexample : (aa.mk 1 2).low = 1 := rfl"),
  ("", "class aa (M : Type) where\n  op : M → M → M", "", "instance : aa Nat := ⟨Nat.add⟩\nexample : aa.op 1 2 = 3 := rfl"),
  ("", "structure aa (f : α → α) : Prop where\n  h : ∀ x, f x = x", "", "example : aa (fun x : Nat => x) := ⟨fun _ => rfl⟩"),
  ("", "inductive aa where | yes | no", "", "example : aa.ctorIdx .no = 1 := rfl"),
  ("", "@[reducible] def aa (n : Nat) : Prop := 0 < n", "", "example (h : 0 < 3) : aa 3 := by with_reducible exact h"),
  -- "Let G be a group" is one of the two things that are known of `G`.
  ("class Grp (G : Type u) extends Mul G, One G where\n  one_mul (a : G) : 1 * a = a\nclass Small (G : Type u) : Prop where\n  small : ∃ x : G, ∀ y, y = x\n\
    distill noun Grp \"group\"\ndistill noun Small \"small type\"",
    "theorem aa {G : Type u} [Grp G] [Small G] (g : G) (h : g = 1) : g * g = 1 := by", "rw [h, Grp.one_mul]",
    "example [Grp α] [Small α] : (1 : α) * 1 = 1 := aa 1 rfl")]

private def isIt (d : InteractiveDecl) : Bool := d.declName == "aa" || d.declName.endsWith ".aa"

run_cmd do
  let mut wrong := #[]
  let mut exact := 0
  for (before, header, proof, use) in declarations do
    let proof := if proof.isEmpty then "" else s!"\n  {proof}"
    let document (text : String) := s!"{before}\n{text}{proof}\n{use}\n"
    let (found, errors) ← run (document header)
    unless errors.isEmpty do throwError "{header}\n{errors}"
    let some d := found.find? isIt | throwError "nothing in {header}"
    match d.englishHeader? with
    | some (.exact _ said) =>
      exact := exact + 1
      let text := (d.leanDetails?.elim "" (· ++ "\n")) ++ said.source ++ (if proof.isEmpty then "" else "\nproof")
      let (found', errors) ← run (document text)
      unless errors.isEmpty do wrong := wrong.push s!"{header}\nis not used like\n{text}\n{errors}"
      let some d' := found'.find? isIt | throwError "nothing in {text}"
      if d'.meaning? != d.meaning? then wrong := wrong.push s!"{header}\nmeans something else than\n{text}"
      let some lean := d'.leanHeader? | wrong := wrong.push s!"no Lean for\n{text}"
      let (_, errors) ← run (document lean.source)
      unless errors.isEmpty do wrong := wrong.push s!"{header}\nis not used like\n{lean.source}\n{errors}"
    | some s => wrong := wrong.push s!"{header}\ncannot be replaced by\n{s.text}"
    | none => wrong := wrong.push s!"no English for {header}"
  unless wrong.isEmpty do throwError "{exact} of {declarations.length}\n\n{"\n\n".intercalate wrong.toList}"

end Distill.Tests.Consumers
