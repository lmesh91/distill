import Distill
import Distill.Library.Sets

/-!
# Which translations are kept after an edit

Each test edits a document and undoes the edit. Lean checks the versions one after the other and
reuses its own results, as in the editor. After every edit, the document has to be the same as if it
had been translated from nothing, and only the expected declarations may be translated again.
-/

namespace Distill.Tests.KeptTranslations

open Lean Elab Command Distill Distill.Core

/-- A version of a document, as Lean and Distill remember it. -/
structure Version where
  lean : Lean.Elab.IncrementalState
  document : TranslatedDocument

private def advance (env : Environment) (source : String) (old? : Option Version := none) :
    IO Version := do
  let input := Parser.mkInputContext source "edited.lean"
  let state := { Command.mkState env {} (Elab.async.set {} true) with infoState := { enabled := true } }
  let lean ← IO.processCommandsIncrementally input {} state (old?.map (·.lean))
  let commands := CheckedCommand.allFrom input.fileMap lean.initialSnap
  let base : TranslatedDocument := (old?.map (·.document)).getD {}
  return { lean, document := ← base.update commands }

/-- The declarations that were translated for this version. -/
private def translated (version : Version) : List String :=
  (version.document.commands.filter (·.isNew)).toList.flatMap fun c =>
    (c.translation.declarations.map (·.declName)).toList

private def opening : String := "open Distill Distill.Set Distill.English\n"

/-- Go from `before` to `after`, where `forth` are translated again, and back, where `back` are. -/
def check (label before after : String) (forth : List String)
    (back : List String := forth) : CommandElabM Unit := do
  let env ← getEnv
  let mut version ← advance env (opening ++ before)
  for (source, expected, direction) in [(after, forth, "edit"), (before, back, "undo")] do
    version ← advance env (opening ++ source) version
    let found := translated version
    unless found == expected do
      throwError "{label} ({direction}): translated {found}, expected {expected}"
    let fresh ← advance env (opening ++ source)
    let stale := (toJson version.document.inspection).pretty
    let right := (toJson fresh.document.inspection).pretty
    unless stale == right do
      let differs := (stale.splitOn "\n").zip (right.splitOn "\n") |>.find? fun (a, b) => a != b
      throwError "{label} ({direction}): the document is not the same as when it is translated from \
        nothing. First difference: {differs}"

/-- Three theorems. `middle` uses `first`, and `last` does not. `above` comes first. -/
def three (above : String := "") (first : String := "theorem first (a b : Nat) (h : a = b) : b = a := by\n  exact h.symm")
    (between : String := "") (below : String := "") : String := s!"{above}
{first}
{between}
theorem middle (c d : Nat) (h : c = d) : d = c := by
  have k : d = c := first c d h
  exact k

theorem last (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  exact ⟨hp, hq⟩
{below}"

/-- The three of them. -/
def everything := ["first", "middle", "last"]

end Distill.Tests.KeptTranslations
