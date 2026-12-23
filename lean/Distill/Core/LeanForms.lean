import Distill.Core.Formula

/-!
# The Lean that is written for a move

Code view shows a move as a tactic. `lean_form` says which one, with slots for its parts:

    lean_form obtain "have ⟨{names}⟩ := {proof}"

A library whose readers are used to another tactic can prefer that:

    prefer_lean obtain "obtain ⟨{names}⟩ := {proof}"

What it prefers must leave the same goals, with the same names. A form can use any of the slots that
the first one has. The last library that is imported wins.
-/

namespace Distill.Core

open Lean Elab Command

structure LeanForm where
  name : Name
  form : String
  slots : List String
  deriving Inhabited

initialize leanFormExt : SimpleScopedEnvExtension LeanForm (NameMap LeanForm) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun m f => m.insert f.name f
  }

private def slotsIn (form : String) : List String :=
  (form.splitOn "{").drop 1 |>.map fun part => (part.splitOn "}").headD ""

/-- Say which Lean is written for a move, or for one kind of it. -/
syntax (name := leanFormCmd) (docComment)? "lean_form " ident str : command
/-- Write other Lean for a move than Distill does by itself. -/
syntax (name := preferLeanCmd) (docComment)? "prefer_lean " ident str : command

@[command_elab leanFormCmd, command_elab preferLeanCmd] def elabLeanForm : CommandElab := fun stx => do
  let name := stx[2].getId
  let some form := stx[3].isStrLit? | throwUnsupportedSyntax
  let known? := (leanFormExt.getState (← getEnv)).find? name
  let slots ← match known? with
    | none =>
      if stx.isOfKind ``preferLeanCmd then throwErrorAt stx[2] "no move is written with '{name}'"
      pure (slotsIn form)
    | some known =>
      if stx.isOfKind ``leanFormCmd then
        throwErrorAt stx[2] "'{name}' has a form already. Use `prefer_lean` to write something else"
      for slot in slotsIn form do
        unless known.slots.contains slot do
          throwErrorAt stx[3] "'{name}' has no part '{slot}', only {known.slots}"
      pure known.slots
  leanFormExt.add { name, form, slots }

/-- The Lean for a move, with its slots filled. -/
def writeLean (env : Environment) (name : Name) (slots : List (String × String) := []) : String :=
  match (leanFormExt.getState env).find? name with
  | some f => (say f.form (slots.map fun (slot, s) => (slot, { source := s }))).source
  | none => s!"-- {name}"

/-- The tactics of a step, with `intro x y` for `intro x` and `intro y`. -/
def joinIntros (tactics : Array String) : Array String := Id.run do
  let mut out := #[]
  for line in tactics do
    if let some last := out.back? then
      if last.startsWith "intro " && line.startsWith "intro " && !(last ++ line).contains '\n' then
        out := out.pop.push s!"{last} {(line.drop 6).toString}"
        continue
    out := out.push line
  return out

end Distill.Core
