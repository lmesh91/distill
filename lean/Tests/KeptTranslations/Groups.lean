import Tests.KeptTranslationsLib

/-!
# One definition that is made by several commands

Whether the commands above a class belong to its definition is decided again after each edit, also if only something between them changed,
or something below.
-/

namespace Distill.Tests.KeptTranslations

private def ring (between : String := "") (below : String := "") := s!"class Ops (R : Type u) where
  add : R → R → R
{between}instance [Ops R] : Add R := ⟨Ops.add⟩
class Ring' (R : Type u) extends Ops R where
  add_comm : ∀ a b : R, a + b = b + a
{below}theorem t [Ring' R] (a b : R) : a + b = b + a := by exact Ring'.add_comm a b
"

#eval check "a comment between the parts" (ring) (ring (between := "-- This is important.\n")) ["Ring'"] ["Ring'"]

#eval check "text that Lean cannot read" (ring) (ring (between := "foo bar\n")) ["Ring'"] ["Ring'"]

#eval check "something below that names what is hidden" (ring)
  (ring (below := "theorem o [Ops R] (a : R) : a = a := by rfl\n")) ["o", "t"] ["t"]

open Lean Elab Command in
run_cmd do
  let seen (source : String) : CommandElabM (Array String) := do
    let state := { Command.mkState (← getEnv) {} {} with infoState := { enabled := true } }
    let s := (← IO.processCommands (Parser.mkInputContext source "t.lean") {} state).commandState
    return (← Distill.inspectTreesWithMessages s.infoState.trees.toArray s.messages (← getEnv)).declarations.map (·.declName)
  unless (← seen ring) == #["Ring'", "t"] do throwError "{← seen ring}"
  -- It would be lost if this were one definition.
  unless (← seen (ring (between := "foo bar IMPORTANT\n"))).contains "Ops" do throwError "the text is not on the page"

end Distill.Tests.KeptTranslations
