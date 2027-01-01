import Distill.Course
-- Both take several GB, so one after the other.
import Tests.Accounting

/-!
# Good English becomes good Lean

`tests/course/triples-in-english.lean` is the second version, up to the theorem of primitive Pythagorean triples, as he typed it in the app: with cases, a claim for all
integers in place of "without loss of generality", and lines that are not indented evenly.

`tests/course/workshop-in-english.lean` are proofs from a first workshop on proofs, in the words of their author (Logan). Each step has to
be accepted without a warning, also where a step has to name what it uses, and `tests/course/workshop-in-lean.lean` is the Lean that they become. A person has
read that Lean and found that somebody could have written it. If a change makes it different, read it again before changing the file: a step
that begins to unfold definitions, or that names what it does not use, is worse than the one before.
-/

namespace Distill.Tests.GoodLean

open Lean Elab Command Distill Distill.Core

private def folder : System.FilePath := "../tests/course"

private def leanOf (preamble : String) (doc : DocumentInspection) : String :=
  let texts := doc.declarations.toList.map fun d =>
    let steps := d.steps.toList.filterMap (·.leanSource?) |>.flatMap (·.splitOn "\n")
    "\n".intercalate (d.leanText :: steps.map ("  " ++ ·))
  preamble ++ "\n" ++ "\n\n".intercalate texts ++ "\n"

private def preamble := "import Distill.Course\nset_option distill.stepSize \"small\"\nopen Distill Distill.English\n"

private unsafe def checkUnsafe : IO Unit := do
  let env ← importDistill #[`Distill, `Distill.Course]
  let read (file : String) : IO CheckedFile := do
    let checked ← checkFile env (folder / file)
    for m in checked.messages.toList do throw <| IO.userError (← m.toString)
    return checked
  for name in ["workshop", "triples"] do
    let lean := leanOf preamble (← (← read s!"{name}-in-english.lean").inspection)
    let file := folder / s!"{name}-in-lean.lean"
    if (← IO.getEnv "DISTILL_UPDATE").isSome then IO.FS.writeFile file lean
    unless lean == (← IO.FS.readFile file) do
      throw <| IO.userError s!"the Lean of {file} has changed. Read it, and if it is as good as it was, run this file with DISTILL_UPDATE=1:\n{lean}"
    -- It stands by itself.
    discard <| read s!"{name}-in-lean.lean"

@[implemented_by checkUnsafe] private opaque check : IO Unit

#eval check

end Distill.Tests.GoodLean
