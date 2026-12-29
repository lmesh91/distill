import Distill.Course
import Tests.Reasons

/-!
# Good English becomes good Lean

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

/-- What a file says after its preamble. -/
private def bodyOf (file : String) : CommandElabM String := do
  let text ← IO.FS.readFile (folder / file)
  unless text.startsWith preamble do throwError "{file} does not begin with\n{preamble}"
  return (text.drop preamble.length).toString

private def withoutImport := (preamble.splitOn "\n" |>.drop 1 |> "\n".intercalate)

run_cmd do
  let (english, messages) ← Reasons.inspectWithMessages (withoutImport ++ (← bodyOf "workshop-in-english.lean"))
  for m in messages.toList do throwError "{← m.toString}"
  let lean := leanOf preamble english
  let file := folder / "workshop-in-lean.lean"
  if (← IO.getEnv "DISTILL_UPDATE").isSome then IO.FS.writeFile file lean
  unless lean == (← IO.FS.readFile file) do
    throwError "the Lean of the workshop has changed. Read it, and if it is as good as it was, run this file with DISTILL_UPDATE=1:\n{lean}"
  -- It stands by itself.
  discard <| Reasons.inspect (withoutImport ++ (← bodyOf "workshop-in-lean.lean"))

end Distill.Tests.GoodLean
