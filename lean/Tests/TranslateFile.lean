import Distill
import Survey.Prose

/-!
# Translating a file outside the editor

`checkFile` has to give the same commands as the editor has, for a file that imports `Distill`, for
one that does not, and for one that `Distill` itself imports.
-/

namespace Distill.Tests.TranslateFile

open Lean Elab Command Distill Distill.Core

private def plain : String := "\
theorem swap (p q : Prop) (h : p ∧ q) : q ∧ p := by
  exact ⟨h.2, h.1⟩

theorem hidden (a b : Nat) (h : 0 = 1) : b = a := by
  exact Nat.noConfusion h
"

private def expect (cond : Bool) (message : String) : IO Unit :=
  unless cond do throw <| IO.userError message

private unsafe def inspectText (env : Environment) (text : String) : IO (CheckedFile × DocumentInspection) :=
  IO.FS.withTempFile fun handle path => do
    handle.putStr text
    handle.flush
    let file ← checkFile env path
    return (file, ← file.inspection)

private unsafe def test : IO Unit := do
  let env ← importDistill
  let (file, inspection) ← inspectText env plain
  expect (!file.messages.hasErrors) "a file without `import Distill` has to be checked"
  let #[swap, hidden] := inspection.declarations
    | throw <| IO.userError s!"expected two declarations: {inspection.declarations.map (·.declName)}"
  expect (swap.verification.status == .verified && !(allSteps swap.steps).any (·.isUnexplained))
    "`swap` has to be explained"
  expect (!(allSteps hidden.steps).any (·.isUnexplained)) "`noConfusion` has no words, and what it rests on is said"
  -- The same file with the import says the same, one line further down.
  let (_, imported) ← inspectText env ("import Distill\n" ++ plain)
  expect (imported.declarations.map (·.fullEnglish?) == inspection.declarations.map (·.fullEnglish?))
    "importing Distill must not change the translation"
  expect (imported.declarations.map (·.span.startLine) == #[1, 4]) "the lines are those of the file"
  -- `Survey.Prose` is not among the imports of `Distill`.
  let (_, other) ← inspectText env ("import Survey.Prose\n" ++ plain ++ "\n#check Survey.shorten\n")
  expect (other.declarations.map (·.fullEnglish?) == inspection.declarations.map (·.fullEnglish?))
    "a file with imports of its own has to be translated"
  let (broken, _) ← inspectText env "theorem wrong : 1 = 2 := by rfl"
  expect broken.messages.hasErrors "Lean's errors have to be reported"
  -- One of Lean's own files, whose names `Distill` already imports.
  let path := (← findSysroot) / "src" / "lean" / "Init" / "Data" / "Function.lean"
  let library ← checkFile env path
  expect (!library.messages.hasErrors) "a file of the library must not clash with itself"
  expect ((← library.inspection).declarations.any (·.declName == "Function.curry_uncurry"))
    "the declarations of a library file have to be found"

#eval test

end Distill.Tests.TranslateFile
