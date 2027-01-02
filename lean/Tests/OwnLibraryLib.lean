import Distill

/-!
# Distill's own library reads like a textbook

The files of the library and of the course are Lean, with the words for their definitions in commands below them. A reader sees sentences: each definition with its
words, and each proof explained.
-/

namespace Distill.Tests.OwnLibrary

open Lean Distill Distill.Core

private partial def plain (parts : RichText) : String :=
  String.join (parts.toList.map fun
    | .text s | .math s _ | .code s => s
    | .atom _ children => plain children)

private partial def leftInLean (steps : Array InteractiveStep) : Array String :=
  steps.flatMap fun step => (if step.kind == .opaque || step.kind == .explanationUnavailable then #[step.englishSource?.getD ""] else #[]) ++ leftInLean step.children

private unsafe def problemsUnsafe (files : List String) (expected : List (String × String)) : IO (Array String) := do
  let env ← importDistill
  let imported ← IO.mkRef ({} : Imported)
  let mut out := #[]
  let mut said : Std.HashMap String String := {}
  for file in files do
    let inspection ← (← checkFile env (← IO.FS.realPath s!"Distill/{file}.lean") (some imported)).inspection
    if inspection.declarations.isEmpty then out := out.push s!"{file}: nothing was read"
    for d in inspection.declarations do
      let text := plain (d.statement?.getD #[])
      said := said.insert d.declName text
      if d.role == "definition" && (text.startsWith "Define " || (text.splitOn ":=").length > 1) then out := out.push s!"{d.declName} is said as Lean: {text}"
      for step in leftInLean d.steps do out := out.push s!"{d.declName}: no explanation for {step}"
      if d.declName.startsWith "Distill.«noun proper subset" then out := out.push "what belongs to a definition is said again"
      if d.declName.endsWith "elabSetFrom" then out := out.push "a program is no definition"
  for (name, sentence) in expected do
    unless said[name]? == some sentence do out := out.push s!"{name}:\n  {said[name]?}\n  {sentence}"
  return out

@[implemented_by problemsUnsafe]
private opaque problems (files : List String) (expected : List (String × String)) : IO (Array String)

/-- Everything in these files is said in sentences, and some of it in these words. The formulas are here as Lean writes them: a reader sees 𝒫(A) and {f(x) | x ∈ A}. -/
def check (files : List String) (expected : List (String × String)) : IO Unit := do
  let found ← problems files expected
  unless found.isEmpty do throw <| IO.userError ("\n".intercalate found.toList)

end Distill.Tests.OwnLibrary
