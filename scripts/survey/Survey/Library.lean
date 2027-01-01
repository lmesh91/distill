import Distill
import Survey.Prose

/-!
# How much of Lean's own library is explained

Each file is checked again from its source and translated by `Distill.checkFile`, as with
`lake exe distill`.
-/

open Lean Elab Distill Distill.Core

namespace Survey

/-- The files that are surveyed when none are named, relative to `src/lean` in Lean's folder. -/
def libraryFiles : Array String := #[
  "Init/Core.lean", "Init/PropLemmas.lean", "Init/Classical.lean",
  "Init/Data/Function.lean", "Init/Data/Prod.lean",
  "Init/Data/Nat/Basic.lean", "Init/Data/Nat/Dvd.lean", "Init/Data/Nat/Gcd.lean",
  "Init/Data/Int/Lemmas.lean", "Init/Data/Int/Order.lean",
  "Init/Data/Option/Lemmas.lean", "Init/Data/List/Sublist.lean", "Init/Data/List/Pairwise.lean",
  "Init/Data/Array/Lemmas.lean", "Init/Data/Order/Lemmas.lean"]

/-- A step that Distill showed as Lean. -/
structure Unexplained where
  kind : String
  theoremName : String
  source : String

/-- A declaration, and what Distill made of it. -/
structure Entry where
  name : String
  line : Nat
  /-- The keyword: `theorem`, `def`, `structure`, `instance`, … -/
  keyword : String
  /-- Lean accepted it. -/
  compiles : Bool
  /-- Distill returned it at all. -/
  found : Bool := false
  steps : Nat := 0
  unexplained : Array Unexplained := #[]
  /-- Its statement or header has no Lean syntax in it. -/
  headerReads : Bool := false
  /-- No step has Lean syntax in a formula. -/
  stepsRead : Bool := false
  english : String := ""
  source : String := ""

def Entry.isTheorem (e : Entry) : Bool := e.keyword == "theorem"

/-- Every step has an explanation. -/
def Entry.explained (e : Entry) : Bool := e.compiles && e.found && e.steps > 0 && e.unexplained.isEmpty

structure FileResult where
  file : String
  entries : Array Entry
  errors : Array String
  elabMs : Nat
  translateMs : Nat

/-- The keyword and name of a declaration command. -/
partial def declaration? (stx : Syntax) : Option (String × Name) :=
  if stx.isOfKind ``Parser.Command.declaration then
    let body := stx[1]
    let keyword := match body.getKind with
      | ``Parser.Command.theorem => "theorem"
      | ``Parser.Command.definition => "def"
      | ``Parser.Command.abbrev => "abbrev"
      | ``Parser.Command.structure => if (body[0].getArgs[0]?.map (·.isOfKind ``Parser.Command.classTk)).getD false then "class" else "structure"
      | ``Parser.Command.inductive => "inductive"
      | ``Parser.Command.classInductive => "class"
      | ``Parser.Command.instance => "instance"
      | ``Parser.Command.example => "example"
      | ``Parser.Command.axiom => "axiom"
      | ``Parser.Command.opaque => "opaque"
      | _ => "other"
    let name := (body.find? (·.isOfKind ``Parser.Command.declId)).map (·[0].getId)
    some (keyword, name.getD .anonymous)
  else if stx.isOfKind ``Parser.Command.in then declaration? stx[2]
  else none

unsafe def surveyFile (distillEnv : Environment) (root : System.FilePath) (file : String) : IO FileResult := do
  let start ← IO.monoMsNow
  let checked ← checkFile distillEnv (root / file)
  let built ← IO.monoMsNow
  let inspection ← checked.inspection
  let stop ← IO.monoMsNow
  let errors := checked.messages.toArray.filter (·.severity == .error)
  let mut entries := #[]
  for command in checked.commands do
    let stx := command.stx
    let some (keyword, name) := declaration? stx | continue
    let some first := stx.getPos? | continue
    let some last := stx.getTailPos? | continue
    let (first, last) := ((checked.text.toPosition first).line, (checked.text.toPosition last).line)
    let compiles := !errors.any fun m => first ≤ m.pos.line && m.pos.line ≤ last
    let source := (stx.reprint.getD "").trimAscii.toString
    let entry : Entry := { name := toString name, line := first, keyword, compiles, source }
    -- One command can declare several things. The one with its name, or else the first.
    let found := inspection.declarations.filter fun d =>
      first ≤ d.span.startLine + 1 && d.span.startLine + 1 ≤ last
    let main := found.find? fun d => d.declName == toString name || d.declName.endsWith s!".{name}"
    let some d := main <|> found[0]? | entries := entries.push entry; continue
    let steps := allSteps d.steps
    let isReadable (s : InteractiveStep) := !s.isUnexplained && isMathematics s.text
    entries := entries.push { entry with
      name := d.declName
      found := true
      steps := steps.size
      unexplained := steps.filter (·.isUnexplained) |>.map fun s =>
        { kind := kindOfStep s, theoremName := d.declName
          source := shorten ((s.leanSource? <|> s.tactic?).getD "") }
      headerReads := (d.statement?.map isMathematics).getD false
      stepsRead := steps.all isReadable
      english := d.fullEnglish?.getD ((d.statement?.map plain).getD "") }
  let errors ← errors.mapM fun m => return s!"{file}:{m.pos.line}: {shorten (← m.data.toString)}"
  return { file, entries, errors, elabMs := built - start, translateMs := stop - built }

end Survey
