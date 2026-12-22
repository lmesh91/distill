import Distill
import Survey.Prose

/-!
# How much of Lean's own library is explained

Each file is checked again from its source, against exactly the modules that its header imports, so
its names do not clash with themselves. Distill then explains it with the same function as the
editor. Distill's names and sentences come from another environment, the one that imports
`Distill`. It contains the same definitions, since every file here is part of Lean.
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

/-- The command that a tree is about. -/
partial def commandOf? : InfoTree → Option Syntax
  | .context _ t => commandOf? t
  | .node (.ofCommandInfo i) children =>
    if (declaration? i.stx).isSome then some i.stx else children.toList.findSome? commandOf?
  | .node _ children => children.toList.findSome? commandOf?
  | .hole _ => none

/-- `env`, but with what `ctx` has opened. -/
def withScopes (env : Environment) (ctx : CommandContextInfo) : BaseIO Environment := do
  let opened := ctx.openDecls.filterMap fun
    | .simple ns _ => some ns
    | .explicit .. => none
  let mut spaces := opened
  let mut ns := ctx.currNamespace
  while !ns.isAnonymous do
    spaces := ns :: spaces
    ns := ns.getPrefix
  let mut env := env
  for ext in ← scopedEnvExtensionsRef.get do
    for space in spaces do env := ext.activateScoped env space
  return env

/-- Let Distill look things up in `env`, which knows its names and sentences. -/
partial def explainIn (env : Environment) : InfoTree → BaseIO InfoTree
  | .context (.commandCtx info) t => do
    let env' ← withScopes env info
    return .context (.commandCtx { info with env := env' }) (← explainIn env t)
  | .context ctx t => return .context ctx (← explainIn env t)
  | .node info children => return .node info (← children.mapM (explainIn env))
  | .hole id => return .hole id

/-- Check a file of Lean's library against its own imports. -/
unsafe def elaborateFile (path : System.FilePath) (module : Name) :
    IO (Array InfoTree × MessageLog × FileMap) := do
  let input := Parser.mkInputContext (← IO.FS.readFile path) path.toString
  let (header, parserState, messages) ← Parser.parseHeader input
  -- The options that Lean's own build uses.
  let opts := Elab.async.set {} false
  let opts := opts.setBool `linter.all false |>.setBool `interpreter.prefer_native false
  enableInitializersExecution
  let (env, messages) ← processHeader header opts messages input (mainModule := module)
  if let some m := messages.toArray.find? (·.severity == .error) then
    throw <| IO.userError s!"cannot import what {path} needs: {← m.data.toString}"
  let state := { Command.mkState env messages opts with infoState := { enabled := true } }
  let s ← IO.processCommands input parserState state
  let info ← IO.wait s.commandState.infoState.substituteLazy
  return (info.trees.toArray, s.commandState.messages, input.fileMap)

unsafe def surveyFile (distillEnv : Environment) (root : System.FilePath) (file : String) : IO FileResult := do
  let module := ((file.dropSuffix ".lean").toString.splitOn "/").foldl Name.str .anonymous
  let start ← IO.monoMsNow
  let (trees, messages, fileMap) ← elaborateFile (root / file) module
  let built ← IO.monoMsNow
  let env := distillEnv.setMainModule module
  let trees ← trees.mapM fun t => explainIn env t
  let inspection ← inspectTreesWithMessages trees messages
  let stop ← IO.monoMsNow
  let errors := messages.toArray.filter (·.severity == .error)
  let mut entries := #[]
  for tree in trees do
    let some stx := commandOf? tree | continue
    let some (keyword, name) := declaration? stx | continue
    let some first := stx.getPos? | continue
    let some last := stx.getTailPos? | continue
    let (first, last) := ((fileMap.toPosition first).line, (fileMap.toPosition last).line)
    let compiles := !errors.any fun m => first ≤ m.pos.line && m.pos.line ≤ last
    let source := (stx.reprint.getD "").trimAscii.toString
    let entry : Entry := { name := toString name, line := first, keyword, compiles, source }
    -- One command can declare several things. The one with its name, or else the first.
    let found := inspection.declarations.filter fun d =>
      first ≤ d.span.startLine + 1 && d.span.startLine + 1 ≤ last
    let main := found.find? fun d => d.declName == toString name || d.declName.endsWith s!".{name}"
    let some d := main <|> found[0]? | entries := entries.push entry; continue
    let steps := allSteps d.steps
    let isReadable (s : InteractiveStep) := !isUnexplained s && isMathematics s.text
    entries := entries.push { entry with
      name := d.declName
      found := true
      steps := steps.size
      unexplained := steps.filter isUnexplained |>.map fun s =>
        { kind := kindOfStep s, theoremName := d.declName
          source := shorten ((s.leanSource? <|> s.tactic?).getD "") }
      headerReads := (d.statement?.map isMathematics).getD false
      stepsRead := steps.all isReadable
      english := d.fullEnglish?.getD ((d.statement?.map plain).getD "") }
  let errors ← errors.mapM fun m => return s!"{file}:{m.pos.line}: {shorten (← m.data.toString)}"
  return { file, entries, errors, elabMs := built - start, translateMs := stop - built }

end Survey
