import Distill
import Distill.Translation.Programs

/-! `lake exe distill`: the English of Lean files, on the command line. See `docs/command-line.md`. -/

open Lean Distill Distill.Core

namespace Distill.CommandLine

def usage : String := "\
usage: lake exe distill [--json | --check] FILE.lean …
       lake exe distill verify [--json] [--trust] FILE.lean …

Prints the English of every declaration in the files.
  --json    print what the editor is sent instead, as one line of JSON for each file
  --check   only list the steps that Distill cannot explain, and fail if there are any

It also fails when Lean reports an error.

`verify` says whether everything in a file is proved, what is not and why, and which sentence may have been meant.
The exit code is 0 if every file is verified, 1 if one is not, and 2 if one could not be checked at all.
  --trust   also check files that run programs of their own, such as `#eval`. A program can do anything that you can."

/-- What the reader sees of a declaration: its English source, or else what it states. -/
def english (d : InteractiveDecl) : String :=
  d.fullEnglish?.getD (String.join ((d.statement?.getD #[]).toList.map TextPart.plain))
    |>.trimAscii.toString

/-- One line for each step of the file that is shown as Lean. -/
def unexplained (path : String) (inspection : DocumentInspection) : Array String :=
  inspection.declarations.flatMap fun d =>
    (allSteps d.steps).filter (·.isUnexplained) |>.map fun s =>
      let span := s.leanSpans[0]?.getD d.span
      let source := ((s.leanSource? <|> s.tactic?).getD "").trimAscii.toString
      let source := " ".intercalate <|
        (source.split Char.isWhitespace).toStringList.filter (!·.isEmpty)
      s!"{path}:{span.startLine + 1}: {d.declName}: cannot explain `{source}`"

/-! ## Whether a file is verified -/

/-- A place in a file. Lines and columns count from 1, and a column is a character. -/
structure Place where
  line : Nat
  column : Nat
  endLine : Nat
  endColumn : Nat
  deriving ToJson

/-- A sentence that may have been meant. To accept it, put `newText` in the place of what is there. -/
structure Offer extends Place where
  newText : String
  deriving ToJson

structure Problem extends Place where
  severity : String
  message : String
  offers : Array Offer
  deriving ToJson

structure Proved where
  name : String
  line : Nat
  status : VerificationStatus
  deriving ToJson

structure Verdict where
  file : String
  verified : Bool
  /-- Why it is not verified. -/
  reasons : Array String
  declarations : Array Proved
  problems : Array Problem
  deriving ToJson

private def place (text : FileMap) (start stop : String.Pos.Raw) : Place :=
  let (a, b) := (text.toPosition start, text.toPosition stop)
  { line := a.line, column := a.column + 1, endLine := b.line, endColumn := b.column + 1 }

/-- What the file offers to write instead of something in it. -/
private def offersIn (file : CheckedFile) : Array Offer :=
  file.commands.flatMap fun c => match c.tree? with
    | none => #[]
    | some tree => (tree.collectNodesBottomUp fun _ info _ found => match info with
        | .ofCustomInfo { value, .. } => match value.get? Meta.Tactic.TryThis.TryThisInfo with
          | some offered =>
            let at_ (p : Lsp.Position) := file.text.lspPosToUtf8Pos p
            { place file.text (at_ offered.edit.range.start) (at_ offered.edit.range.end) with newText := offered.edit.newText } :: found
          | none => found
        | _ => found).toArray

def verdict (path : String) (file : CheckedFile) (inspection : DocumentInspection) : IO Verdict := do
  let offers := offersIn file
  let problems ← file.messages.toArray.filter (·.severity != .information) |>.mapM fun m => do
    let stop := m.endPos.getD m.pos
    let place : Place := { line := m.pos.line, column := m.pos.column + 1, endLine := stop.line, endColumn := stop.column + 1 }
    return { place with
      severity := if m.severity == .error then "error" else "warning"
      message := (← m.data.toString).trimAscii.toString
      offers := offers.filter fun o => o.line == place.line && o.column == place.column : Problem }
  let unchecked := inspection.accounting.unchecked.map fun u => s!"line {u.line + 1}: {u.what}: {u.reason}"
  return {
    file := path, verified := inspection.isVerified
    reasons := if inspection.isVerified then #[] else if unchecked.isEmpty then inspection.unfinished?.toArray else unchecked
    declarations := inspection.declarations.map fun d =>
      { name := toString d.declName, line := d.span.startLine + 1, status := d.verification.status }
    problems }

def Verdict.show (v : Verdict) : String := Id.run do
  let mut lines := #[]
  for p in v.problems do
    lines := lines.push s!"{v.file}:{p.line}:{p.column}: {p.severity}: {p.message}"
    for o in p.offers do lines := lines.push s!"  it could say: {o.newText}"
  if v.verified then return "\n".intercalate (lines.push s!"{v.file}: verified").toList
  return "\n".intercalate (lines.push s!"{v.file}: NOT verified" ++ v.reasons.map ("  " ++ ·)).toList

/-- `paths` in their order, with those together that come one after another and import the same. -/
def groupsOf (paths : List String) : IO (List (Array Name × List String)) := do
  let imports ← paths.mapM fun (path : String) => return (← importsOf (System.FilePath.mk path), path)
  return (imports.splitBy (·.1 == ·.1)).filterMap fun group => return ((← group.head?).1, group.map (·.2))

/-- Run this program for each of `groups`. Lean never gives back what it has imported, and a process does. -/
def runEach (arguments : List String) (groups : List (List String)) (before : String → IO Unit := fun _ => pure ()) : IO UInt32 := do
  let mut code : UInt32 := 0
  for paths in groups do
    if let [path] := paths then before path
    (← IO.getStdout).flush
    let result ← (← IO.Process.spawn { cmd := (← IO.appPath).toString, args := (arguments ++ paths).toArray }).wait
    if result > 2 then IO.eprintln s!"{", ".intercalate paths}: could not be checked: the process ended with {result}"
    code := max code (min 2 result)
  return code

/-! ### Who says that a file is verified

A file can have programs of its own, and Lean runs them while it checks the file. They could print or change any answer, and do whatever the person can do
who asks. So `verify` does not run a file with programs unless it is told to trust it. Another process does the checking, since a program can also end it. -/

/-- What one process tells the other about a file: its number, the exit code and what to print -/
structure Answer where
  file : Nat
  code : Nat
  shown : String
  deriving ToJson, FromJson

/-- The variable that has the place of what an answer begins with. What a file prints begins with something else. -/
def markVariable := "DISTILL_ANSWER_MARK"

/-- A file to check: where a copy of its text is, and what the person calls it. A file can change at any time, so `verify` reads it once, and what it says
is about that text. -/
structure Asked where
  copy : String
  name : String

/-- Check files, and give an answer for each. -/
unsafe def answer (markFile : System.FilePath) (modules : Array Name) (files : List Asked) (asJson : Bool) : IO UInt32 := do
  let mark ← IO.FS.readFile markFile
  IO.FS.removeFile markFile
  let say (a : Answer) : IO Unit := do
    -- A program can have begun a line.
    IO.println s!"\n{mark}{(toJson a).compress}"
    (← IO.getStdout).flush
  let env ← importFor modules
  for ({ copy, name }, number) in files.zipIdx do
    try
      let file ← checkFile env name (source? := some (← IO.FS.readFile copy))
      let v ← verdict name file (← file.inspection)
      say { file := number, code := if v.verified then 0 else 1, shown := if asJson then (toJson v).compress else v.show }
    catch e => say { file := number, code := 2, shown := s!"{name}: could not be checked: {e}" }
  return 0

/-- The answers behind `mark` in what `child` prints up to its end, or up to the last of `count`. A program that it has started can go on for longer, and
nobody waits for that. -/
partial def answersOf (child : IO.Process.Child { stdout := .piped }) (mark : String) (count : Nat) : IO (Array Answer) := do
  let answers ← IO.mkRef (#[] : Array Answer)
  let rec read : IO Unit := do
    let line ← child.stdout.getLine
    if line.isEmpty then return
    if line.startsWith mark then
      if let .ok a := Json.parse (line.drop mark.length).toString >>= fromJson? then answers.modify (·.push a)
    unless (← answers.get).size ≥ count do read
  let reading ← IO.asTask read .dedicated
  discard child.wait
  for _ in [0:40] do
    if ← IO.hasFinished reading then break
    IO.sleep 50
  answers.get

/-- The answer about files that import the same, in their order -/
def ask (files : List Asked) (asJson : Bool) : IO (List Answer) := do
  let (handle, markFile) ← IO.FS.createTempFile
  let mark := "".intercalate ((← IO.getRandomBytes 16).toList.map toString)
  handle.putStr mark
  handle.flush
  let child ← IO.Process.spawn {
    cmd := (← IO.appPath).toString, stdout := .piped, env := #[(markVariable, markFile.toString)]
    args := #["answer"] ++ (if asJson then #["--json"] else #[]) ++ files.toArray.flatMap fun f => #[f.copy, f.name] }
  let answers ← answersOf child mark files.length
  try IO.FS.removeFile markFile catch _ => pure ()
  return files.zipIdx.map fun (f, file) => (answers.find? (·.file == file)).getD
    { file, code := 2, shown := s!"{f.name}: could not be checked: Lean has ended before it was done. A program in the file can do that, or there was not enough memory" }

/-- Why `verify` does not even look at the proofs of a file -/
def Verdict.ofProgram (file : String) (line : Nat) (word : String) : Verdict :=
  { file, verified := false, declarations := #[], problems := #[]
    reasons := #[s!"line {line}: '{word}' can run a program. That could do anything on this computer, and change this answer. If you trust the file, \
      check it with --trust."] }

def Verdict.ofNothing (file reason : String) : Verdict :=
  { file, verified := false, declarations := #[], problems := #[], reasons := #[reason] }

def verify (paths : List String) (asJson isTrusted : Bool) : IO UInt32 := do
  let mut code : UInt32 := 0
  let mut waiting : List Asked := []
  let mut imports : Array Name := #[]
  let print (name : String) (a : Answer) : IO UInt32 := do
    if a.code != 2 then IO.println a.shown else
      IO.eprintln a.shown
      -- One line for each file, so that nobody who counts them is out of step
      if asJson then IO.println (toJson (Verdict.ofNothing name a.shown)).compress
    return (min 2 a.code).toUInt32
  let askNow (waiting : List Asked) (code : UInt32) : IO UInt32 := do
    if waiting.isEmpty then return code
    let answers ← try ask waiting asJson finally for f in waiting do IO.FS.removeFile f.copy
    (waiting.zip answers).foldlM (fun code (f, a) => return max code (← print f.name a)) code
  for name in paths do
    let read ← try pure (Except.ok (← IO.FS.readFile name)) catch e => pure (.error e)
    match read with
    | .error e =>
      code ← askNow waiting code
      waiting := []
      code := max code (← print name { file := 0, code := 2, shown := s!"{name}: could not be checked: {e}" })
    | .ok source =>
      let program? := if isTrusted then none else programIn? source
      let modules ← importsIn source
      if program?.isSome || modules != imports then
        code ← askNow waiting code
        waiting := []
      if let some (line, word) := program? then
        let v := Verdict.ofProgram name line word
        code := max code (← print name { file := 0, code := 1, shown := if asJson then (toJson v).compress else v.show })
      else
        let (handle, copy) ← IO.FS.createTempFile
        handle.putStr source
        handle.flush
        (waiting, imports) := (waiting ++ [{ copy := copy.toString, name }], modules)
  askNow waiting code

end Distill.CommandLine

open Distill.CommandLine

unsafe def main (args : List String) : IO UInt32 := do
  let (flags, paths) := args.partition (·.startsWith "-")
  if flags == ["--help"] then
    IO.println usage
    return 0
  if let "verify" :: paths := paths then
    if paths.isEmpty || !flags.all ["--json", "--trust"].contains then
      IO.eprintln usage
      return 2
    return ← verify paths (flags.contains "--json") (flags.contains "--trust")
  -- `verify` calls this.
  if let some markFile ← IO.getEnv markVariable then
    let rec pairs : List String → List Asked
      | copy :: name :: rest => { copy, name } :: pairs rest
      | _ => []
    let files := pairs (paths.drop 1)
    return ← answer markFile (← importsOf ((files.head?.map (·.copy)).getD "")) files (flags == ["--json"])
  if paths.isEmpty || !(flags matches [] | ["--json"] | ["--check"]) then
    IO.eprintln usage
    return 2
  let (modules, paths) ← match ← groupsOf paths with
    | [group] => pure group
    | groups => return ← runEach flags (groups.map (·.2)) fun path => if flags.isEmpty then IO.println s!"-- {path}\n" else pure ()
  let env ← importFor modules
  let mut failed := false
  for path in paths do
    let file ← try checkFile env path catch e =>
      IO.eprintln s!"{e}"
      failed := true
      continue
    for m in file.messages.toArray do
      if m.severity == .error then
        IO.eprintln (← m.toString).trimAscii
        failed := true
    let inspection ← file.inspection
    match flags with
    | ["--json"] => IO.println ((toJson inspection).setObjVal! "file" path).compress
    | ["--check"] =>
      for line in unexplained path inspection do
        IO.println line
        failed := true
    | _ =>
      if paths.length > 1 then IO.println s!"-- {path}\n"
      for d in inspection.declarations do IO.println s!"{english d}\n"
  return if failed then 1 else 0
