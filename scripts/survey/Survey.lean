import Survey.Library
import Survey.Proofread
import Survey.Sentences

/-!
# `lake exe survey`

    lake exe survey sentences [topic …]   how much ordinary English is read
    lake exe survey library [file …]      how much of Lean's own library is explained
    lake exe survey proofread [file …]    mistakes that a reader would see, all listed (`--check` fails if there are any)
    lake exe survey --write               both, written to `docs/scaling/coverage.md`
    lake exe survey --check               both, and fails if a number in that file has got worse or the gallery has a mistake

With `--list`, every sentence or theorem that did not work is listed.
-/

open Lean Survey Distill Distill.Core

namespace Survey

/-- How many of something worked. -/
structure Count where
  good : Nat := 0
  all : Nat := 0
  deriving Inhabited

def Count.add (c : Count) (isGood : Bool) : Count :=
  { good := c.good + (if isGood then 1 else 0), all := c.all + 1 }

instance : ToString Count :=
  ⟨fun c => s!"{c.good} of {c.all} ({if c.all == 0 then 0 else c.good * 100 / c.all}%)"⟩

/-- Count by a key, in the order in which the keys first occur. -/
def countBy (xs : Array α) (keys : α → Array String) (isGood : α → Bool) : Array (String × Count) :=
  xs.foldl (init := #[]) fun out x => (keys x).foldl (init := out) fun out key =>
    match out.findIdx? (·.1 == key) with
    | some i => out.modify i fun (k, c) => (k, c.add (isGood x))
    | none => out.push (key, ({} : Count).add (isGood x))

def total (xs : Array α) (isGood : α → Bool) : Count := xs.foldl (·.add <| isGood ·) {}

def table (headers : List String) (rows : Array (List String)) : String :=
  let line (cells : List String) := s!"| {" | ".intercalate cells} |\n"
  line headers ++ line (headers.map fun _ => "---") ++ String.join (rows.toList.map line)

/-- One part of the report, with the numbers that must not get worse. -/
structure Report where
  text : String
  numbers : List (String × Nat)
  /-- Nothing is wrong at all. Only the proofreader aims at that. -/
  isClean : Bool := true

def corpusDir : System.FilePath := "../scripts/survey/corpus"

def surveySentences (env : Environment) (topics : List String) (list : Bool) : IO Report := do
  let state ← prepare env (corpusDir / "Preliminaries.lean")
  let files := (← corpusDir.readDir).map (·.fileName) |>.filter (·.endsWith ".txt") |>.qsort (· < ·)
  let files := files.filter fun f => topics.isEmpty || topics.contains (f.dropSuffix ".txt").toString
  let mut sentences := #[]
  let mut proofs := #[]
  for file in files do
    let (s, p) ← checkCorpus state (corpusDir / file)
    sentences := sentences ++ s
    proofs := proofs ++ p
    if list then
      for r in s do
        let why? := match r.outcome with
          | .understood => none
          | .unread => some "not read"
          | .failed e => some s!"FAILED: {shorten e}"
          | .misread e => some s!"MISREAD: {shorten e}"
        if let some why := why? then IO.println s!"{file}:{r.line}: {r.text}  -- {why}"
      for r in p do
        if !r.statement.isUnderstood || !r.proof.isUnderstood then
          let say : Outcome → String
            | .understood => "ok" | .unread => "not read"
            | .failed e => s!"failed: {shorten e}" | .misread e => s!"misread: {shorten e}"
          IO.println s!"{file}:{r.line}: PROOF of {shorten r.theorem_ 70}  -- statement {say r.statement}; proof {say r.proof} {r.unread.toList.map (shorten · 70)}"
  let good (r : SentenceResult) := r.outcome.isUnderstood
  let misread := (sentences.filter fun r => r.outcome matches .misread _).size
  let count := total sentences good
  let stated := total proofs (·.statement.isUnderstood)
  let proved := total proofs (·.proof.isUnderstood)
  let text := s!"## English that is read\n\nOf the sentences in `scripts/survey/corpus`, **{count}** are \
    understood as their author meant them, and {misread} are misread. {stated} of the theorems can be \
    stated in the author's words, and {proved} of their proofs check without a change.\n\n" ++
    table ["Topic", "Sentences"] ((countBy sentences (#[·.topic]) good).map fun (k, c) => [k, toString c]) ++
    "\n" ++ table ["What a sentence needs", "Sentences"]
      ((countBy sentences (·.needs) good).qsort (·.2.all > ·.2.all) |>.map fun (k, c) => [k, toString c])
  return { text, numbers := [("sentences", count.good), ("statements", stated.good), ("proofs", proved.good)] }

unsafe def surveyLibrary (env : Environment) (files : List String) (list : Bool) : IO Report := do
  let root := (← findSysroot) / "src" / "lean"
  let mut rows := #[]
  let mut theorems := #[]
  let mut others := #[]
  for file in if files.isEmpty then libraryFiles.toList else files do
    let r ← surveyFile env root file
    let (ts, os) := (r.entries.filter (·.compiles)).partition (·.isTheorem)
    theorems := theorems ++ ts
    others := others ++ os
    rows := rows.push [s!"`{file}`", toString (total ts (·.explained)), toString (total os (·.headerReads)),
      s!"{r.elabMs}", s!"{r.translateMs}"]
    if list then
      for e in ts do
        for u in e.unexplained do IO.println s!"{file}:{e.line}: {u.theoremName}  {u.kind}  {u.source}"
  let explained := total theorems (·.explained)
  let reads := total others (·.headerReads)
  let unexplained := theorems.flatMap (·.unexplained)
  let kinds := (countBy unexplained (#[·.kind]) fun _ => true).qsort (·.2.all > ·.2.all)
  let text := s!"## Lean that is explained\n\nOf the theorems in these files of Lean's own library, \
    **{explained}** have no step that is shown as Lean. Of the other declarations, {reads} are stated \
    without Lean syntax.\n\n" ++
    table ["File", "Theorems explained", "Other declarations stated", "Lean (ms)", "Distill (ms)"] rows ++
    s!"\nThe {unexplained.size} steps that are shown as Lean:\n\n" ++
    table ["Kind", "Steps", "Example"] ((kinds.take 25).map fun (k, c) =>
      let example_ := ((unexplained.find? (·.kind == k)).map (·.source)).getD ""
      [s!"`{k}`", toString c.all, s!"`{(example_.replace "|" "\\|").replace "`" "'"}`"])
  return { text, numbers := [("theorems explained", explained.good), ("declarations stated", reads.good)] }

/-- Proofread the gallery. The number is of sentences without a mistake. -/
unsafe def surveyGallery (env : Environment) (files : List String) (list : Bool) : IO Report := do
  let paths ← if !files.isEmpty then pure (files.map (System.FilePath.mk ·)) else do
    let names := (← galleryDir.readDir).map (·.fileName) |>.filter (·.endsWith ".lean") |>.qsort (· < ·)
    pure (names.toList.map fun n : String => galleryDir / System.FilePath.mk n)
  let mut count := 0
  let mut findings := #[]
  for path in paths do
    let (n, found) ← proofreadFile env path
    count := count + n
    findings := findings ++ found
  if list then for f in findings do IO.println s!"{f.file}: {f.declName}: {f.kind}: {f.text}"
  let kinds := (countBy findings (#[·.kind]) fun _ => true).qsort (·.2.all > ·.2.all)
  let wrong := (findings.map fun f => f.declName ++ f.text).toList.eraseDups.length
  let text := s!"## What a reader would stumble over\n\nOf the {count} statements and steps that Distill shows \
    for {if files.isEmpty then "`scripts/survey/gallery`" else ", ".intercalate files}, {wrong} have something that is not mathematical English.\n\n" ++
    table ["Mistake", "Times"] (kinds.map fun (k, c) => [k, toString c.all])
  return { text, numbers := [("gallery sentences without a mistake", count - wrong)], isClean := findings.isEmpty }

def coverageFile : System.FilePath := "../docs/scaling/coverage.md"

/-- The numbers are in the report itself, so that there is one place to look at and to change. -/
def numbersLine (numbers : List (String × Nat)) : String :=
  s!"<!-- baseline: {", ".intercalate (numbers.map fun (k, n) => s!"{k} = {n}")} -->"

def readNumbers (text : String) : List (String × Nat) :=
  match (text.splitOn "\n").find? (·.startsWith "<!-- baseline: ") with
  | none => []
  | some line =>
    let line := ((line.dropPrefix "<!-- baseline: ").dropSuffix " -->").toString
    (line.splitOn ", ").filterMap fun item => match item.splitOn " = " with
      | [k, n] => n.toNat?.map (k, ·)
      | _ => none

end Survey

unsafe def main (args : List String) : IO UInt32 := do
  let env ← importDistill
  let (flags, names) := args.partition (·.startsWith "--")
  let list := flags.contains "--list"
  match names with
  | "sentences" :: topics => IO.println (← surveySentences env topics list).text; return 0
  | "library" :: files => IO.println (← surveyLibrary env files list).text; return 0
  | "proofread" :: files =>
    let gallery ← surveyGallery env files true
    IO.println gallery.text
    return if flags.contains "--check" && !gallery.isClean then 1 else 0
  | _ :: _ => IO.eprintln "usage: lake exe survey [sentences | library | proofread] [--list] [--write | --check]"; return 1
  | [] =>
    let sentences ← surveySentences env [] list
    let library ← surveyLibrary env [] list
    let gallery ← surveyGallery env [] list
    let numbers := sentences.numbers ++ library.numbers ++ gallery.numbers
    let before := readNumbers (← try IO.FS.readFile coverageFile catch _ => pure "")
    for (k, n) in numbers do
      IO.println s!"{k}: {n}{((before.lookup k).map (s!" (was {·})")).getD ""}"
    if flags.contains "--write" then
      IO.FS.writeFile coverageFile <| s!"# Coverage\n\n{numbersLine numbers}\n\nMade by `lake exe survey \
        --write` in `lean/`. CI runs `lake exe survey --check`, which fails when one of these numbers gets \
        worse.\n\n" ++ sentences.text ++ "\n" ++ library.text ++ "\n" ++ gallery.text
    if flags.contains "--check" then
      let worse := numbers.filter fun (k, n) => ((before.lookup k).map fun b => decide (n < b)).getD false
      unless worse.isEmpty do
        IO.eprintln s!"Worse than docs/scaling/coverage.md: {worse.map (·.1)}. Compare \
          `lake exe survey --list` before and after your change. If the change is right anyway, run \
          `lake exe survey --write`."
        return 1
      unless gallery.isClean do
        IO.eprintln "The gallery has mistakes. `lake exe survey proofread` lists them."
        return 1
    return 0
