import Survey.Check
import Survey.Library
import Survey.Proofread
import Survey.Sentences

/-!
# `lake exe survey`

    lake exe survey sentences [topic …]   how much ordinary English is read
    lake exe survey library [file …]      how much of Lean's own library is explained
    lake exe survey proofread [file …]    mistakes that a reader would see, all listed (`--check` fails if there are any)
    lake exe survey --write               both, written to `scripts/survey/coverage.md`
    lake exe survey --check               both, and fails if a number in that file has got worse, if something that
                                          worked does not, if the gallery has a mistake, or if anything is misread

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
  /-- What Distill takes to mean something else. One of these is worse than anything that is not read. -/
  misread : Array String := #[]
  /-- Everything that does not work, by a name that stays the same. -/
  gaps : Array String := #[]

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
          | .asked => some "Distill asks what is meant"
          | .misread e => some s!"MISREAD: {shorten e}"
        if let some why := why? then IO.println s!"{file}:{r.line}: {r.text}  -- {why}"
      for r in p do
        if !r.statement.isUnderstood || !r.proof.isUnderstood || !r.document.isUnderstood then
          let say : Outcome → String
            | .understood => "ok" | .unread => "not read" | .asked => "Distill asks what is meant"
            | .failed e => s!"failed: {shorten e}" | .misread e => s!"misread: {shorten e}"
          IO.println s!"{file}:{r.line}: PROOF of {shorten r.theorem_ 70}  -- statement {say r.statement}; proof {say r.proof}; together {say r.document} {r.unread.toList.map (shorten · 70)}"
  let good (r : SentenceResult) := r.outcome.isUnderstood
  let place (topic : String) (what : String) := s!"{topic}: {" ".intercalate ((what.split Char.isWhitespace).toStringList.filter (!·.isEmpty))}"
  let parts := sentences.map (fun r => (place r.topic r.text, r.outcome)) ++ proofs.flatMap fun r =>
    #[(place r.topic s!"statement of {r.theorem_}", r.statement), (place r.topic s!"proof of {r.theorem_}", r.proof),
      (place r.topic s!"document with {r.theorem_}", r.document)]
  let misread := parts.filterMap fun (name, outcome) => match outcome with
    | .misread how => some s!"{name}  -- read as {shorten how}"
    | _ => none
  let gaps := parts.filterMap fun (name, outcome) => if outcome.isUnderstood then none else some name
  let count := total sentences good
  let stated := total proofs (·.statement.isUnderstood)
  let proved := total proofs (·.proof.isUnderstood)
  let whole := total proofs (·.document.isUnderstood)
  let accepted := total proofs (·.isAccepted)
  let text := s!"## English that is read\n\nOf the sentences in `scripts/survey/corpus`, **{count}** are \
    understood as their author meant them. {stated} of the theorems can be \
    stated in the author's words, and {proved} of their proofs check without a change when the theorem is given \
    in Lean. **{whole}** are complete as whole documents: the author's statement means the theorem, the author's \
    proof under it checks, and the editor says so, which it does not if a reason is wrong or if Distill has to \
    ask what is meant. Lean accepts {accepted}. {misread.size} sentences and statements are misread.\n\n" ++
    table ["Topic", "Sentences"] ((countBy sentences (#[·.topic]) good).map fun (k, c) => [k, toString c]) ++
    "\n" ++ table ["What a sentence needs", "Sentences"]
      ((countBy sentences (·.needs) good).qsort (·.2.all > ·.2.all) |>.map fun (k, c) => [k, toString c])
  return { text, numbers := [("sentences", count.good), ("statements", stated.good), ("proofs", proved.good), ("documents", whole.good), ("accepted documents", accepted.good)], misread, gaps }

/-- The survey says of a document what the badge in the editor says. These are documents that Lean accepts, and that are
complete only if every reason is right and nothing has to be asked, and one that is another theorem. -/
def misjudged? (env : Environment) : IO (Option String) := do
  let state ← prepare env (corpusDir / "Preliminaries.lean")
  let (_, proofs) ← checkCorpus state (corpusDir / ".." / "judged" / "cases.txt")
  let judge (r : ProofResult) : String := match r.document with
    | .understood => "complete" | .asked => "asked" | .misread _ => "misread" | .failed _ | .unread => "incomplete"
  let expected := #["incomplete", "complete", "asked", "complete", "misread"]
  let found := proofs.map judge
  return if found == expected then none else some s!"The survey judges scripts/survey/judged/cases.txt as {found}, and not {expected}"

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
  let gaps := (theorems.filter (!·.explained)).map (s!"theorem {·.name}") ++
    (others.filter (!·.headerReads)).map (s!"declaration {·.name}")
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
  return { text, numbers := [("theorems explained", explained.good), ("declarations stated", reads.good)],
           gaps := gaps }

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

def coverageFile : System.FilePath := "../scripts/survey/coverage.md"

/-- Everything that is known not to work, one in each line. What is not in it has to work. -/
def gapsFile : System.FilePath := "../scripts/survey/gaps.txt"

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
  -- Each takes a gigabyte, so they are loaded when they are needed, and once.
  let library := importDistill
  -- What the corpus talks about, and Lean's library does not
  let course := importDistill #[`Distill.Course]
  let (flags, names) := args.partition (·.startsWith "--")
  let list := flags.contains "--list"
  match names with
  | "sentences" :: topics => IO.println (← surveySentences (← course) topics list).text; return 0
  | "library" :: files => IO.println (← surveyLibrary (← library) files list).text; return 0
  | "proofread" :: files =>
    let gallery ← surveyGallery (← library) files true
    IO.println gallery.text
    return if flags.contains "--check" && !gallery.isClean then 1 else 0
  | _ :: _ => IO.eprintln "usage: lake exe survey [sentences | library | proofread] [--list] [--write | --check]"; return 1
  | [] =>
    let course ← course
    let sentences ← surveySentences course [] list
    let env ← library
    let library ← surveyLibrary env [] list
    let gallery ← surveyGallery env [] list
    let numbers := sentences.numbers ++ library.numbers ++ gallery.numbers
    let before := readNumbers (← try IO.FS.readFile coverageFile catch _ => pure "")
    for (k, n) in numbers do
      IO.println s!"{k}: {n}{((before.lookup k).map (s!" (was {·})")).getD ""}"
    let misread := sentences.misread
    let gaps := ((sentences.gaps ++ library.gaps).qsort (· < ·)).toList.eraseDups
    let gapsBefore := ((← try IO.FS.readFile gapsFile catch _ => pure "").splitOn "\n").filter (!·.isEmpty)
    if flags.contains "--write" then
      -- A list that says what is not read yet is no place for what is read wrongly.
      unless misread.isEmpty do
        IO.eprintln s!"These are misread, so nothing is written:\n{"\n".intercalate misread.toList}"
        return 1
      IO.FS.writeFile gapsFile ("\n".intercalate gaps ++ "\n")
      IO.FS.writeFile coverageFile <| s!"# Coverage\n\n{numbersLine numbers}\n\nMade by `lake exe survey \
        --write` in `lean/`. CI runs `lake exe survey --check`, which fails when one of these numbers gets \
        worse, when something stops working that is not in `gaps.txt`, and when anything at all is misread.\n\n" ++ sentences.text ++ "\n" ++ library.text ++ "\n" ++ gallery.text
    if flags.contains "--check" then
      if let some wrong ← misjudged? course then
        IO.eprintln wrong
        return 1
      let findings : Findings := {
        misread := misread.toList, gaps, knownGaps := gapsBefore, numbers, numbersBefore := before
        galleryIsClean := gallery.isClean }
      for problem in findings.problems do IO.eprintln s!"{problem}\n"
      return if findings.problems.isEmpty then 0 else 1
    return 0
