import Distill.Course
import Tests.CodeViewLib

/-!
# A word that nobody knows is never accepted

"The empty set is unique" was read as ∅ = unique. Which sentences can go wrong in this way is not for anybody to guess. So this takes the statements
that Distill accepts, from the students' proofs and from the textbook page, and puts a word that does not exist in the place of each word, one
at a time. (A letter can be the name of something new.) The author has to be told about every one of them. What stays accepted has to be here with a reason.
-/

namespace Distill.Tests.NonsenseWords

open Lean Elab Command Distill Distill.Core

private def header := "open Distill Distill.Set Distill.English\nset_option linter.unusedVariables false\n"

private def nonsense := "blorp"

/-- The words of a line, with what is between them -/
private def piecesOf (line : String) : List String :=
  line.toList.foldl (init := ([] : List String)) (fun found c =>
    -- `a_nk` has letters and an index, and is no word.
    let isWord := c.isAlpha || c == '_'
    match found with
    | last :: rest => if isWord && (last.back.isAlpha || last.back == '_') then last.push c :: rest else String.singleton c :: found
    | [] => [String.singleton c]) |>.reverse

/-- `lines` with nonsense in the place of one word each time, or before it, and which word it was. Every place counts by itself, but a word is only
taken once in each line. -/
private def variants (lines : List String) : List (String × List String) :=
  lines.zipIdx.flatMap fun (line, i) =>
    let pieces := piecesOf line
    let places := pieces.zipIdx.filter fun (w, j) => w.back.isAlpha && w.length > 1 && !w.contains '_' && !(pieces.take j).contains w
    places.flatMap fun (w, j) => [(s!"'{w}' in \"{line.trimAscii}\"", lines.set i (String.join (pieces.set j nonsense))),
      (s!"a word before '{w}' in \"{line.trimAscii}\"", lines.set i (String.join (pieces.set j s!"{nonsense} {w}")))]

private def check (above : Above) (before : String) (statement : List String) (after : String) : CommandElabM (Array String) := do
  let source (lines : List String) := before ++ "\n".intercalate lines ++ after
  let isAccepted (lines : List String) : CommandElabM Bool := do
    let (_, messages) ← above.check (source lines)
    return !messages.hasErrors
  unless ← isAccepted statement do throwError "this is not accepted: {statement}\n{← (← above.check (source statement)).2.toList.mapM (·.toString)}"
  let mut wrong := #[]
  for (what, lines) in variants statement do if ← isAccepted lines then wrong := wrong.push s!"{what} is accepted:\n{"\n".intercalate lines}"
  return wrong

run_cmd do
  let definitions := (← IO.FS.readFile "../scripts/survey/corpus/Preliminaries.lean").replace "import Distill.Course\n" ""
  let above ← above (header ++ definitions)
  let mut wrong := #[]
  let mut seen : Std.HashSet String := {}
  for proof in ((← IO.FS.readFile "../tests/student/proofs.txt").splitOn "=== ").tail do
    let lines := (proof.splitOn "\n").drop 1 |>.takeWhile (· != "proof")
    if !proof.startsWith "ok" || seen.contains ("\n".intercalate lines) then continue
    seen := seen.insert ("\n".intercalate lines)
    -- Here the new word is the name of an object: "Let a, b, blorp and c be integers.", "There is no integer blorp that is both even and odd."
    let isName (what : String) := (what.startsWith "a word before 'and' in \"Let " && (what.splitOn ", ").length > 1) || what.startsWith "a word before 'that' in \"There is no integer that"
    wrong := wrong ++ (← check above "distill theorem nonsense\n" lines "\nproof\n  Proof omitted.\n").filter (!isName ·)
  IO.println s!"{seen.size} statements"
  unless wrong.isEmpty do throwError "{wrong.size}\n{"\n\n".intercalate wrong.toList}"

-- Definitions as a textbook has them, with the title as Distill needs it
run_cmd do
  let above ← above header
  let mut wrong := #[]
  let mut count := 0
  for part in ((← IO.FS.readFile "../tests/textbook/definitions.md").splitOn "\n## ").tail do
    let [title, block] := (part.splitOn "\n```text\n").take 2 |>.zipIdx.map fun (s, i) => if i == 0 then (s.splitOn "\n").headD "" else s | continue
    -- What has no Lean below it is not read yet: see `Tests/Textbook.lean`.
    if (part.splitOn "\n```lean\n").length == 1 then continue
    let lines := (block.splitOn "\n```").headD "" |>.splitOn "\n" |>.map ("  " ++ ·)
    count := count + 1
    -- Where the author gives a name to what is defined, any words are right: "is prime if", "The empty tree is a …", "then node(l, n, r) is a …".
    let isTheAuthors (what : String) :=
      let at' (places : List String) := places.any fun p => what.startsWith s!"'{p}' in" || what.startsWith s!"a word before '{p}' in"
      ((what.splitOn "is prime if").length > 1 && at' ["prime"] || what.startsWith "a word before 'if' in \"A natural number p is prime") ||
        ((what.splitOn "- The empty tree is").length > 1 && at' ["empty", "tree", "is"]) || what.startsWith "'node' in" || (what.splitOn "then its successor").length > 1 && at' ["successor"]
    let name := s!"distill def {title.decapitalize}\n"
    wrong := wrong ++ (← check above name lines "\n").filter (!isTheAuthors ·)
  IO.println s!"{count} definitions"
  unless wrong.isEmpty do throwError "{wrong.size}\n{"\n\n".intercalate wrong.toList}"

end Distill.Tests.NonsenseWords
