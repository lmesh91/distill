import Tests.CodeViewLib

/-!
# A word that nobody knows is never accepted

"The empty set is unique" was read as ∅ = unique. Which sentences can go wrong in this way is not for anybody to guess. So this takes the statements
that Distill accepts, from the students' proofs and from the textbook page, and puts a word that does not exist in the place of each word and each
name, one at a time. The author has to be told about every one of them. What stays accepted has to be here with a reason.
-/

namespace Distill.Tests.NonsenseWords

open Lean Elab Command Distill Distill.Core

private def header := "open Distill Distill.Set Distill.English\nset_option linter.unusedVariables false\n"

private def nonsense := "blorp"

/-- The words of a line, with what is between them -/
private def piecesOf (line : String) : List String :=
  line.toList.foldl (init := ([] : List String)) (fun found c =>
    let isWord := c.isAlpha
    match found with
    | last :: rest => if isWord && last.back.isAlpha then last.push c :: rest else String.singleton c :: found
    | [] => [String.singleton c]) |>.reverse

/-- `lines` with nonsense in the place of one word each time, and which word it was. Every place counts by itself, but a word is only taken once
in each line. -/
private def variants (lines : List String) : List (String × List String) :=
  lines.zipIdx.flatMap fun (line, i) =>
    let pieces := piecesOf line
    let places := pieces.zipIdx.filter fun (w, j) => w.back.isAlpha && !(pieces.take j).contains w
    places.map fun (w, j) => (s!"'{w}' in \"{line.trimAscii}\"", lines.set i (String.join (pieces.set j nonsense)))

/-- Without these words, or with another one there, a sentence says the same, or they are names that the author gives. -/
private def isHarmless (line word : String) : Bool := false

private def check (above : Above) (statement : List String) : CommandElabM (Array String) := do
  let source (lines : List String) := "distill theorem nonsense\n" ++ "\n".intercalate lines ++ "\nproof\n  Proof omitted.\n"
  let isAccepted (lines : List String) : CommandElabM Bool := do
    let (_, messages) ← above.check (source lines)
    return !messages.hasErrors
  unless ← isAccepted statement do return #[]
  let mut wrong := #[]
  for (what, lines) in variants statement do if ← isAccepted lines then wrong := wrong.push s!"{what} is accepted:\n{"\n".intercalate lines}"
  return wrong

run_cmd do
  let definitions := (← IO.FS.readFile "../scripts/survey/corpus/Preliminaries.lean").replace "import Distill\n" ""
  let above ← above (header ++ definitions)
  let mut wrong := #[]
  let mut seen : Std.HashSet String := {}
  for proof in ((← IO.FS.readFile "../tests/student/proofs.txt").splitOn "=== ").tail do
    let lines := (proof.splitOn "\n").dropWhile (!·.startsWith "distill theorem") |>.drop 1 |>.takeWhile (· != "proof")
    if lines.isEmpty || seen.contains ("\n".intercalate lines) then continue
    seen := seen.insert ("\n".intercalate lines)
    wrong := wrong ++ (← check above lines)
  IO.println s!"{seen.size} statements"
  unless wrong.isEmpty do throwError "{wrong.size}\n{"\n\n".intercalate wrong.toList}"

end Distill.Tests.NonsenseWords
