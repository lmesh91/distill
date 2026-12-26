import Distill.Course
import Tests.CodeViewLib

/-!
What the pages for people who begin say is true: each proof in them is verified, without a warning, and its Lean checks by itself.
In the table of `docs/first-proof.md`, what is said not to be read is not read, and what to write instead is.
-/

namespace Distill.Tests.Guide

open Lean Elab Command

/-- The blocks of a page between lines of ``` that begin with a theorem -/
def proofsIn (page : String) : List String := Id.run do
  let mut found := []
  let mut block? : Option (List String) := none
  for line in page.splitOn "\n" do
    match block? with
    | none => if line.startsWith "```" then block? := some []
    | some block =>
      if line.startsWith "```" then
        if block.getLast?.any (·.startsWith "distill theorem") then found := found ++ ["\n".intercalate block.reverse]
        block? := none
      else block? := some (line :: block)
  return found

run_cmd below "open Distill Distill.English" do
  let mut wrong := #[]
  for (path, count) in [("../docs/first-proof.md", 5), ("../README.md", 1)] do
    let proofs := proofsIn (← IO.FS.readFile path)
    unless proofs.length == count do throwError "{path} has {proofs.length} proofs, and not {count}"
    for proof in proofs do
      let said ← (← read).messagesOf (proof ++ "\n")
      unless said.isEmpty do wrong := wrong.push s!"{path}:\n{proof}\n{said}"; continue
      if let some problem ← codeViewProblem? (← read) (proof ++ "\n") then wrong := wrong.push s!"{path}: Code view\n{problem}"
  -- The document that the question mark opens
  let guide ← IO.FS.readFile "../src/lib/guide.lean"
  let header := "import Distill.Course\nopen Distill Distill.English\n"
  unless guide.startsWith header do throwError "the guide begins with something else"
  let body := (guide.drop header.length).toString
  unless (body.splitOn "distill theorem ").length == 8 do throwError "the guide has another number of theorems"
  let said ← (← read).messagesOf body
  unless said.isEmpty do wrong := wrong.push s!"guide.lean:\n{said}"
  let blocks := body.splitOn "\n\n"
  let definitions := "\n\n".intercalate (blocks.filter (·.startsWith "distill def"))
  let state ← above s!"open Distill Distill.English\n{definitions}\n"
  for proof in blocks.filter (·.startsWith "distill theorem") do
    if let some problem ← codeViewProblem? state (proof ++ "\n") then wrong := wrong.push s!"guide.lean: Code view\n{problem}"
  let rows := (← IO.FS.readFile "../docs/first-proof.md").splitOn "\n" |>.filter (·.startsWith "| ") |>.drop 2
  unless rows.length == 5 do throwError "the table has {rows.length} rows"
  for row in rows do
    let [_, no, yes, _] := (row.splitOn "|").map (·.trimAscii.toString) | throwError "no row: {row}"
    let errorsFor (sentence : String) : Proofs (List String) := do
      let claim := if ["Let ", "Suppose ", "Consider "].any (fun w => sentence.startsWith w) && (sentence.splitOn "If ").length == 1 then " Then 1 = 1." else ""
      let (_, messages) ← (← read).check s!"distill theorem t\n  {sentence}{claim}\nproof\n  Proof omitted.\n"
      messages.toList.filter (·.severity == .error) |>.mapM (·.toString)
    if (← errorsFor no).isEmpty then wrong := wrong.push s!"this is read: {no}"
    let errors ← errorsFor yes
    unless errors.isEmpty do wrong := wrong.push s!"this is not read: {yes}\n{errors}"
  unless wrong.isEmpty do throwError ("\n\n".intercalate wrong.toList)

end Distill.Tests.Guide
