import Distill.Course
import Tests.CodeViewLib

/-!
# Details are found when somebody asks for them

A check keeps what it takes to find out what a step leaves to the reader (`Distill.Core.DetailsOnDemand`). The page is told that there is something, and asks for it with
`Distill.expandStep` when the reader opens the step. So what it gets then must be what an inspection with all details says, nothing may be found before, and nothing twice.
-/

namespace Distill.Tests.DetailsOnDemand

open Lean Elab Command Distill Distill.Core Distill.English

private def read (state : Command.State) (text : String) : IO (Array CheckedCommand) := do
  let input := Parser.mkInputContext text "details"
  let state := { state with messages := {}, infoState := { enabled := true } }
  return CheckedCommand.allFrom input.fileMap (← IO.processCommandsIncrementally input {} state none).initialSnap

/-- The steps with what `expandStep` gives for those that only say that they have something. -/
private partial def opened (trees : Array InfoTree) (decl : String) (steps : Array InteractiveStep) : IO (Array InteractiveStep) :=
  steps.mapM fun step => do
    if step.hasExpansion && step.children.isEmpty then return { step with children := ← expandStepInTrees trees { decl, stepId := step.id } }
    return { step with children := ← opened trees decl step.children }

/-- How many steps have details that come later, and where they are not what an inspection with all of them says. -/
private def compared (name : String) (state : Command.State) (text : String) : CommandElabM (Nat × Array String) := do
  let commands ← read state text
  let trees := commands.filterMap (·.tree?)
  let translated (isOnDemand : Bool) := return (← ({} : TranslatedDocument).update commands (first? := state.env) (isOnDemand := isOnDemand)).inspection
  let (sent, whole) := (← translated true, ← translated false)
  unless sent.isVerified == whole.isVerified do throwError "[{name}] has another verdict without its details"
  let mut (count, wrong) := (0, #[])
  for (d, all) in sent.declarations.zip whole.declarations do
    let later := (allSteps d.steps).filter fun s => s.hasExpansion && s.children.isEmpty
    count := count + later.size
    for (s, t) in (allSteps (← opened trees d.declName d.steps)).zip (allSteps all.steps) do
      if s.hasExpansion && s.children.isEmpty then wrong := wrong.push s!"[{name}] “{s.englishSource?.getD ""}” opens to nothing"
      else unless (toJson s).compress == (toJson t).compress do
        wrong := wrong.push s!"[{name}] {(toJson s).compress}\n\nbut with all details it is\n\n{(toJson t).compress}"
  return (count, wrong)

run_cmd do
  let header := "open Distill Distill.Set Distill.English\nset_option linter.unusedVariables false\n"
  let definitions := (← IO.FS.readFile "../scripts/survey/corpus/Preliminaries.lean").replace "import Distill.Course\n" ""
  let above ← above (header ++ definitions)
  let mut (count, wrong) := (0, #[])
  for written in ((← IO.FS.readFile "../tests/student/proofs.txt").splitOn "=== ").tail do
    let (first :: body) := written.splitOn "\n" | continue
    let (_ :: name) := first.splitOn " " | continue
    let name := " ".intercalate name
    let (more, here) ← compared name above.state s!"distill theorem {name}\n{("\n".intercalate body).trimAsciiEnd}\n"
    (count, wrong) := (count + more, wrong ++ here)
  -- What a step leaves to the reader can be nothing but the sentence again, and after the end of a proof there is nothing.
  let more := ["distill theorem said again
  Let a be an integer. Suppose a is not odd. Then a is even.
proof
  We have that a is not odd, so a is even."]
  let sets := ((← IO.FS.readFile "Tests/SetsOfThings.lean").splitOn "\ndistill theorem ").tail.map fun text =>
    "distill theorem " ++ "\n".intercalate ((text.splitOn "\n").takeWhile fun line => line.startsWith " " || line == "proof" || line == (text.splitOn "\n").head!)
  let afterTheEnd := ["r7", "a wrong claim", "an or after the end", "names and ifs after the end"]
  let sets := sets.filter fun text => afterTheEnd.any fun name => text.startsWith s!"distill theorem {name}\n"
  unless sets.length == afterTheEnd.length do throwError "{sets.length} of the proofs about sets are found"
  for text in more ++ sets do
    let (more, here) ← compared ((text.splitOn "\n").head!) above.state (text ++ "\n")
    (count, wrong) := (count + more, wrong ++ here)
  unless wrong.isEmpty do throwError "{count} steps with details, and {wrong.size} are wrong:\n{"\n".intercalate wrong.toList}"
  logInfo m!"{count} steps have details that come when they are opened"
  if count < 150 then throwError "only {count} steps have details that come later: this says too little"

/-! ## A wrong detail, and one that is looked at twice -/

/-- These details are not true, or cannot be found at all. Checking the step cannot notice, since nobody looks at them, and who opens it is told that there is no explanation. -/
private def unexplained : String := "open Lean Elab Tactic Distill Distill.Core Distill.English
namespace Distill.English
elab (name := dtWrong) \"wrong_detail\" : tactic => do
  let start ← saveState
  sayOnDemand (discard <| recordValidatedEnglishDetail .justification \"We have that 1 = 2 by arithmetic.\" \"exact wrong\" (some start))
  evalTactic (← `(tactic| trivial))
elab (name := dtNone) \"no_detail\" : tactic => do
  sayOnDemand (throwError \"nobody can say this\")
  evalTactic (← `(tactic| trivial))
end Distill.English
theorem a : True := by
  wrong_detail
theorem b : True := by
  no_detail"

run_cmd do
  let commands ← read (Command.mkState (← getEnv) {} (Elab.async.set {} false)) unexplained
  if commands.any (·.hasErrors) then throwError "a detail is looked at before somebody asks"
  let trees := commands.filterMap (·.tree?)
  for decl in ["a", "b"] do
    let some step := (← inspectTrees trees .onDemand).declarations.find? (·.declName == decl) |>.bind (·.steps[0]?) | throwError "{decl} has no step"
    unless step.hasExpansion && step.children.isEmpty do throwError "{decl} says {(toJson step.children).compress} before somebody asks"
    let details ← expandStepInTrees trees { decl, stepId := step.id }
    unless details.size == 1 && details.all (·.isUnexplained) do throwError "{decl} opens to {(toJson details).compress}"
    if ((toJson details).compress.splitOn "1 = 2").length > 1 then throwError "a detail that is wrong is shown"

-- Two readers ask at the same time.
run_cmd do
  let times ← IO.mkRef (0 : Nat)
  let later ← DetailsOnDemand.of do
    IO.sleep 20
    times.modify (· + 1)
    return {}
  let readers ← (List.range 4).mapM fun _ => IO.asTask (prio := .dedicated) later.find
  for reader in readers do discard <| IO.ofExcept reader.get
  unless (← times.get) == 1 do throwError "the same details are found {← times.get} times"

end Distill.Tests.DetailsOnDemand
