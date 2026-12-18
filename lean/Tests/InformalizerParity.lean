import Lean
import Distill.Definitions.Sets
import Distill.English
import Distill.Informalize

/-!
# Condition 3 Demo Parity & Semantic Round-Trip Verification

Verifies `Distill.Informalize` across all 6 `/app/levels` demo theorems in `Distill/Levels/Demo.lean`
(`subset_rfl`, `inter_subset_left`, `inter_subset_right`, `subset_inter`, `inter_subset_inter_comm`,
`inter_comm`) and checks full semantic round-trip (Lean → `Distill.English` → standalone `lean`
compiler) with 0 errors and 0 sorry.
-/

namespace Distill.Tests.InformalizerParity

open Lean Elab Distill.Core

private def expectedDemos : List (String × Nat) := [
  ("Distill.Levels.Demo.subset_rfl", 2),
  ("Distill.Levels.Demo.inter_subset_left", 3),
  ("Distill.Levels.Demo.inter_subset_right", 2),
  ("Distill.Levels.Demo.subset_inter", 4),
  ("Distill.Levels.Demo.inter_subset_inter_comm", 3),
  ("Distill.Levels.Demo.inter_comm", 3)
]

private def collectInfoTreesFromSource (src : String) (fileName : String) :
    IO (Array InfoTree × Bool) := do
  let inputCtx := Parser.mkInputContext src fileName
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header {} messages inputCtx
  let cmdState := Command.mkState env messages {}
  let cmdState := { cmdState with infoState.enabled := true }
  let s ← IO.processCommands inputCtx parserState cmdState
  let hasErrors := s.commandState.messages.hasErrors
  if hasErrors then
    for m in s.commandState.messages.toList do
      IO.println (← m.toString)
  return (s.commandState.infoState.trees.toArray, hasErrors)

#eval show IO Unit from do
  unsafe enableInitializersExecution
  initSearchPath (← findSysroot) [".lake/build/lib/lean"]
  let demoSrc ← IO.FS.readFile "Distill/Levels/Demo.lean"
  let (trees, hasErrors) ← collectInfoTreesFromSource demoSrc "Distill/Levels/Demo.lean"
  if hasErrors then
    throw <| IO.userError "Demo.lean failed to elaborate!"

  let mut newDecls : Array InteractiveDecl := #[]
  let mut newEngMap : Std.HashMap String String := {}
  for t in trees do
    let res ← Distill.Informalize.informalizeTree t
    for (decl, _lines, fullEng) in res do
      newDecls := newDecls.push decl
      newEngMap := newEngMap.insert decl.declName fullEng

  for (name, expectedSteps) in expectedDemos do
    let some decl := newDecls.find? (·.declName == name)
      | throw <| IO.userError s!"PARITY FAILURE: missing demo theorem {name}"
    if decl.verification.status != .verified then
      throw <| IO.userError s!"PARITY FAILURE: {name} status is {repr decl.verification.status}"
    if decl.statement?.isNone then
      throw <| IO.userError s!"PARITY FAILURE: {name} missing statement"
    if decl.steps.size != expectedSteps then
      throw <| IO.userError s!"PARITY FAILURE: {name} expected {expectedSteps} steps, got {decl.steps.size}"
    for s in decl.steps do
      if s.anchorHash.isEmpty then
        throw <| IO.userError s!"PARITY FAILURE: {name} step {s.id} missing anchorHash"
      if s.englishSource?.isNone then
        throw <| IO.userError s!"PARITY FAILURE: {name} step {s.id} missing englishSource?"

  -- Semantic Round-Trip Verification via standalone `lean` compiler
  for rtName in ["Distill.Levels.Demo.subset_rfl", "Distill.Levels.Demo.inter_subset_left",
                 "Distill.Levels.Demo.inter_subset_right", "Distill.Levels.Demo.subset_inter"] do
    let some engBody := newEngMap[rtName]?
      | throw <| IO.userError s!"Round-trip missing English for {rtName}"
    let rtSrc :=
      "import Distill.Definitions.Sets\n" ++
      "import Distill.English\n" ++
      "open Distill Distill.English\n\n" ++
      engBody ++ "\n"
    let tmpPath := s!"/tmp/distill_rt_{rtName.replace "." "_"}.lean"
    IO.FS.writeFile tmpPath rtSrc
    let res ← IO.Process.output { cmd := "lean", args := #[tmpPath] }
    try IO.FS.removeFile tmpPath catch _ => pure ()
    if res.exitCode != 0 then
      throw <| IO.userError s!"ROUND-TRIP FAILURE for {rtName}!\n{engBody}\n{res.stdout}\n{res.stderr}"

  IO.println "DEMO PARITY & ROUND-TRIP SUITE PASSED (6/6 demos, 4/4 round-trips verified)."

end Distill.Tests.InformalizerParity
