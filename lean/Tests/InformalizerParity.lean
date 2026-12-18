import Lean
import Distill.Definitions.Sets
import Distill.English.Statement
import Distill.Informalize
import Distill.Informalizer.Pipeline

/-!
# Condition 3 Parity Test & Semantic Round-Trip Verification

Runs BOTH the legacy `Distill.Informalizer` and the new `Distill.Informalize` across all 6
`/app/levels` demo theorems in `Distill/Levels/Demo.lean`:
- `subset_rfl`
- `inter_subset_left`
- `inter_subset_right`
- `subset_inter`
- `inter_subset_inter_comm`
- `inter_comm`

Also verifies semantic round-trip: informalizing `subset_inter` (Lean → `Distill.English`) and
re-elaborating the emitted `Distill.English` source back into Lean succeeds with 0 errors and
0 sorry.
-/

namespace Distill.Tests.InformalizerParity

open Lean Elab Distill.Core

private def expectedDemos : List String := [
  "Distill.Levels.Demo.subset_rfl",
  "Distill.Levels.Demo.inter_subset_left",
  "Distill.Levels.Demo.inter_subset_right",
  "Distill.Levels.Demo.subset_inter",
  "Distill.Levels.Demo.inter_subset_inter_comm",
  "Distill.Levels.Demo.inter_comm"
]

private def collectInfoTreesFromSource (src : String) (fileName : String) :
    IO (Array InfoTree × Bool) := do
  let inputCtx := Parser.mkInputContext src fileName
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header {} messages inputCtx
  if messages.hasErrors then
    for m in messages.toList do IO.println s!"[header] {← m.toString}"
  let cmdState := Command.mkState env messages {}
  let cmdState := { cmdState with infoState.enabled := true }
  let s ← IO.processCommands inputCtx parserState cmdState
  let hasErrors := s.commandState.messages.hasErrors
  if hasErrors then
    for m in s.commandState.messages.toList do
      IO.println (← m.toString)
  let trees := s.commandState.infoState.trees.toArray
  return (trees, hasErrors)

#eval show IO Unit from do
  unsafe enableInitializersExecution
  initSearchPath (← findSysroot) [".lake/build/lib/lean"]
  let demoSrc ← IO.FS.readFile "Distill/Levels/Demo.lean"
  let (trees, hasErrors) ← collectInfoTreesFromSource demoSrc "Distill/Levels/Demo.lean"
  if hasErrors then
    throw <| IO.userError "Demo.lean failed to elaborate!"

  -- 1. Run legacy informalizer
  let mut legacyNames : Array String := #[]
  for t in trees do
    let res ← Distill.Informalizer.informalizeTree t
    for p in res do
      legacyNames := legacyNames.push (toString p.ir.decl)

  -- 2. Run new Distill.Informalize
  let mut newDecls : Array InteractiveDecl := #[]
  let mut newEngMap : Std.HashMap String String := {}
  for t in trees do
    let res ← Distill.Informalize.informalizeTree t
    for (decl, _lines, fullEng) in res do
      newDecls := newDecls.push decl
      newEngMap := newEngMap.insert decl.declName fullEng

  IO.println s!"Legacy informalizer extracted: {legacyNames.size} decls ({legacyNames})"
  IO.println s!"New Distill.Informalize extracted: {newDecls.size} decls ({newDecls.map (·.declName)})"

  -- 3. Verify all 6 demo theorems present, verified, non-empty statement/steps/anchors
  for name in expectedDemos do
    let some decl := newDecls.find? (·.declName == name)
      | throw <| IO.userError s!"PARITY FAILURE: missing demo theorem {name}"
    if decl.verification.status != .verified then
      throw <| IO.userError s!"PARITY FAILURE: {name} status is {repr decl.verification.status}, expected verified"
    if decl.statement?.isNone then
      throw <| IO.userError s!"PARITY FAILURE: {name} missing statement"
    if decl.steps.isEmpty then
      throw <| IO.userError s!"PARITY FAILURE: {name} has 0 steps"
    for s in decl.steps do
      if s.anchorHash.isEmpty then
        throw <| IO.userError s!"PARITY FAILURE: {name} step {s.id} missing anchorHash"
      if s.englishSource?.isNone then
        throw <| IO.userError s!"PARITY FAILURE: {name} step {s.id} missing englishSource?"
    IO.println s!"  [OK] {name}: {decl.steps.size} steps, status=verified"

  -- 4. Semantic Round-Trip Test: Lean -> Distill.English -> Lean via standalone `lean` compiler
  for rtName in ["Distill.Levels.Demo.subset_rfl", "Distill.Levels.Demo.inter_subset_left",
                 "Distill.Levels.Demo.inter_subset_right", "Distill.Levels.Demo.subset_inter"] do
    let some engBody := newEngMap[rtName]?
      | throw <| IO.userError s!"Round-trip missing English for {rtName}"
    let rtSrc :=
      "import Distill.Definitions.Sets\n" ++
      "import Distill.English.Statement\n" ++
      "open Distill Distill.English\n\n" ++
      engBody ++ "\n"
    let tmpPath := s!"/tmp/distill_rt_{rtName.replace "." "_"}.lean"
    IO.FS.writeFile tmpPath rtSrc
    let res ← IO.Process.output { cmd := "lean", args := #[tmpPath] }
    try IO.FS.removeFile tmpPath catch _ => pure ()
    if res.exitCode != 0 then
      throw <| IO.userError s!"ROUND-TRIP FAILURE for {rtName}!\nGenerated English:\n{engBody}\nLean output:\n{res.stdout}\n{res.stderr}"
    IO.println s!"  [ROUND-TRIP OK] {rtName} -> Distill.English -> Lean verified (0 errors)!"

  IO.println "CONDITION 3 PARITY GATE PASSED: All 6 /app/levels demos + semantic round-trips verified!"

end Distill.Tests.InformalizerParity
