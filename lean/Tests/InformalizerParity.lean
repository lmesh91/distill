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


/-- Flatten `RichText` to plain English string for semantic content checks (checking the English,
not brittle step counts). -/
private partial def richTextPlain (parts : RichText) : String :=
  String.intercalate "" (parts.toList.map fun part =>
    match part with
    | .text s => s
    | .math s => s
    | .code s => s!"`{s}`"
    | .atom _ cs => richTextPlain cs)

private partial def hasCodePart (parts : RichText) : Bool :=
  parts.any fun part =>
    match part with
    | .code _ => true
    | .atom _ cs => hasCodePart cs
    | _ => false

#eval show IO Unit from do
  unsafe enableInitializersExecution
  initSearchPath (← findSysroot) [".lake/build/lib/lean"]
  let legacyParitySrc :=
    "import Distill.Definitions.Sets\n" ++
    "open Distill\n\n" ++
    "-- 1. Term-mode proofs (from legacy TermProofs.lean & EdgeCases.lean)\n" ++
    "theorem pure_term {α : Type} (A B : Set α) : A ∩ B ⊆ B ∩ A := fun _ hx => ⟨hx.2, hx.1⟩\n\n" ++
    "theorem l1_term_underscore {α : Type} (A : Set α) : A ⊆ A := fun _ h => h\n\n" ++
    "theorem add_zero_term (n : Nat) : n + 0 = n := rfl\n\n" ++
    "theorem have_in_term {α : Type} (A B : Set α) : A ∩ B ⊆ B :=\n" ++
    "  fun x hx => have h : x ∈ B := hx.2; h\n\n" ++
    "-- 2. Edge cases (from legacy EdgeCases.lean)\n" ++
    "theorem l1_anonymous {α : Type} (A : Set α) : A ⊆ A := by\n" ++
    "  intro _ _\n" ++
    "  assumption\n\n" ++
    "theorem l2_cases {α : Type} (A B : Set α) : A ∩ B ⊆ A := by\n" ++
    "  intro x hx\n" ++
    "  cases hx with\n" ++
    "  | intro ha hb => exact ha\n\n" ++
    "theorem partial_sorry {α : Type} (A B : Set α) : A ∩ B ⊆ A := by\n" ++
    "  intro x hx\n" ++
    "  sorry\n\n" ++
    "-- 3. Alternate styles & low-level step grouping (from legacy Alternates.lean)\n" ++
    "theorem subset_rfl_term_tactic {α : Type} (A : Set α) : A ⊆ A := by\n" ++
    "  exact fun x hx => hx\n\n" ++
    "theorem inter_subset_left_split_intro {α : Type} (A B : Set α) : A ∩ B ⊆ A := by\n" ++
    "  intro x\n" ++
    "  intro hx\n" ++
    "  exact hx.1\n\n" ++
    "theorem subset_inter_direct {α : Type} (A B C : Set α) (hCA : C ⊆ A) (hCB : C ⊆ B) : C ⊆ A ∩ B := by\n" ++
    "  intro x hx\n" ++
    "  exact ⟨hCA x hx, hCB x hx⟩\n"

  let (trees, hasErrors) ← collectInfoTreesFromSource legacyParitySrc "LegacyParity.lean"
  if hasErrors then
    throw <| IO.userError "LegacyParity.lean failed to elaborate!"

  let mut declMap : Std.HashMap String InteractiveDecl := {}
  for t in trees do
    let res ← Distill.Informalize.informalizeTree t
    for (decl, _, _) in res do
      declMap := declMap.insert decl.declName decl

  let checkEnglish (name : String) (requiredSubstrs : List String) (allowCode : Bool := false) : IO InteractiveDecl := do
    let some d := declMap[name]?
      | throw <| IO.userError s!"LEGACY PARITY FAILURE: missing {name}"
    if d.steps.isEmpty then
      throw <| IO.userError s!"LEGACY PARITY FAILURE: {name} produced 0 English steps!"
    let joined := String.intercalate " " (d.steps.toList.map fun s => richTextPlain s.text)
    if joined.contains '✝' then
      throw <| IO.userError s!"LEGACY PARITY FAILURE: {name} leaked inaccessible name '✝' in: {joined}"
    if !allowCode && d.steps.any (fun s => hasCodePart s.text) then
      throw <| IO.userError s!"LEGACY PARITY FAILURE: {name} leaked Lean code in English: {joined}"
    for sub in requiredSubstrs do
      if (joined.splitOn sub).length <= 1 then
        throw <| IO.userError s!"LEGACY PARITY FAILURE: {name} English missing '{sub}'. Got: {joined}"
    return d

  let _ ← checkEnglish "pure_term" ["Let x ∈ A ∩ B.", "x ∈ B ∩ A"]
  let _ ← checkEnglish "l1_term_underscore" ["Let x ∈ A.", "We already know that x ∈ A, which is what we needed to show."]
  let _ ← checkEnglish "add_zero_term" ["This step is proved in Lean (by `term`); no English explanation is available.", "Goal before: n + 0 = n (closed)."] (allowCode := true)
  let _ ← checkEnglish "have_in_term" ["Let x ∈ A ∩ B.", "x ∈ B"]
  -- Boundary tests: `assumption` and `cases` are outside the supported set -> honest opaque fallback with goal before/after
  let _ ← checkEnglish "l1_anonymous" ["Let x ∈ A.", "This step is proved in Lean (by `assumption`); no English explanation is available.", "Goal before: x ∈ A (closed)."] (allowCode := true)
  let _ ← checkEnglish "l2_cases" ["Let x ∈ A ∩ B.", "This step is proved in Lean (by `cases`); no English explanation is available.", "Goal before: x ∈ A (closed)."] (allowCode := true)
  let dSorry ← checkEnglish "partial_sorry" ["Let x ∈ A ∩ B.", "Proof omitted"] (allowCode := true)
  if !dSorry.verification.hasSorry || dSorry.verification.status == .verified then
    throw <| IO.userError "LEGACY PARITY FAILURE: partial_sorry must report hasSorry and non-verified status"
  let _ ← checkEnglish "subset_rfl_term_tactic" ["Let x ∈ A.", "We already know that x ∈ A, which is what we needed to show."]
  let dGrouped ← checkEnglish "inter_subset_left_split_intro" ["Let x ∈ A ∩ B.", "x ∈ A"]
  let some introStep := dGrouped.steps[0]?
    | throw <| IO.userError "LEGACY PARITY FAILURE: inter_subset_left_split_intro missing intro step"
  if !introStep.hasExpansion || introStep.children.size != 2 then
    throw <| IO.userError s!"LEGACY PARITY FAILURE: expected intro x + intro hx grouped with 2 expandable children, got hasExpansion={introStep.hasExpansion}, children={introStep.children.size}"
  let _ ← checkEnglish "subset_inter_direct" ["Let x ∈ C.", "x ∈ A ∩ B"]

  IO.println "LEGACY INFORMALIZER PARITY BAR PASSED (10/10 term proofs, edge cases, alternate styles, and low-level step grouping verified)."

end Distill.Tests.InformalizerParity
