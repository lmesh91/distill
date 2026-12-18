import Lean
import Distill.Definitions.Sets
import Distill.English
import Distill.Informalize

/-!
# Independent Extensibility Evaluation (`Set.Diff` & `Set.Empty`)

Tests adding two brand-new mathematical constructs — Set Difference (`Set.Diff`, `A \ B`,
`@[distill_name difference]`) and Empty Set (`Set.Empty`, `∅`, `@[distill_name empty set]`) —
purely in a standalone file WITHOUT modifying any file under `lean/Distill/`.
-/

namespace Distill.Tests.ExtensibilityCheck

open Lean Meta Elab Command Distill Distill.Core Distill.English

/-! ## 1. Brand-new definitions registered with `@[distill_name ...]` (14 lines total) -/

/-- The set difference `A \ B` consists of all elements in `A` that are not in `B`. -/
@[distill_name difference]
def Set.Diff (A B : Set α) : Set α where
  mem x := x ∈ A ∧ x ∉ B

instance : SDiff (Set α) where
  sdiff := Set.Diff

/-- The empty set `∅` contains no elements. -/
@[distill_name empty set]
def Set.Empty : Set α where
  mem _ := False

instance : EmptyCollection (Set α) where
  emptyCollection := Set.Empty

/-! ## 2. Check (a): Registry lookup for both new `@[distill_name]` concepts -/

run_meta do
  let env ← getEnv
  let some diffByPhrase := findByPhrase? env "difference"
    | throwError "Registry failed to resolve phrase 'difference'"
  let some diffByDecl := findByDecl? env ``Set.Diff
    | throwError "Registry failed to resolve decl ``Set.Diff"
  if diffByPhrase.declName != ``Set.Diff || diffByDecl.phrase != "difference" then
    throwError "Registry mismatch for Set.Diff"

  let some emptyByPhrase := findByPhrase? env "empty set"
    | throwError "Registry failed to resolve phrase 'empty set'"
  let some emptyByDecl := findByDecl? env ``Set.Empty
    | throwError "Registry failed to resolve decl ``Set.Empty"
  if emptyByPhrase.declName != ``Set.Empty || emptyByDecl.phrase != "empty set" then
    throwError "Registry mismatch for Set.Empty"

  logInfo "CHECK (a) PASSED: @[distill_name difference] and @[distill_name empty set] registered and resolved."

/-! ## 3. Check (b): New theorems in BOTH Lean and verbatim `distill theorem ... proof ...` -/

-- 3a. Set difference subset (`A \ B ⊆ A`) — pure English proof works out of the box
@[distill_name lean subset property of difference]
theorem diff_subset {A B : Set α} : A \ B ⊆ A := by
  intro x hx
  have ha : x ∈ A := hx.1
  exact ha

distill theorem subset property of difference
  Let A and B be sets.
  Then A \ B ⊆ A.
proof
  By the definition of subset, it suffices to show that if x ∈ A \ B, x ∈ A.
  Let x ∈ A \ B.
  Because x ∈ A \ B, we have that x ∈ A by the definition of difference.

-- 3b. Difference-intersection subset (`(A \ B) ∩ C ⊆ A`) — pure English proof works out of the box
@[distill_name lean diff inter subset]
theorem diff_inter_subset {A B C : Set α} : (A \ B) ∩ C ⊆ A := by
  intro x hx
  have hab : x ∈ A \ B := hx.1
  have ha : x ∈ A := hab.1
  exact ha

distill theorem subset property of difference and intersection
  Let A, B, and C be sets.
  Then (A \ B) ∩ C ⊆ A.
proof
  By the definition of subset, it suffices to show that if x ∈ (A \ B) ∩ C, x ∈ A.
  Let x ∈ (A \ B) ∩ C.
  Because x ∈ (A \ B) ∩ C, we have that x ∈ A \ B by the definition of intersection.
  Because x ∈ A \ B, we have that x ∈ A by the definition of difference.

-- 3c. Difference with self (`A \ A ⊆ ∅`) — uses BOTH `Set.Diff` and `Set.Empty` in pure English
-- Note: `(∅ : Set _)` annotation is needed inside `x ∈ ...` because `EmptyCollection` is polymorphic.
@[distill_name lean self difference empty]
theorem diff_self_subset_empty {A : Set α} : A \ A ⊆ ∅ := by
  intro x hx
  have ha : x ∈ A := hx.1
  have hna : x ∉ A := hx.2
  exact hna ha

distill theorem self difference empty
  Let A be sets.
  Then A \ A ⊆ ∅.
proof
  By the definition of subset, it suffices to show that if x ∈ A \ A, x ∈ (∅ : Set _).
  Let x ∈ A \ A.
  Because x ∈ A \ A, we have that x ∈ A by the definition of difference.
  Because x ∈ A \ A, we have that x ∉ A by the definition of difference.
  Since x ∈ A and x ∉ A, x ∈ (∅ : Set _) by the definition of empty set.

-- 3d. Empty set subset (`∅ ⊆ A`) — works directly with singular `Let A be a set.`,
-- bare `Let x ∈ ∅.`, and `False.elim` automation with ZERO helper lemmas!
@[distill_name lean empty set subset]
theorem empty_subset {A : Set α} : ∅ ⊆ A := by
  intro x hx
  exact False.elim hx

distill theorem empty set subset
  Let A be a set.
  Then ∅ ⊆ A.
proof
  Let x ∈ ∅.
  Since x ∈ ∅, x ∈ A by the definition of empty set.

/-! ## 4. Check (c): `isDefEq` between Lean and English theorem statements (0 sorry) -/

run_meta do
  let env ← getEnv
  let pairs : List (Name × Name) := [
    (``diff_subset, ``subset_property_of_difference),
    (``diff_inter_subset, ``subset_property_of_difference_and_intersection),
    (``diff_self_subset_empty, ``self_difference_empty),
    (``empty_subset, ``empty_set_subset)
  ]
  for (leanName, engName) in pairs do
    let some leanInfo := env.find? leanName
      | throwError "Missing Lean theorem {leanName}"
    let some engInfo := env.find? engName
      | throwError "Missing English theorem {engName}"
    let u := Level.param `u_ext_check
    let leanTy := leanInfo.instantiateTypeLevelParams [u]
    let engTy := engInfo.instantiateTypeLevelParams [u]
    if !(← isDefEq leanTy engTy) then
      throwError "Statements NOT isDefEq for {leanName} vs {engName}!\nLean: {leanTy}\nEnglish: {engTy}"
    let ax1 ← Lean.collectAxioms leanName
    let ax2 ← Lean.collectAxioms engName
    if ax1.contains ``sorryAx || ax2.contains ``sorryAx then
      throwError "Proof contains sorryAx in {leanName} or {engName}!"
  logInfo "CHECK (b) & (c) PASSED: All 4 Lean/English theorem pairs are isDefEq with 0 sorry."

/-! ## 5. Check (d): Informalize Lean theorems via `Distill.Informalize.informalizeTree` -/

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

private def richTextToPlain (rt : RichText) : String :=
  String.join <| rt.toList.map fun
    | .text s => s
    | .math s => s!"${s}$"
    | .code s => s!"`{s}`"
    | .atom info children =>
      let inner := String.join <| children.toList.map fun
        | .text s => s
        | .math s => s!"${s}$"
        | .code s => s!"`{s}`"
        | _ => ""
      s!"[{info.title} -> {info.leanName?.getD "?"}:{inner}]"

#eval show IO Unit from do
  unsafe enableInitializersExecution
  initSearchPath (← findSysroot) [".lake/build/lib/lean"]
  let testSrc :=
    "import Distill.Definitions.Sets\n" ++
    "import Distill.English\n" ++
    "open Distill Distill.English\n\n" ++
    "@[distill_name difference]\n" ++
    "def Set.Diff (A B : Set α) : Set α where\n" ++
    "  mem x := x ∈ A ∧ x ∉ B\n" ++
    "instance : SDiff (Set α) where\n" ++
    "  sdiff := Set.Diff\n\n" ++
    "@[distill_name empty set]\n" ++
    "def Set.Empty : Set α where\n" ++
    "  mem _ := False\n" ++
    "instance : EmptyCollection (Set α) where\n" ++
    "  emptyCollection := Set.Empty\n\n" ++
    "@[distill_name subset property of difference]\n" ++
    "theorem diff_subset {A B : Set α} : A \\ B ⊆ A := by\n" ++
    "  intro x hx\n" ++
    "  have ha : x ∈ A := hx.1\n" ++
    "  exact ha\n\n" ++
    "@[distill_name empty set subset]\n" ++
    "theorem empty_subset {A : Set α} : ∅ ⊆ A := by\n" ++
    "  intro x hx\n" ++
    "  exact False.elim hx\n"
  let (trees, hasErrors) ← collectInfoTreesFromSource testSrc "ExtensibilityInline.lean"
  if hasErrors then
    throw <| IO.userError "Inline extensibility source failed to elaborate!"
  let mut foundDiff := false
  let mut foundEmpty := false
  let mut diffConceptInSteps := false
  let mut emptyConceptInSteps := false
  for t in trees do
    let res ← Distill.Informalize.informalizeTree t
    for (decl, _lines, fullEng) in res do
      if decl.declName == "diff_subset" then
        foundDiff := true
        if decl.title? != some "subset property of difference" then
          throw <| IO.userError s!"Unexpected title for diff_subset: {repr decl.title?}"
        for s in decl.steps do
          let plain := richTextToPlain s.text
          if (plain.splitOn "difference").length > 1 then
            diffConceptInSteps := true
      if decl.declName == "empty_subset" then
        foundEmpty := true
        if decl.title? != some "empty set subset" then
          throw <| IO.userError s!"Unexpected title for empty_subset: {repr decl.title?}"
        for s in decl.steps do
          let plain := richTextToPlain s.text
          if (plain.splitOn "empty set").length > 1 then
            emptyConceptInSteps := true
      IO.println s!"=== INFORMALIZED: {decl.declName} (title={repr decl.title?}) ==="
      if let some st := decl.statement? then
        IO.println s!"  STMT UI: {richTextToPlain st}"
      for s in decl.steps do
        IO.println s!"  STEP {s.id} [{s.kind}]: UI = {richTextToPlain s.text}"
        IO.println s!"          ENG = {s.englishSource?.getD "<none>"}"
      IO.println s!"  FULL ENG:\n{fullEng}"
  if !foundDiff || !foundEmpty then
    throw <| IO.userError "Missing informalized declarations!"
  IO.println s!"CHECK (d) SUMMARY: titles & notation rendered cleanly; definition phrase 'difference' in proof steps = {diffConceptInSteps}, 'empty set' in proof steps = {emptyConceptInSteps}."

end Distill.Tests.ExtensibilityCheck
