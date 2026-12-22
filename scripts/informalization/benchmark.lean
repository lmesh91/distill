import Distill

/-!
The translation benchmark (#105). From `lean/`:

    lake exe benchmark [--write ../docs/informalization/benchmark.md]

It measures, as the median of 5 runs (25 for the demo levels):

1. **Demo levels.** The time to elaborate `Distill/Levels/Demo.lean` (its commands, after the
   imports are loaded), and to translate each level: everything after elaboration, i.e. what
   `Distill.inspect` does with the level's InfoTree (extraction, planning, rendering,
   highlighting and formula spans).
2. **Long proofs.** The same for a generated Lean proof of about 500 steps, and one twice as long.
3. **Long English proofs.** The same for proofs written in English, along with the time to check
   the Lean that they turn into.
4. **A large library.** The same English proof, when many other definitions have English names too.

Thresholds: translating takes no longer than elaborating, checking English takes at most 2.5 times
as long as checking its Lean, and doubling the length at most about doubles every time (a ratio of
at most 2.5). Names that a proof does not use make it take at most 1.5 times as long.

It prints the results, writes them as Markdown with `--write`, and exits with code 1 if a
threshold is not met.
-/

open Lean Elab Distill Distill.Core Distill.Informalize

def runs := 5
/-- The demo levels take milliseconds, so a busy machine would easily disturb a few runs. -/
def demoRuns := 25
/-- "At most about doubles". -/
def maxRatio : Float := 2.5

/-- How much longer checking English may take than checking the Lean it turns into. -/
def maxEnglishCost : Float := 2.5

/-- How much longer an English proof may take because of names that it does not use. -/
def maxLibraryCost : Float := 1.5

/-- How many of those there are. -/
def librarySize := 2000

def median (xs : Array Float) : Float :=
  let s := xs.qsort (· < ·)
  s[s.size / 2]!

def ms (nanos : Nat) : Float := nanos.toFloat / 1e6

/-- Elaborates the commands of `source` in `env`, which already has its imports. Returns their
InfoTrees and how long that took. -/
def elaborate' (env : Environment) (source fileName : String) :
    IO (Array InfoTree × Float × Environment) := do
  let inputCtx := Parser.mkInputContext source fileName
  let (_, parserState, messages) ← Parser.parseHeader inputCtx
  let opts := Elab.async.set {} false
  let cmdState := { Command.mkState env messages opts with infoState := { enabled := true } }
  let start ← IO.monoNanosNow
  let s ← IO.processCommands inputCtx parserState cmdState
  let infoState ← IO.wait s.commandState.infoState.substituteLazy
  let stop ← IO.monoNanosNow
  if s.commandState.messages.hasErrors then throw <| IO.userError s!"{fileName} has errors"
  return (infoState.trees.toArray, ms (stop - start), s.commandState.env)

def elaborate (env : Environment) (source fileName : String) : IO (Array InfoTree × Float) := do
  let (trees, time, _) ← elaborate' env source fileName
  return (trees, time)

/-- How long translating `trees` takes, and how many steps of English it gives. -/
def translateTime (trees : Array InfoTree) : IO (Float × Nat) := do
  let start ← IO.monoNanosNow
  let inspection ← inspectTrees trees
  let stop ← IO.monoNanosNow
  return (ms (stop - start), inspection.declarations.foldl (· + ·.steps.size) 0)

/-- The InfoTrees of the commands that contain a proof, with the declaration name. -/
def proofTrees (trees : Array InfoTree) : IO (Array (Name × InfoTree)) := do
  trees.filterMapM fun t => do
    let decls ← extractTree t
    return (decls.find? (!·.steps.isEmpty)).map (·.declName, t)

/-- A proof of `n` steps in the demo's language: membership in intersections built with
anonymous constructors and taken apart with projections. -/
def longProof (n : Nat) : String := Id.run do
  let mut out := "open Distill\n\n" ++
    "theorem long (A B : Set α) (x : α) (h0 : x ∈ A) (k : x ∈ B) : x ∈ A := by\n"
  let mut prev := "h0"
  let mut i := 1
  while i + 1 < n do
    out := out ++ s!"  have p{i} : x ∈ A ∩ B := ⟨{prev}, k⟩\n"
    out := out ++ s!"  have h{i} : x ∈ A := p{i}.left\n"
    prev := s!"h{i}"
    i := i + 2
  out := out ++ s!"  exact {prev}\n"
  return out

/-- The Lean that Code view shows for the English proofs in `trees`. -/
def leanVersion (trees : Array InfoTree) : IO String := do
  let mut out := "open Distill\n"
  for d in (← inspectTrees trees).declarations do
    out := out ++ s!"\n{d.leanHeader?.getD ""}\n"
    for step in d.steps do
      out := out ++ String.join (((step.leanSource?.getD "").splitOn "\n").map (s!"  {·}\n"))
  return out

/-- An English proof of `n` claims, up to 1035. Each is about one or two of 45 sets, so none repeats. -/
def longEnglishProof (n : Nat) : String := Id.run do
  let set (i : Nat) : String :=
    "S" ++ String.ofList ((toString i).toList.map fun c => Char.ofNat (c.toNat - '0'.toNat + '₀'.toNat))
  let k := 45
  let sets := (List.range k).map set
  let mut out := "open Distill Distill.English\n\ndistill theorem long english\n" ++
    s!"  Let T, {String.intercalate ", " sets}, and U be sets.\n  Suppose that T ⊆ U.\n"
  for s in sets do out := out ++ s!"  Suppose that T ⊆ {s}.\n"
  out := out ++ "  Then T ⊆ U.\nproof\n  Let x ∈ T.\n"
  let mut claims := 0
  for i in [0:k] do
    if claims < n then
      out := out ++ s!"  Because T ⊆ {set i} and x ∈ T, we have that x ∈ {set i} by the definition of subset.\n"
      claims := claims + 1
    for j in [0:i] do
      if claims < n then
        out := out ++ s!"  Because x ∈ {set i} and x ∈ {set j}, we have that x ∈ {set i} ∩ {set j} by the definition of intersection.\n"
        claims := claims + 1
  return out ++ "  Because T ⊆ U and x ∈ T, x ∈ U by the definition of subset.\n"

/-- Definitions with English names, LaTeX, notation to unfold and an extensionality lemma. -/
def largeLibrary (n : Nat) : String :=
  "open Distill\nclass Relates (α : Type) where relates : α → α → Prop\n" ++
  String.join ((List.range n).map fun i =>
    s!"\nstructure Kind{i} where\n  value : Nat\n" ++
    s!"\n@[distill_name notion{i}, distill_latex \"#1 \\\\sim_\{{i}} #2\", distill_unfold Relates.relates]\n" ++
    s!"def Notion{i} (a b : Kind{i}) : Prop := a.value = b.value\n" ++
    s!"\n@[distill_ext] theorem ext{i} \{a b : Kind{i}} (h : a.value = b.value) : a = b := by\n" ++
    "  cases a; cases b; cases h; rfl\n")

structure LevelResult where
  name : Name
  translate : Float
  deriving Inhabited

unsafe def main (args : List String) : IO UInt32 := do
  -- Imported once: every import keeps its memory until the process ends.
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let imports : Array Import := #[{ module := `Distill.Definitions.Sets }, { module := `Distill.Translate }]
  let env ← importModules imports {} (loadExts := true)
  let demoPath := "Distill/Levels/Demo.lean"
  let demo ← IO.FS.readFile demoPath
  -- 1. Demo levels.
  let mut elabTimes := #[]
  let mut fileTimes := #[]
  let mut levelTimes : Std.HashMap Name (Array Float) := {}
  let mut order := #[]
  for _ in [0:demoRuns] do
    let (trees, t) ← elaborate env demo demoPath
    elabTimes := elabTimes.push t
    fileTimes := fileTimes.push (← translateTime trees).1
    for (name, tree) in ← proofTrees trees do
      unless order.contains name do order := order.push name
      let (tt, _) ← translateTime #[tree]
      levelTimes := levelTimes.insert name ((levelTimes.getD name #[]).push tt)
  let elabTime := median elabTimes
  let levels := order.map fun n => ({ name := n, translate := median (levelTimes.getD n #[]) } : LevelResult)
  let allLevels := median fileTimes
  let levelsOk := allLevels ≤ elabTime
  -- 2. Long proofs.
  let lengths := #[500, 1000]
  let mut builds := lengths.map fun _ => #[]
  -- Take turns between the lengths, so that a slow moment of the machine affects both.
  let mut times := lengths.map fun _ => #[]
  let mut steps := lengths.map fun _ => 0
  for _ in [0:runs] do
    for i in [0:lengths.size] do
      let (trees, build) ← elaborate env (longProof lengths[i]!) s!"long{lengths[i]!}.lean"
      builds := builds.modify i (·.push build)
      let (t, count) ← translateTime trees
      times := times.modify i (·.push t)
      steps := steps.set! i count
  let longResults := (lengths.zip (times.map median)).zip steps |>.map fun ((n, t), count) => (n, t, count)
  let ratio := longResults[1]!.2.1 / longResults[0]!.2.1
  let buildTimes := builds.map median
  let longOk := ratio ≤ maxRatio && (longResults.zip buildTimes).all fun ((_, t, _), build) => t ≤ build
  -- 3. Long English proofs.
  let mut checks := lengths.map fun _ => #[]
  let mut translations := lengths.map fun _ => #[]
  let mut leanChecks := lengths.map fun _ => #[]
  for _ in [0:runs] do
    for i in [0:lengths.size] do
      let (trees, check) ← elaborate env (longEnglishProof lengths[i]!) s!"english{lengths[i]!}.lean"
      checks := checks.modify i (·.push check)
      let (t, _) ← translateTime trees
      translations := translations.modify i (·.push t)
      let (_, build) ← elaborate env (← leanVersion trees) s!"english{lengths[i]!} in Lean.lean"
      leanChecks := leanChecks.modify i (·.push build)
  let english := (lengths.zip (checks.map median)).zip (translations.map median)
    |>.map fun ((n, check), t) => (n, check, t)
  let (_, check₁, translate₁) := english[0]!
  let (_, check₂, translate₂) := english[1]!
  let leanTimes := leanChecks.map median
  let englishOk := check₂ / check₁ ≤ maxRatio && translate₂ / translate₁ ≤ maxRatio &&
    (english.zip leanTimes).all fun ((_, check, t), lean) => t ≤ check && check ≤ maxEnglishCost * lean
  -- 4. A large library. Taking turns again.
  let (_, _, libraryEnv) ← elaborate' env (largeLibrary librarySize) "library.lean"
  let bigEnv ← IO.FS.withTempDir fun dir => do
    writeModule libraryEnv (dir / "BenchmarkLibrary.olean")
    searchPathRef.modify (dir :: ·)
    enableInitializersExecution
    importModules (imports.push { module := `BenchmarkLibrary }) {} (loadExts := true)
  let mut libraryChecks := #[#[], #[]]
  let mut libraryTranslations := #[#[], #[]]
  for _ in [0:runs] do
    for i in [0:2] do
      let (trees, check) ← elaborate (if i == 0 then env else bigEnv) (longEnglishProof lengths[0]!) "library-user.lean"
      libraryChecks := libraryChecks.modify i (·.push check)
      libraryTranslations := libraryTranslations.modify i (·.push (← translateTime trees).1)
  let library := (libraryChecks.zip libraryTranslations).map fun (c, t) => (median c, median t)
  let libraryRatios := (library[1]!.1 / library[0]!.1, library[1]!.2 / library[0]!.2)
  let libraryOk := libraryRatios.1 ≤ maxLibraryCost && libraryRatios.2 ≤ maxLibraryCost
  -- Report.
  -- One decimal, or two for numbers below 10.
  let fmt (x : Float) : String :=
    let digits := if x < 10 then 2 else 1
    let scale := (10 : Float) ^ digits.toFloat
    let n := (x * scale).round.toUInt64.toNat
    let frac := toString (n % scale.toUInt64.toNat)
    s!"{n / scale.toUInt64.toNat}.{"".pushn '0' (digits - frac.length) ++ frac}"
  let mut md := "# Translation benchmark\n\n" ++
    "Generated by `scripts/informalization/benchmark.lean` (run it from `lean/` with " ++
    "`lake exe benchmark --write " ++
    "../docs/informalization/benchmark.md`). Times are the median of " ++ s!"{runs} runs ({demoRuns} for the demo levels), in milliseconds.\n\n" ++
    "## Demo levels\n\n" ++
    s!"Elaborating `Distill/Levels/Demo.lean` (its commands, imports already loaded): **{fmt elabTime} ms**.\n\n" ++
    "Translation is everything after elaboration that `Distill.inspect` does for the level. " ++
    "Threshold: the whole file, translated at once as in the editor, takes no longer than elaborating the file.\n\n" ++
    "| Level | Translation (ms) |\n| --- | --- |\n"
  for l in levels do
    md := md ++ s!"| `{l.name}` | {fmt l.translate} |\n"
  md := md ++ s!"| Whole file | {fmt allLevels} ({if levelsOk then "within" else "NOT within"} the threshold) |\n"
  md := md ++ "\n## Long proofs\n\n" ++
    "A generated proof alternating `have p : x ∈ A ∩ B := ⟨h, k⟩` and `have h : x ∈ A := p.left`. " ++
    s!"Threshold: doubling the length at most about doubles the translation time (ratio at most {fmt maxRatio}), and translating takes no longer than building.\n\n" ++
    "| Steps | Building (ms) | Translation (ms) | Steps of English |\n| --- | --- | --- | --- |\n"
  for ((n, t, lines), build) in longResults.zip buildTimes do
    md := md ++ s!"| {n} | {fmt build} | {fmt t} | {lines} |\n"
  md := md ++ s!"\nRatio 1000 / 500: **{fmt ratio}** ({if longOk then "within" else "NOT within"} the threshold).\n"
  md := md ++ "\n## Long English proofs\n\n" ++
    "A generated proof of claims such as `Because x ∈ S₂ and x ∈ S₁, we have that x ∈ S₂ ∩ S₁ by the " ++
    "definition of intersection.` The same thresholds apply, and checking the English takes at most " ++
    s!"{fmt maxEnglishCost} times as long as checking the Lean it turns into.\n\n" ++
    "| Sentences | Checking (ms) | Checking it in Lean (ms) | Translation (ms) |\n| --- | --- | --- | --- |\n"
  for ((n, check, t), lean) in english.zip leanTimes do
    md := md ++ s!"| {n} | {fmt check} | {fmt lean} | {fmt t} |\n"
  md := md ++ s!"\nRatios 1000 / 500: **{fmt (check₂ / check₁)}** and **{fmt (translate₂ / translate₁)}** " ++
    s!"({if englishOk then "within" else "NOT within"} the threshold).\n"
  md := md ++ "\n## A large library\n\n" ++
    s!"The English proof of {lengths[0]!} sentences, when there are {librarySize} more definitions with English names that it does not use. " ++
    s!"Threshold: it takes at most {fmt maxLibraryCost} times as long.\n\n" ++
    "| Other names | Checking (ms) | Translation (ms) |\n| --- | --- | --- |\n"
  for (count, check, t) in #[0, librarySize].zip library do
    md := md ++ s!"| {count} | {fmt check} | {fmt t} |\n"
  md := md ++ s!"\nRatios: **{fmt libraryRatios.1}** and **{fmt libraryRatios.2}** " ++
    s!"({if libraryOk then "within" else "NOT within"} the threshold).\n"
  let ok := levelsOk && longOk && englishOk && libraryOk
  md := md ++ s!"\n## Result\n\n{if ok then "Every threshold is met." else "A threshold is NOT met."}\n"
  IO.println md
  if let ["--write", path] := args then
    IO.FS.writeFile path md
  return if ok then 0 else 1
