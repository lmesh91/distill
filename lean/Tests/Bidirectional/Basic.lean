import Distill
import Distill.Informalizer.Extract.Frontend

/-!
# Bidirectional Architecture, Concept DSL & Top-Level Document Tests

Pure-Lean E2E test suite (runs directly in `lake test` / CI without needing the frontend):
1. Dedicated `distill_concept` / `distill_citation` / `distill_noun` syntax and its
   automatic merging into local definitions as ONE English object (no duplicate Concept card).
2. Implicit type binder omission (`{α : Type}` omitted in `DisjointSets`; explicit `(α : Type)`
   preserved in `SetPair`), rich-text comments (`$...$`, `` `...` ``), structures, and inductives.
3. Full `Distill/Definitions/Sets.lean` pasted under another namespace: macro/syntax items and
   projection functions (`Set.mem`, `Set.unexpandMk`, `«term{_|_}»`) are hidden, and notation
   instances (`Membership`, `HasSubset`, `Union`, `Inter`) fold into their target definitions.
4. General English→Lean formalization across dozens of natural proof styles, permission-first
   safety (never silently inserting unrequested `sorry`), incremental multi-line theorem creation,
   multi-step interactive proofs (including `"If $x \in A \cap B$, then $x \in A$."` followed by
   `"Therefore $A \cap B \subseteq A$ because $x$ was arbitrary."`), and performance benchmark
   (formalization latency << elaboration latency).
-/

open Lean Distill Distill.Informalizer Distill.Bidirectional

namespace Tests.Bidirectional.Basic

private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def jsonContains (j : Json) (needle : String) : Bool :=
  containsSubstr j.compress needle

/-! ## 1. `distill_concept`, `distill_citation`, `distill_noun` syntax -/

structure MyRel (α : Type) where
  holds : α → α → Prop

def MyDisjoint {α : Type} (A B : Distill.Set α) : Prop :=
  ∀ x, x ∈ A → x ∉ B

distill_concept MyDisjoint where
  name := "disjoint"
  definition := "two sets are disjoint if no element belongs to both of them"
  notation := "\\perp"
  prec := 50
  arity := 2
  phrases := ["is disjoint from", "disjoint from"]

distill_noun MyRel "relation" "relations"

#eval show MetaM Unit from do
  let env ← getEnv
  let some spec := findConceptSpec? env ``MyDisjoint
    | throwError "MyDisjoint concept not registered"
  unless spec.name == "disjoint" do
    throwError s!"unexpected concept name: {spec.name}"
  unless spec.notationTex? == some "\\perp" do
    throwError s!"unexpected notation: {repr spec.notationTex?}"
  let some relSpec := findConceptSpec? env ``MyRel
    | throwError "MyRel noun not registered"
  unless relSpec.nounSingular? == some "relation" && relSpec.nounPlural? == some "relations" do
    throwError s!"unexpected noun: {repr relSpec}"

/-! ## 2. Merged concepts, implicit binder omission, rich-text comments, structures & inductives -/

private def runDocAndHoverTests (baseEnv : Environment) : IO Unit := do
  let src :=
"open Distill

/-!
Section 1: Custom set operations like $A \\cap B \\subseteq A$ using `Set`.
-/

structure TaggedSet (α : Type) where
  carrier : Set α
  weight : Nat

inductive Color where
  | red
  | blue

inductive ExprTree where
  | leaf (n : Nat)
  | branch (l : ExprTree) (r : ExprTree)

def DisjointSets {α : Type} (A B : Set α) : Prop := ∀ x, x ∈ A → x ∉ B

distill_concept DisjointSets where
  name := \"disjoint\"
  definition := \"two sets $A$ and $B$ are disjoint when for all $x \\\\in A$, $x \\\\notin B$\"
  notation := \"\\\\perp\"
  arity := 2

axiom empty_choice : True

-- Note about $A \\subseteq A$ and `Set`.
theorem demo_rfl (A : Set α) : A ⊆ A := by
  intro x hx
  exact hx
"
  let (trees, _, _) ← Distill.Informalizer.Extract.elabBodyWithEnv baseEnv src "BidirectionalDocTest.lean"
  let doc ← Distill.inspectTreesWithSource trees (some src)
  let roles := doc.declarations.map (·.role)
  for expected in ["Passage", "Definition", "Axiom", "Note", "Theorem"] do
    unless roles.contains expected do
      throw (IO.userError s!"missing expected document role '{expected}' in {repr roles}")
  -- Local `distill_concept DisjointSets` MUST be merged into the Definition (no separate Concept card)
  if roles.contains "Concept" then
    throw (IO.userError s!"local distill_concept should be merged into Definition, not emit a separate Concept card: {repr roles}")
  -- Check merged DisjointSets definition includes both definition and "In this case we write A \perp B"
  let some disjDecl := doc.declarations.find? (fun d => d.role == "Definition" && (d.declName == "disjoint" || d.declName == "DisjointSets"))
    | throw (IO.userError s!"missing merged DisjointSets definition in {repr (doc.declarations.map (·.declName))}")
  let disjJson := toJson disjDecl
  unless jsonContains disjJson "In this case we write" && jsonContains disjJson "\\\\perp" do
    throw (IO.userError s!"expected merged notation sentence on DisjointSets, got: {disjJson.compress}")
  -- Implicit `{α : Type}` must NOT leak as "of elements of α" in DisjointSets
  if jsonContains disjJson "of elements of" then
    throw (IO.userError s!"implicit type binder α leaked into DisjointSets: {disjJson.compress}")
  -- Rich-text comments must parse `$...$` into `math` nodes and `` `...` `` into `code` nodes
  let some passage := doc.declarations.find? (·.role == "Passage")
    | throw (IO.userError "missing Passage comment")
  let passageJson := (toJson passage).compress
  unless containsSubstr passageJson "\"math\"" && containsSubstr passageJson "\"code\"" do
    throw (IO.userError s!"expected rich-text math & code nodes in Passage comment, got: {passageJson}")
  let some note := doc.declarations.find? (·.role == "Note")
    | throw (IO.userError "missing Note comment")
  let noteJson := (toJson note).compress
  unless containsSubstr noteJson "\"math\"" && containsSubstr noteJson "\"code\"" do
    throw (IO.userError s!"expected rich-text math & code nodes in Note comment, got: {noteJson}")
  -- Structures and inductives render cleanly without Lean field/constructor jargon
  let renderedJson := (toJson doc).compress
  for forbidden in ["Field carrier", "Constructor red", "Inductive type "] do
    if containsSubstr renderedJson forbidden then
      throw (IO.userError s!"unexpected Lean jargon '{forbidden}' in rendered document")
  -- Enum inductive renders cleanly as "is one of ..."
  let some colorDecl := doc.declarations.find? (·.declName == "Color")
    | throw (IO.userError "missing Color declaration")
  unless jsonContains (toJson colorDecl) "is one of" do
    throw (IO.userError s!"expected natural enum phrasing for Color, got: {(toJson colorDecl).compress}")
  -- Explicit `(α : Type)` in TaggedSet is preserved
  let some taggedDecl := doc.declarations.find? (·.declName == "TaggedSet")
    | throw (IO.userError "missing TaggedSet declaration")
  unless taggedDecl.steps.size == 2 && jsonContains (toJson taggedDecl) "consists of" do
    throw (IO.userError s!"expected natural multi-field structure for TaggedSet, got: {(toJson taggedDecl).compress}")
  -- Verify automatic hover resolution for merged concept
  let defAtom ← Distill.resolveAtomInTrees trees { kind := .definition, leanName := "DisjointSets", title := "DisjointSets" }
  unless (defAtom.summary?.getD "").startsWith "two sets" do
    throw (IO.userError s!"expected concept summary in hover, got: {repr defAtom.summary?}")

#eval show Elab.Command.CommandElabM Unit from do runDocAndHoverTests (← getEnv)

/-! ## 3. Full `Sets.lean` pasted under another namespace: filtering & notation folding -/

private def runPastedSetsTests (baseEnv : Environment) : IO Unit := do
  let setsSrc ← IO.FS.readFile "Distill/Definitions/Sets.lean"
  let pasted := setsSrc.replace "namespace Distill" "namespace MySets"
    |>.replace "end Distill" "end MySets"
  let (trees, _, _) ← Distill.Informalizer.Extract.elabBodyWithEnv baseEnv pasted "MySets.lean"
  let doc ← Distill.inspectTreesWithSource trees (some pasted)
  let names := doc.declarations.map (·.declName)
  for nm in names do
    for bad in ["«term", "unexpand", "Set.mem", "instMembership", "instHasSubset", "instUnion", "instInter"] do
      if containsSubstr nm bad then
        throw (IO.userError s!"auxiliary/macro declaration leaked into English view: '{nm}'")
  let some setDecl := doc.declarations.find? (·.declName == "MySets.Set")
    | throw (IO.userError s!"missing MySets.Set in {repr names}")
  unless setDecl.steps.any (fun s => s.kind == "notation" && jsonContains (toJson s.text) "\\\\in") do
    throw (IO.userError s!"expected folded membership notation on MySets.Set, got: {(toJson setDecl).compress}")
  for (targetName, expectedTex) in [
    ("Set.Subset", "\\\\subseteq"),
    ("Set.Union", "\\\\cup"),
    ("Set.Intersection", "\\\\cap")
  ] do
    let some d := doc.declarations.find? (·.declName == targetName)
      | throw (IO.userError s!"missing {targetName} in {repr names}")
    unless d.steps.any (fun s => s.kind == "notation" && jsonContains (toJson s.text) expectedTex) do
      throw (IO.userError s!"expected folded notation '{expectedTex}' on {targetName}, got: {(toJson d).compress}")

#eval show Elab.Command.CommandElabM Unit from do runPastedSetsTests (← getEnv)

/-! ## 4. General English→Lean formalization, permission-first UX, & incremental theorems -/

#eval show IO Unit from do
  -- Multiple natural English rephrasings for `intro x hx`
  for phrasing in [
    "Let $x \\in A$.",
    "Take an arbitrary x in A.",
    "Suppose x belongs to A.",
    "Fix x is an element of A.",
    "Let x be an arbitrary element of A."
  ] do
    let out := formalizeEnglishStepFull phrasing none
    match out.intent.elaboration with
    | .elaborated code =>
      unless code == "intro x hx" do
        throw (IO.userError s!"expected 'intro x hx' for '{phrasing}', got '{code}'")
    | other =>
      throw (IO.userError s!"expected elaborated for '{phrasing}', got {repr other}")

  -- Permission-first: unrecognized input MUST ask permission (never silently emit sorry or bogus tactic)
  let unknownOut := formalizeEnglishStepFull "Wave a magic wand at the sets." none
  unless unknownOut.needsPermission && (match unknownOut.intent.elaboration with | .unresolved _ | .ambiguous => true | _ => false) do
    throw (IO.userError s!"expected needsPermission + unresolved for unknown input, got {repr unknownOut}")

  -- Permission-first: unprovable claim with allowHoles=false MUST ask permission
  let goalEmpty : GoalContext := {
    tag := ""
    hypotheses := #[
      { name := "A", leanType := "Set α", english := .plain "A", isProp := false },
      { name := "B", leanType := "Set α", english := .plain "B", isProp := false }
    ]
    targetLean := "A ⊆ B"
    targetEnglish := .plain "A ⊆ B"
    englishSummary := .plain "A ⊆ B"
  }
  let unprovableOut := formalizeEnglishStepFull "If $x \\in A$, then $x \\in B$." (some goalEmpty)
  unless unprovableOut.needsPermission && unprovableOut.intent.candidates.size ≥ 1 do
    throw (IO.userError s!"expected permission prompt for unprovable claim, got {repr unprovableOut}")

  -- Incremental multi-line theorem creation with English title
  let composed := composeLeanDecl .theorem "inter_subset_left"
    "Let $A$, $B$ be sets.\nThen $A \\cap B \\subseteq A$."
    "left subset property of intersection"
  unless containsSubstr composed "theorem inter_subset_left {α : Type} (A B : Set α) : A ∩ B ⊆ A := by" &&
         containsSubstr composed "sorry" &&
         containsSubstr composed "distill_citation inter_subset_left \"left subset property of intersection\"" do
    throw (IO.userError s!"unexpected composed incremental theorem:\n{composed}")

  -- Localized splicing preserves surrounding comments & replaces `sorry` in place
  let orig := "-- header comment\ntheorem t (A : Set α) : A ⊆ A := by\n  sorry\n-- footer comment"
  let spliced := spliceLeanStep orig 2 2 "intro x hx" "insert"
  unless containsSubstr spliced "-- header comment" &&
         containsSubstr spliced "-- footer comment" &&
         containsSubstr spliced "  intro x hx" &&
         !containsSubstr spliced "sorry" do
    throw (IO.userError s!"unexpected splice result:\n{spliced}")

  -- Regression: bulleted `· sorry` splicing preserves bullet and indents body
  let bulletOrig := "theorem inter_comm (A B : Set α) : A ∩ B = B ∩ A := by\n  ext\n  · sorry\n  · sorry"
  let bulletSpliced := spliceLeanStep bulletOrig 2 2 "intro x hx" "insert"
  unless containsSubstr bulletSpliced "  · intro x hx" &&
         (bulletSpliced.splitOn "  · sorry").length == 2 do
    throw (IO.userError s!"unexpected bullet splice result:\n{bulletSpliced}")

/-! ## 5. End-to-end multi-step English→Lean proof execution & performance benchmark -/

/-- Helper: runs a sequence of English steps on a Lean theorem starting from `sorry`,
elaborating after each step and asserting the final theorem is kernel-verified with zero `sorry`. -/
private def runEnglishProofScript (baseEnv : Environment) (label : String) (initialSrc : String)
    (thmName : String) (steps : List String) : IO (Nat × Nat) := do
  let mut src := initialSrc
  let mut totalElabMs : Nat := 0
  let mut totalFormalizeMs : Nat := 0
  for eng in steps do
    let t0 ← IO.monoMsNow
    let (trees, msgs, _) ← Distill.Informalizer.Extract.elabBodyWithEnv baseEnv src s!"{label}.lean"
    let t1 ← IO.monoMsNow
    totalElabMs := totalElabMs + (t1 - t0)
    let errs := msgs.toList.filter (fun m => m.severity == MessageSeverity.error)
    unless errs.isEmpty do
      throw (IO.userError s!"[{label}] elaboration error before step '{eng}':\n{src}")
    -- Locate the first `sorry` line in `src`
    let lines := (src.splitOn "\n").toArray
    let some sorryLine := lines.findIdx? (fun l => (detectSorryLine l).isSome)
      | throw (IO.userError s!"[{label}] no sorry line left before step '{eng}':\n{src}")
    let tf0 ← IO.monoMsNow
    let res ← Distill.applyEnglishStepInTrees trees src {
      english := eng
      line := sorryLine
      character := 2
      endLine? := some sorryLine
      mode := "insert"
    }
    let tf1 ← IO.monoMsNow
    totalFormalizeMs := totalFormalizeMs + (tf1 - tf0)
    let some nextSrc := res.updatedLean?
      | throw (IO.userError s!"[{label}] step '{eng}' did not produce Lean edit (needsPermission={res.needsPermission}, prompt={repr res.permissionPrompt?}):\n{src}")
    src := nextSrc
  -- Final elaboration & verification check
  let t0 ← IO.monoMsNow
  let (treesF, msgsF, _) ← Distill.Informalizer.Extract.elabBodyWithEnv baseEnv src s!"{label}_final.lean"
  let t1 ← IO.monoMsNow
  totalElabMs := totalElabMs + (t1 - t0)
  let errsF := msgsF.toList.filter (fun m => m.severity == MessageSeverity.error)
  unless errsF.isEmpty do
    throw (IO.userError s!"[{label}] final Lean proof has errors:\n{src}")
  let docF ← Distill.inspectTreesWithSource treesF (some src)
  let some thm := docF.declarations.find? (fun d => d.declName == thmName)
    | throw (IO.userError s!"[{label}] missing theorem {thmName}")
  unless thm.verification.status == .verified && !thm.verification.hasSorry do
    throw (IO.userError s!"[{label}] expected verified {thmName}, got: {repr thm.verification}\n{src}")
  return (totalFormalizeMs, totalElabMs)

private def runEndToEndEnglishProofTests (baseEnv : Environment) : IO Unit := do
  -- Scenario A: Exact user example for `inter_subset_left`:
  -- Step 1: "If $x \in A \cap B$, then $x \in A$." -> intro x hx; have h : x ∈ A := hx.left; sorry
  -- Step 2: "Therefore $A \cap B \subseteq A$ because $x$ was arbitrary." -> exact h
  let srcA :=
"open Distill

theorem inter_subset_left {α : Type} (A B : Set α) : A ∩ B ⊆ A := by
  sorry
"
  let (fA, eA) ← runEnglishProofScript baseEnv "inter_subset_left_compound" srcA "inter_subset_left" [
    "If $x \\in A \\cap B$, then $x \\in A$.",
    "Therefore $A \\cap B \\subseteq A$ because $x$ was arbitrary."
  ]

  -- Scenario B: Step-by-step `inter_subset_left`
  let (fB, eB) ← runEnglishProofScript baseEnv "inter_subset_left_stepwise" srcA "inter_subset_left" [
    "Take an arbitrary $x \\in A \\cap B$.",
    "Then $x \\in A$ by definition of intersection.",
    "Hence $x \\in A$."
  ]

  -- Scenario C: `subset_inter` written naturally in English
  let srcC :=
"open Distill

theorem subset_inter {α : Type} (A B C : Set α) (hCA : C ⊆ A) (hCB : C ⊆ B) : C ⊆ A ∩ B := by
  sorry
"
  let (fC, eC) ← runEnglishProofScript baseEnv "subset_inter_natural" srcC "subset_inter" [
    "Suppose $x \\in C$.",
    "Then $x \\in A$.",
    "Also $x \\in B$.",
    "Therefore $x \\in A \\cap B$."
  ]

  -- Scenario D: `inter_comm` using extensionality + two compound subset proofs
  let srcD :=
"open Distill

theorem inter_comm {α : Type} (A B : Set α) : A ∩ B = B ∩ A := by
  sorry
"
  let (fD, eD) ← runEnglishProofScript baseEnv "inter_comm_natural" srcD "inter_comm" [
    "We show both inclusions.",
    "Let $x \\in A \\cap B$.",
    "Hence $x \\in B \\cap A$.",
    "Let $x \\in B \\cap A$.",
    "Hence $x \\in A \\cap B$."
  ]


  -- Scenario E: Nested intersection `(A ∩ B) ∩ C ⊆ A` (tests parenthesis-aware splitTopBinary + recursive projection)
  let srcE :=
"open Distill

theorem nested_inter_left {α : Type} (A B C : Set α) : (A ∩ B) ∩ C ⊆ A := by
  sorry
"
  let (fE, eE) ← runEnglishProofScript baseEnv "nested_inter_left" srcE "nested_inter_left" [
    "Let $x \\in (A \\cap B) \\cap C$.",
    "Then $x \\in A \\cap B$.",
    "Hence $x \\in A$."
  ]

  -- Scenario F: Multi-sentence proof in a single English turn
  let (fF, eF) ← runEnglishProofScript baseEnv "multi_sentence_inter" srcA "inter_subset_left" [
    "Let x be in A ∩ B. Then x ∈ A. Hence x ∈ A."
  ]

  -- Scenario G: Subset transitivity (`A ⊆ B`, `B ⊆ C` ⊢ `A ⊆ C`)
  let srcG :=
"open Distill

theorem subset_trans {α : Type} (A B C : Set α) (hAB : A ⊆ B) (hBC : B ⊆ C) : A ⊆ C := by
  sorry
"
  let (fG, eG) ← runEnglishProofScript baseEnv "subset_trans" srcG "subset_trans" [
    "Suppose $x \\in A$.",
    "Then $x \\in B$.",
    "Therefore $x \\in C$."
  ]

  -- Scenario H: Union commutativity with `cases` match-arm `sorry` and `left`/`right`
  let srcH :=
"open Distill

theorem union_comm {α : Type} (A B : Set α) : A ∪ B = B ∪ A := by
  sorry
"
  let (fH, eH) ← runEnglishProofScript baseEnv "union_comm" srcH "union_comm" [
    "By extensionality for sets.",
    "Let $x \\in A \\cup B$.",
    "By cases on hx.",
    "Prove the right side.",
    "Hence $x \\in A$.",
    "Prove the left side.",
    "Hence $x \\in B$.",
    "Let $x \\in B \\cup A$.",
    "By cases on hx.",
    "Prove the right side.",
    "Hence $x \\in B$.",
    "Prove the left side.",
    "Hence $x \\in A$."
  ]

  -- Scenario I: Natural phrasing `"x is in A and B"` + compound `if ... then ..., so ...`
  let srcI :=
"open Distill

theorem inter_comm_sub {α : Type} (A B : Set α) : A ∩ B ⊆ B ∩ A := by
  sorry
"
  let (fI, eI) ← runEnglishProofScript baseEnv "inter_comm_sub_natural" srcI "inter_comm_sub" [
    "If x is in A and B, then x ∈ B and x ∈ A, so A ∩ B ⊆ B ∩ A."
  ]

  -- Permission-first adversarial probes (MUST set needsPermission=true and NOT emit broken Lean)
  let goalAB : GoalContext := {
    tag := ""
    hypotheses := #[
      { name := "A", leanType := "Set α", english := .plain "A", isProp := false },
      { name := "B", leanType := "Set α", english := .plain "B", isProp := false }
    ]
    targetLean := "A ⊆ B"
    targetEnglish := .plain "A ⊆ B"
    englishSummary := .plain "A ⊆ B"
  }
  -- Scenario J: `"By reflexivity."` on `A ⊆ A` (must elaborate cleanly even when Demo is not open!)
  let srcJ :=
"open Distill

theorem sub_rfl_demo {α : Type} (A : Set α) : A ⊆ A := by
  sorry
"
  let (fJ, eJ) ← runEnglishProofScript baseEnv "sub_rfl_by_reflexivity" srcJ "sub_rfl_demo" [
    "By reflexivity."
  ]

  -- Permission-first probes WITH live `some baseEnv` (catches namespace/theorem bypasses!)
  for badInput in [
    "By magic.",
    "By reflexivity.",
    "By cases on h.",
    "By extensionality for sets.",
    "By inter_subset_left.",
    "By subset_rfl.",
    "Prove the left side.",
    "Prove the right side.",
    "Split."
  ] do
    let out := formalizeEnglishStepFull badInput (some goalAB) (env? := some baseEnv)
    unless out.needsPermission do
      throw (IO.userError s!"Permission-first violation (live env): '{badInput}' on `A ⊆ B` should need permission, got {repr out.intent.elaboration}")

  -- `composeLeanDecl` regression suite: non-ABC names, `.lemma`, `"Show ..."`, inline `and x ∈ S`, `"For any sets ...,"`
  let composedCases : List (String × String) := [
    ("c1_xyz", composeLeanDecl .theorem "custom_sub" "Let $X$, $Y$ be sets.\nThen $X \\cap Y \\subseteq Y$." ""),
    ("c2_lemma_show", composeLeanDecl .lemma "l1" "Let $S, T$ be sets.\nAssume $S \\subseteq T$.\nShow $S \\cap T = S$." ""),
    ("c3_inline_mem", composeLeanDecl .theorem "t2" "Let $S$, $T$ be sets and $x \\in S$.\nThen $x \\in S \\cup T$." ""),
    ("c4_for_any", composeLeanDecl .theorem "t3" "For any sets $X$ and $Y$, $X \\cap Y \\subseteq Y$." "")
  ]
  for (lbl, declCode) in composedCases do
    let (_, cMsgs, _) ← Distill.Informalizer.Extract.elabBodyWithEnv baseEnv ("open Distill\n\n" ++ declCode) s!"{lbl}.lean"
    let cErrs := cMsgs.toList.filter (fun m => m.severity == MessageSeverity.error)
    unless cErrs.isEmpty do
      throw (IO.userError s!"composeLeanDecl [{lbl}] failed Lean elaboration:\n{declCode}")
  -- Specifically verify c3 preserved `(h1 : x ∈ S)`
  unless containsSubstr (composedCases[2]!.2) "x ∈ S" do
    throw (IO.userError s!"composeLeanDecl [c3_inline_mem] dropped `x ∈ S` premise:\n{composedCases[2]!.2}")

  let totalForm := fA + fB + fC + fD + fE + fF + fG + fH + fI + fJ
  let totalElab := eA + eB + eC + eD + eE + eF + eG + eH + eI + eJ
  -- Performance invariant: English→Lean formalization must NEVER take longer than elaboration!
  if totalForm > totalElab then
    throw (IO.userError s!"Performance regression: formalization ({totalForm}ms) exceeded elaboration ({totalElab}ms)")

#eval show Elab.Command.CommandElabM Unit from do runEndToEndEnglishProofTests (← getEnv)

end Tests.Bidirectional.Basic
