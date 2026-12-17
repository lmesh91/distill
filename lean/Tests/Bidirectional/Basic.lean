import Distill
import Distill.Informalizer.Extract.Frontend

/-!
# Bidirectional Architecture, Concept DSL & Top-Level Document Tests

Tests:
1. Dedicated `distill_concept` / `distill_citation` / `distill_noun` syntax and its
   automatic integration with Lean→English rendering, hover `resolveAtom`, and English view.
2. Top-level `def`, `structure`, `inductive`, `axiom`, and comments (`/-! ... -/`, `-- ...`)
   extraction in source order so a Lean file reads like a textbook passage without Lean jargon.
3. Full `Distill/Definitions/Sets.lean` pasted under another namespace: macro/syntax items and
   projection functions (`Set.mem`, `Set.unexpandMk`, `«term{_|_}»`) are hidden, and notation
   instances (`Membership`, `HasSubset`, `Union`, `Inter`) fold into their target definitions.
4. Flexible English→Lean formalization across demo-level rephrasings, ambiguity handling,
   context-aware autocomplete suggestions, localized Lean splicing, `NodeId` reconciliation,
   `DocumentRevision` sync conflict detection, and real multi-step end-to-end English→Lean
   proof completion via `applyEnglishStepInTrees`.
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

/-! ## 2. Top-level defs, structures, inductives, axioms, concepts, and comments -/

private unsafe def runDocAndHoverTests : IO Unit := do
  let src :=
"import Distill
open Distill

/-!
Section 1: Custom set operations and types.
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

/-- A set is empty if it has no elements. -/
def IsEmptySet {α : Type} (A : Set α) : Prop := ∀ x, x ∉ A

axiom empty_choice : True

distill_concept IsEmptySet where
  name := \"empty set\"
  definition := \"a set with no elements\"

-- Demo theorem after definitions
theorem demo_rfl (A : Set α) : A ⊆ A := by
  intro x hx
  exact hx
"
  let (trees, _, _) ← Distill.Informalizer.Extract.elabSource src "BidirectionalDocTest.lean"
  let doc ← Distill.inspectTreesWithSource trees (some src)
  let roles := doc.declarations.map (·.role)
  for expected in ["Passage", "Definition", "Axiom", "Concept", "Note", "Theorem"] do
    unless roles.contains expected do
      throw (IO.userError s!"missing expected document role '{expected}' in {repr roles}")
  -- Structures and inductives render as natural English definitions without Lean field/constructor jargon
  let renderedJson := (toJson doc).compress
  for forbidden in ["Field carrier", "Constructor red", "Inductive type "] do
    if containsSubstr renderedJson forbidden then
      throw (IO.userError s!"unexpected Lean jargon '{forbidden}' in rendered document")
  -- Enum inductive renders cleanly as "is one of ..."
  let some colorDecl := doc.declarations.find? (·.declName == "Color")
    | throw (IO.userError "missing Color declaration")
  unless jsonContains (toJson colorDecl) "is one of" do
    throw (IO.userError s!"expected natural enum phrasing for Color, got: {(toJson colorDecl).compress}")
  -- Multi-field structure renders natural English field descriptions
  let some taggedDecl := doc.declarations.find? (·.declName == "TaggedSet")
    | throw (IO.userError "missing TaggedSet declaration")
  unless taggedDecl.steps.size == 2 && jsonContains (toJson taggedDecl) "consists of" do
    throw (IO.userError s!"expected natural multi-field structure for TaggedSet, got: {(toJson taggedDecl).compress}")
  -- Recursive inductive with arguments renders natural constructor steps
  let some treeDecl := doc.declarations.find? (·.declName == "ExprTree")
    | throw (IO.userError "missing ExprTree declaration")
  unless treeDecl.steps.size == 2 && jsonContains (toJson treeDecl) "constructed in one of the following ways" do
    throw (IO.userError s!"expected natural inductive phrasing for ExprTree, got: {(toJson treeDecl).compress}")
  -- Verify automatic definition hover resolution for structure, inductive, and def
  let defAtom ← Distill.resolveAtomInTrees trees { kind := .definition, leanName := "IsEmptySet", title := "IsEmptySet" }
  unless defAtom.summary? == some "a set with no elements" do
    throw (IO.userError s!"expected concept summary in hover, got: {repr defAtom.summary?}")
  let structAtom ← Distill.resolveAtomInTrees trees { kind := .definition, leanName := "TaggedSet", title := "TaggedSet" }
  unless (structAtom.leanSignature?.getD "").startsWith "structure TaggedSet where" do
    throw (IO.userError s!"expected structure fields in hover, got: {repr structAtom.leanSignature?}")
  let indAtom ← Distill.resolveAtomInTrees trees { kind := .definition, leanName := "Color", title := "Color" }
  unless (indAtom.leanSignature?.getD "").startsWith "inductive Color" do
    throw (IO.userError s!"expected inductive constructors in hover, got: {repr indAtom.leanSignature?}")

#eval runDocAndHoverTests

/-! ## 3. Full `Sets.lean` pasted under another namespace: filtering & notation folding -/

private unsafe def runPastedSetsTests : IO Unit := do
  let setsSrc ← IO.FS.readFile "Distill/Definitions/Sets.lean"
  let pasted := setsSrc.replace "namespace Distill" "namespace MySets"
    |>.replace "end Distill" "end MySets"
  let (trees, _, _) ← Distill.Informalizer.Extract.elabSource pasted "MySets.lean"
  let doc ← Distill.inspectTreesWithSource trees (some pasted)
  let names := doc.declarations.map (·.declName)
  -- Auxiliary/macro/projection items must never appear as standalone declarations
  for nm in names do
    for bad in ["«term", "unexpand", "Set.mem", "instMembership", "instHasSubset", "instUnion", "instInter"] do
      if containsSubstr nm bad then
        throw (IO.userError s!"auxiliary/macro declaration leaked into English view: '{nm}'")
  -- Structure `MySets.Set` includes membership predicate description + folded `x \in A` notation
  let some setDecl := doc.declarations.find? (·.declName == "MySets.Set")
    | throw (IO.userError s!"missing MySets.Set in {repr names}")
  let setJson := toJson setDecl
  unless jsonContains setJson "membership predicate" do
    throw (IO.userError s!"expected natural membership predicate description on MySets.Set, got: {setJson.compress}")
  unless setDecl.steps.any (fun s => s.kind == "notation" && jsonContains (toJson s.text) "\\\\in") do
    throw (IO.userError s!"expected folded membership notation on MySets.Set, got: {setJson.compress}")
  -- `Set.Subset`, `Set.Union`, `Set.Intersection` each fold their respective notation
  for (targetName, expectedTex) in [
    ("Set.Subset", "\\\\subseteq"),
    ("Set.Union", "\\\\cup"),
    ("Set.Intersection", "\\\\cap")
  ] do
    let some d := doc.declarations.find? (·.declName == targetName)
      | throw (IO.userError s!"missing {targetName} in {repr names}")
    unless d.steps.any (fun s => s.kind == "notation" && jsonContains (toJson s.text) expectedTex) do
      throw (IO.userError s!"expected folded notation '{expectedTex}' on {targetName}, got: {(toJson d).compress}")
  -- Set comprehensions in Union/Intersection render as "the set of all"
  let some unionDecl := doc.declarations.find? (·.declName == "Set.Union")
    | throw (IO.userError "missing Set.Union")
  unless jsonContains (toJson unionDecl) "the set of all" do
    throw (IO.userError s!"expected set comprehension prose for Set.Union, got: {(toJson unionDecl).compress}")

#eval runPastedSetsTests

/-! ## 4. Flexible English→Lean rephrasings, autocomplete, splicing, & conflicts -/

#eval show IO Unit from do
  -- Multiple natural English rephrasings for `intro x hx`
  for phrasing in [
    "Let $x \\in A$.",
    "Take an arbitrary x in A.",
    "Suppose x belongs to A.",
    "Fix x is an element of A.",
    "Let x be an arbitrary element of A."
  ] do
    let intent := formalizeEnglishStep phrasing none
    match intent.elaboration with
    | .elaborated code =>
      unless code == "intro x hx" do
        throw (IO.userError s!"expected 'intro x hx' for '{phrasing}', got '{code}'")
    | other =>
      throw (IO.userError s!"expected elaborated for '{phrasing}', got {repr other}")

  -- Ambiguous English surfaces explicit candidates without fabricating a choice
  let amb := formalizeEnglishStep "By definition." none
  unless amb.elaboration == .ambiguous && amb.candidates.size ≥ 2 do
    throw (IO.userError s!"expected ambiguous with >=2 candidates, got {repr amb}")
  -- User selection confirms authorial intent
  let resolved := formalizeEnglishStep "By definition." none { id := 1 } (some "def-subset")
  match resolved.elaboration with
  | .elaborated "intro x hx" => pure ()
  | other => throw (IO.userError s!"expected disambiguated 'intro x hx', got {repr other}")

  -- Context-aware Demo Level 4 (`subset_inter`) formalization & autocomplete
  let goal4 : GoalContext := {
    tag := ""
    hypotheses := #[
      { name := "hCA", leanType := "C ⊆ A", english := .plain "C ⊆ A", isProp := true },
      { name := "hCB", leanType := "C ⊆ B", english := .plain "C ⊆ B", isProp := true },
      { name := "x", leanType := "α", english := .plain "x", isProp := false },
      { name := "hx", leanType := "x ∈ C", english := .plain "x ∈ C", isProp := true }
    ]
    targetLean := "x ∈ A ∩ B"
    targetEnglish := .plain "x ∈ A ∩ B"
    englishSummary := .plain "x ∈ A ∩ B"
  }
  let stepA := formalizeEnglishStep "Then $x \\in A$." (some goal4)
  unless stepA.elaboration == .elaborated "have ha : x ∈ A := hCA x hx" do
    throw (IO.userError s!"unexpected Level 4 derivation: {repr stepA.elaboration}")
  let suggestions := suggestEnglishSteps (some goal4)
  unless suggestions.any (·.leanPreview.startsWith "have ha : x ∈ A := hCA x hx") do
    throw (IO.userError s!"expected context-aware suggestion for x ∈ A, got {repr suggestions}")

  -- Localized splicing preserves surrounding comments & replaces `sorry` in place
  let orig := "-- header comment\ntheorem t (A : Set α) : A ⊆ A := by\n  sorry\n-- footer comment"
  let spliced := spliceLeanStep orig 2 2 "intro x hx" "insert"
  unless containsSubstr spliced "-- header comment" &&
         containsSubstr spliced "-- footer comment" &&
         containsSubstr spliced "  intro x hx" &&
         !containsSubstr spliced "sorry" do
    throw (IO.userError s!"unexpected splice result:\n{spliced}")

  -- NodeId reconciliation preserves IDs across sibling insertion
  let prev : Array NodeAnchor := #[
    { nodeId := { id := 10 }, structuralPath := "decl:t/s:0", contentKey := "intro x hx" },
    { nodeId := { id := 11 }, structuralPath := "decl:t/s:1", contentKey := "exact hx" }
  ]
  let (reconciled, nextId) := reconcileNodeIds prev #[
    ("decl:t/s:0", "intro x hx"),
    ("decl:t/s:1", "have h : x ∈ A := hx"),
    ("decl:t/s:2", "exact hx")
  ] 12
  unless reconciled[0]!.nodeId.id == 10 &&
         reconciled[1]!.nodeId.id == 12 &&
         reconciled[2]!.nodeId.id == 11 &&
         nextId == 13 do
    throw (IO.userError s!"unexpected reconciliation: {repr reconciled}, nextId={nextId}")

  -- Synchronization conflict detection
  let base : DocumentRevision := { revisionId := 1, authoredEnglishRevision := 1, authoredLeanRevision := 1 }
  let diverged := base.bumpEnglish.bumpLean
  unless (detectSyncConflict base diverged).any (·.kind == .synchronization) do
    throw (IO.userError "expected synchronization conflict on concurrent edits")

  -- Regression: bulleted `· sorry` splicing preserves bullet and indents body
  let bulletOrig := "theorem inter_comm (A B : Set α) : A ∩ B = B ∩ A := by\n  ext\n  · sorry\n  · sorry"
  let bulletSpliced := spliceLeanStep bulletOrig 2 2 "intro x hx" "insert"
  unless containsSubstr bulletSpliced "  · intro x hx" &&
         (bulletSpliced.splitOn "  · sorry").length == 2 do
    throw (IO.userError s!"unexpected bullet splice result:\n{bulletSpliced}")

  -- Regression: `composeLeanDecl` escapes backslashes/quotes and only matches whole-token binders
  let conceptCode := composeLeanDecl .concept "Set.Subset" "a \"good\" subset" "\\subseteq"
  unless containsSubstr conceptCode "\\\\subseteq" &&
         containsSubstr conceptCode "\\\"good\\\"" do
    throw (IO.userError s!"expected escaped concept literal, got:\n{conceptCode}")
  let boolThm := composeLeanDecl .theorem "bool_id" "∀ b : Bool, b = b"
  unless !containsSubstr boolThm "Set α" do
    throw (IO.userError s!"should not infer Set α binder from Bool:\n{boolThm}")

  -- Regression: `"Since x ∈ A, we have x ∈ A ∪ B."` must not emit `:= x ∈ A` as proof term
  let sinceStep := formalizeEnglishStep "Since x ∈ A, we have x ∈ A ∪ B." (some goal4)
  match sinceStep.elaboration with
  | .elaborated code =>
    if containsSubstr code ":= x ∈ A" then
      throw (IO.userError s!"invalid Prop used as proof term: {code}")
  | other => throw (IO.userError s!"expected elaborated subclaim, got {repr other}")

/-! ## 5. End-to-end multi-step English→Lean proof execution on real elaborated InfoTrees -/

private unsafe def runEndToEndEnglishProofTests : IO Unit := do
  -- Combined source with two demo theorems to keep memory & CI time tight
  let src0 :=
"import Distill
open Distill

theorem inter_subset_left {α : Type} (A B : Set α) : A ∩ B ⊆ A := by
  intro x hx
  sorry

theorem subset_inter {α : Type} (A B C : Set α) (hCA : C ⊆ A) (hCB : C ⊆ B) : C ⊆ A ∩ B := by
  intro x hx
  sorry
"
  let (trees0, _, _) ← Distill.Informalizer.Extract.elabSource src0 "E2EProof.lean"
  -- Verify context-aware suggestions work on the real goal at line 5 (`sorry` in inter_subset_left)
  let sugRes ← Distill.suggestEnglishInTrees trees0 src0 { line := 5, character := 2 }
  unless sugRes.suggestions.size > 0 do
    throw (IO.userError "expected non-empty English suggestions on inter_subset_left goal")
  -- Apply English step to `inter_subset_left`: "Hence x ∈ A."
  let res1 ← Distill.applyEnglishStepInTrees trees0 src0 {
    english := "Hence x ∈ A."
    line := 5
    character := 2
    endLine? := some 5
    mode := "insert"
  }
  let some src1 := res1.updatedLean?
    | throw (IO.userError s!"missing updatedLean? for inter_subset_left, got: {repr res1}")
  -- Apply English step to `subset_inter` (line 9 `sorry`): "Hence x ∈ A and x ∈ B."
  let res2 ← Distill.applyEnglishStepInTrees trees0 src1 {
    english := "Hence x ∈ A ∩ B."
    line := 9
    character := 2
    endLine? := some 9
    mode := "insert"
  }
  let some src2 := res2.updatedLean?
    | throw (IO.userError s!"missing updatedLean? for subset_inter, got: {repr res2}")
  let (trees2, msgs2, _) ← Distill.Informalizer.Extract.elabSource src2 "E2EProof.lean"
  let errs2 := msgs2.toList.filter (fun m => m.severity == MessageSeverity.error)
  unless errs2.isEmpty do
    throw (IO.userError s!"elaborated E2E proofs had errors:\n{src2}")
  let doc2 ← Distill.inspectTreesWithSource trees2 (some src2)
  for thmName in ["inter_subset_left", "subset_inter"] do
    let some thm := doc2.declarations.find? (fun d => d.declName == thmName)
      | throw (IO.userError s!"missing {thmName} in final doc")
    unless thm.verification.status == .verified && !thm.verification.hasSorry do
      throw (IO.userError s!"expected verified {thmName}, got: {repr thm.verification}")

#eval runEndToEndEnglishProofTests

end Tests.Bidirectional.Basic
