import Distill
import Distill.Informalizer.Extract.Frontend

/-!
# Bidirectional Architecture, Concept DSL & Top-Level Document Tests

Tests:
1. Dedicated `distill_concept` / `distill_citation` / `distill_noun` syntax and its
   automatic integration with Lean→English rendering, hover `resolveAtom`, and English view.
2. Top-level `def`, `structure`, `inductive`, `axiom`, and comments (`/-! ... -/`, `-- ...`)
   extraction in source order so a Lean file reads like a textbook passage.
3. Flexible English→Lean formalization across demo-level rephrasings, ambiguity handling,
   honest proof gaps, context-aware autocomplete suggestions, localized Lean splicing,
   `NodeId` reconciliation, and `DocumentRevision` sync conflict detection.
-/

open Lean Distill Distill.Informalizer Distill.Bidirectional

namespace Tests.Bidirectional.Basic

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

inductive Color where
  | red
  | blue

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
  for expected in ["Passage", "Structure", "Inductive", "Definition", "Axiom", "Concept", "Note", "Theorem"] do
    unless roles.contains expected do
      throw (IO.userError s!"missing expected document role '{expected}' in {repr roles}")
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

/-! ## 3. Flexible English→Lean rephrasings, autocomplete, splicing, & conflicts -/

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
  unless (spliced.splitOn "-- header comment").length > 1 &&
         (spliced.splitOn "-- footer comment").length > 1 &&
         (spliced.splitOn "  intro x hx").length > 1 &&
         (spliced.splitOn "sorry").length == 1 do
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
  unless (bulletSpliced.splitOn "  · intro x hx").length > 1 &&
         (bulletSpliced.splitOn "  · sorry").length == 2 do
    throw (IO.userError s!"unexpected bullet splice result:\n{bulletSpliced}")

  -- Regression: `composeLeanDecl` escapes backslashes/quotes and only matches whole-token binders
  let conceptCode := composeLeanDecl .concept "Set.Subset" "a \"good\" subset" "\\subseteq"
  unless (conceptCode.splitOn "\\\\subseteq").length > 1 &&
         (conceptCode.splitOn "\\\"good\\\"").length > 1 do
    throw (IO.userError s!"expected escaped concept literal, got:\n{conceptCode}")
  let boolThm := composeLeanDecl .theorem "bool_id" "∀ b : Bool, b = b"
  unless (boolThm.splitOn "Set α").length == 1 do
    throw (IO.userError s!"should not infer Set α binder from Bool:\n{boolThm}")

  -- Regression: `"Since x ∈ A, we have x ∈ A ∪ B."` must not emit `:= x ∈ A` as proof term
  let sinceStep := formalizeEnglishStep "Since x ∈ A, we have x ∈ A ∪ B." (some goal4)
  match sinceStep.elaboration with
  | .elaborated code =>
    if (code.splitOn ":= x ∈ A").length > 1 then
      throw (IO.userError s!"invalid Prop used as proof term: {code}")
  | other => throw (IO.userError s!"expected elaborated subclaim, got {repr other}")

end Tests.Bidirectional.Basic
