import Distill.English

/-!
# Tests.English.CoreTest

Comprehensive unit test suite (31 tests) for `Distill.English`:
1. Native Verbose-Lean English tactics in `by` blocks (Tests 1–16)
2. LaTeX math notation & `normalizeLatexToLeanTerm` with zero token clashes (Tests 17–22)
3. Plain-English error translation & kernel rejection of invalid proofs (Tests 23–27)
4. Informalizer → `Distill.English` → fresh-environment round-trip verification (Tests 28–31)
-/

open Distill Distill.English

namespace Tests.English.CoreTest

/-! ## Section 1: Native Verbose-Lean English Tactics (Tests 1–16) -/

-- Test 1: Subset transitivity (`Let x ∈ S as h`, `We have ... by ...`, `We conclude ... by ...`)
theorem test01_subset_trans {α : Type} {A B C : Set α}
    (hAB : A ⊆ B) (hBC : B ⊆ C) : A ⊆ C := by
  Let x ∈ A as hx
  We have hxB : x ∈ B by hAB, hx
  We conclude x ∈ C by hBC, hxB

-- Test 2: Intersection commutativity (`By extensionality`, `Let x ∈ ...`, `Therefore`)
theorem test02_inter_comm {α : Type} (A B : Set α) : A ∩ B = B ∩ A := by
  By extensionality
  · Let x ∈ A ∩ B as hx
    We have hxA : x ∈ A by hx
    We have hxB : x ∈ B by hx
    Therefore x ∈ B ∩ A by hxB, hxA
  · Let x ∈ B ∩ A as hx
    We have hxB : x ∈ B by hx
    We have hxA : x ∈ A by hx
    Therefore x ∈ A ∩ B by hxA, hxB

-- Test 3: Element-level extensionality (`By extensionality x`, `We prove both directions`, `Assume`, `Hence`)
theorem test03_union_comm_ext {α : Type} (A B : Set α) : A ∪ B = B ∪ A := by
  By extensionality x
  We prove both directions
  · Assume hx : x ∈ A ∪ B
    Hence x ∈ B ∪ A by hx
  · Assume hx : x ∈ B ∪ A
    Hence x ∈ A ∪ B by hx

-- Test 4: Explicit case analysis (`By cases on h`, `Case h : P => ...`, `We prove the right/left side`)
theorem test04_union_comm_cases {α : Type} (A B : Set α) : A ∪ B ⊆ B ∪ A := by
  Let x ∈ A ∪ B as hx
  By cases on hx
  Case hA : x ∈ A =>
    We prove the right side
    By assumption
  Case hB : x ∈ B =>
    We prove the left side
    By assumption

-- Test 5: Distributivity (`We show both inclusions`, `We split the conjunction`, `By cases on ...`)
theorem test05_inter_union_distrib {α : Type} (A B C : Set α) :
    A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  We show both inclusions
  · Let x ∈ A ∩ (B ∪ C) as hx
    We have hxA : x ∈ A by hx
    We have hxBC : x ∈ B ∪ C by hx
    By cases on hxBC
    Case hxB : x ∈ B =>
      We prove the left side
      We split the conjunction
      · By hxA
      · By hxB
    Case hxC : x ∈ C =>
      We prove the right side
      We split the conjunction
      · By hxA
      · By hxC
  · Let x ∈ (A ∩ B) ∪ (A ∩ C) as hx
    By cases on hx
    Case hAB : x ∈ A ∩ B =>
      We conclude x ∈ A ∩ (B ∪ C) by hAB
    Case hAC : x ∈ A ∩ C =>
      We conclude x ∈ A ∩ (B ∪ C) by hAC

-- Test 6: Set difference (`∖`, `By definition`, `We conclude`)
theorem test06_sdiff_subset {α : Type} (A B : Set α) : A ∖ B ⊆ A := by
  Let x ∈ A ∖ B as hx
  By definition
  We conclude x ∈ A by hx

-- Test 7: Empty set is a subset of every set (`∅`, `Contradiction`)
theorem test07_empty_subset {α : Type} (A : Set α) : (∅ : Set α) ⊆ A := by
  Let x ∈ (∅ : Set α) as hx
  Contradiction

-- Test 8: De Morgan's law via `Suppose for contradiction` and `This contradicts`
theorem test08_demorgan_inter {α : Type} {A B : Set α} {x : α}
    (h : x ∉ A ∩ B) : x ∉ A ∨ x ∉ B := by
  Suppose for contradiction hnot : ¬ (x ∉ A ∨ x ∉ B)
  We have hxA : x ∈ A by hnot
  We have hxB : x ∈ B by hnot
  We have hxAB : x ∈ A ∩ B by hxA, hxB
  This contradicts h

-- Test 9: Classical double negation (`Suppose for contradiction`, `This contradicts`)
theorem test09_double_neg {P : Prop} (h : ¬¬P) : P := by
  Suppose for contradiction hnot : ¬P
  This contradicts h

-- Test 10: Existential elimination & witness (`Obtain x with h : P from s`, `Witness`)
theorem test10_exists_inter_comm {α : Type} {A B : Set α}
    (h : ∃ x, x ∈ A ∧ x ∈ B) : ∃ x, x ∈ B ∧ x ∈ A := by
  Obtain x with hx : x ∈ A ∧ x ∈ B from h
  Witness x
  We split the conjunction
  · By hx
  · By hx

-- Test 11: `Choose x such that P from s`, `Since J, we have ...`, `Since J, we conclude ...`
theorem test11_choose_and_since {α : Type} {A B : Set α}
    (hAB : A ⊆ B) (h : ∃ x, x ∈ A) : ∃ x, x ∈ B := by
  Choose x such that x ∈ A from h
  Since hAB, hx, we have hxB : x ∈ B
  Witness x
  Since hxB, we conclude x ∈ B

-- Test 12: User-defined `Disjoint` + `Unfolding Disjoint` + `Fix` + `Suppose for contradiction`
def Disjoint {α : Type} (A B : Set α) : Prop :=
  ∀ x, ¬(x ∈ A ∧ x ∈ B)

theorem test12_disjoint_symm {α : Type} {A B : Set α}
    (h : Disjoint A B) : Disjoint B A := by
  Unfolding Disjoint
  Fix x
  Suppose for contradiction hx : x ∈ B ∧ x ∈ A
  We have hxAB : x ∈ A ∧ x ∈ B by hx
  This contradicts h x

-- Test 13: Multi-declaration lemmas (lemma + theorem citing lemma in `By`)
theorem test13_helper_inter_left {α : Type} (A B : Set α) : A ∩ B ⊆ A := by
  Let x ∈ A ∩ B as hx
  We conclude x ∈ A by hx

theorem test13_multi_decl {α : Type} {A B C : Set α}
    (hAC : A ⊆ C) : A ∩ B ⊆ C := by
  Let x ∈ A ∩ B as hx
  We have hxA : x ∈ A by test13_helper_inter_left A B, hx
  We conclude x ∈ C by hAC, hxA

-- Test 14: `We claim h : P` (subgoal-opening form) + `We claim h2 : Q by J`
theorem test14_we_claim {α : Type} {A B C : Set α}
    (hAB : A ⊆ B) (hBC : B ⊆ C) : A ⊆ C := by
  Let x ∈ A as hx
  We claim hxB : x ∈ B
  · By hAB, hx
  We claim hxC : x ∈ C by hBC, hxB
  By assumption

-- Test 15: `By reflexivity` and `By assumption`
theorem test15_refl_and_assumption {α : Type} (A : Set α) : A = A ∧ (∀ x, x ∈ A → x ∈ A) := by
  We split the conjunction
  · By reflexivity
  · Let x
    Suppose h : x ∈ A
    By assumption

-- Test 16: Explicit typed `Let x : α` and `Fix y : α`
theorem test16_typed_let_fix {α : Type} (P : α → α → Prop)
    (h : ∀ a b, P a b) : ∀ x : α, ∀ y : α, P x y := by
  Let x : α
  Fix y : α
  By h x y

/-! ## Section 2: LaTeX Notation Macros & Normalization (Tests 17–22) -/

-- Test 17: Inline `latex[...]` in theorem statement and inside English tactics
theorem test17_latex_inter_subset {α : Type} (A B : Set α) :
    latex[A \cap B \subseteq B \cap A] := by
  Let x
  Assume hx : latex[x \in A \cap B]
  We conclude latex[x \in B \cap A] by hx

-- Test 18: LaTeX set-builder `\{`, `\}`, `\mid`, `\land`, `\notin`, `\setminus` (zero clashes!)
theorem test18_latex_sdiff_builder {α : Type} (A B : Set α) :
    latex[\{x \mid x \in A \land x \notin B\} = A \setminus B] := by
  By reflexivity

-- Test 19: LaTeX `\forall`, `\emptyset`, `\to`, `\mathrm{False}`, `\mathrm{True}`
theorem test19_latex_empty_and_bools {α : Type} :
    latex[(\forall x : α, x \in (\emptyset : Set α) \to \mathrm{False}) \land \mathrm{True}] := by
  We split the conjunction
  · Let x : α
    Assume hx : latex[x \in (\emptyset : Set α)]
    Contradiction
  · We conclude latex[\mathrm{True}]

-- Test 20: LaTeX `\exists`, `\cup`, `\iff`, `\neg`, `\ne`
theorem test20_latex_exists_iff_ne {α : Type} (A B : Set α) (a : α) :
    latex[(\exists x : α, x \in A \cup B \iff x \in B \cup A) \land \neg (a \ne a)] := by
  We split the conjunction
  · Witness a
    We prove both directions
    · Assume ha : latex[a \in A \cup B]
      We conclude latex[a \in B \cup A] by ha
    · Assume ha : latex[a \in B \cup A]
      We conclude latex[a \in A \cup B] by ha
  · Suppose for contradiction hne : latex[a \ne a]
    Contradiction

-- Test 21: `latexTerm` string form and `normalizeLatexToLeanTerm` checks
theorem test21_latex_term_str {α : Type} (A B : Set α) :
    latexTerm "A \\cap B \\subseteq A \\cup B" := by
  Let x
  Assume hx : latexTerm "x \\in A \\cap B"
  We prove the left side
  We conclude latexTerm "x \\in A" by hx

-- Test 22: Verify `normalizeLatexToLeanTerm` and `supportedLatexCommands`
#eval do
  assert! (supportedLatexCommands.size ≥ 21)
  let cmds := supportedLatexCommands.map Prod.fst
  for req in ["\\in", "\\notin", "\\subseteq", "\\cap", "\\cup", "\\setminus",
              "\\land", "\\lor", "\\to", "\\rightarrow", "\\iff", "\\leftrightarrow",
              "\\ne", "\\neq", "\\neg", "\\lnot", "\\forall", "\\exists",
              "\\emptyset", "\\mathrm{True}", "\\mathrm{False}"] do
    assert! (cmds.contains req)
  assert! (normalizeLatexToLeanTerm "$x \\in A \\cap B$" == "x ∈ A ∩ B")
  assert! (normalizeLatexToLeanTerm "$$A \\setminus B \\subseteq A$$" == "A ∖ B ⊆ A")
  assert! (normalizeLatexToLeanTerm "\\forall x, x \\notin \\emptyset \\leftrightarrow \\mathrm{True}"
    == "∀ x, x ∉ ∅ ↔ True")
  assert! (normalizeLatexToLeanTerm "\\lnot (x \\neq y) \\rightarrow x = y"
    == "¬ (x ≠ y) → x = y")
  IO.println "PASS Test 22: supportedLatexCommands & normalizeLatexToLeanTerm"

/-! ## Section 3: Plain-English Error Translation & Kernel Rejection (Tests 23–27) -/

-- Test 23: `translateLeanError` categories + JSON round-trip
#eval do
  let e1 := translateLeanError "unknown identifier 'foo'"
  assert! (e1.category == "unknown_identifier")
  assert! ((e1.plain.splitOn "'foo'").length > 1)
  assert! (e1.raw == "unknown identifier 'foo'")

  let e2 := translateLeanError "type mismatch\n  h\nhas type\n  x ∈ A\nbut is expected to have type\n  x ∈ B"
  assert! (e2.category == "type_mismatch")

  let e3 := translateLeanError "unsolved goals\n⊢ x ∈ B"
  assert! (e3.category == "unsolved_goals")

  let e4 := translateLeanError "[distill:justification] Could not verify `x ∈ B`"
  assert! (e4.category == "justification_failed")

  let e5 := translateLeanError "[distill:assumption] Expected `x ∈ A`"
  assert! (e5.category == "invalid_assumption")

  let json := Lean.toJson e1
  match Lean.fromJson? (α := PlainEnglishError) json with
  | .ok decoded => assert! (decoded == e1)
  | .error err => throw <| IO.userError s!"JSON round-trip failed: {err}"
  IO.println "PASS Test 23: translateLeanError & PlainEnglishError JSON round-trip"

open Lean Elab Command in
/-- Helper command that verifies a bad English proof snippet is REJECTED by Lean's kernel
with a `PlainEnglishError` matching `expectedCategory`. -/
elab "#assert_rejected " expectedCat:str snippet:str : command => do
  let env ← getEnv
  let (_, msgs, _) ← Distill.Informalizer.Extract.elabBodyWithEnv env snippet.getString "<neg-test>"
  let mut errs : Array PlainEnglishError := #[]
  for m in msgs.toList do
    if m.severity == .error then
      errs := errs.push (translateLeanError (← m.toString))
  if errs.isEmpty then
    throwError "Expected snippet to be rejected by Lean's kernel, but it succeeded!"
  let want := expectedCat.getString
  if !errs.any (fun e => e.category == want) then
    let got := errs.map (fun e => s!"{e.category}: {e.plain}")
    throwError "Expected error category `{want}`, but got: {got}"

-- Test 24: Invalid claim MUST be rejected by Lean's kernel
#assert_rejected "justification_failed" "
open Distill Distill.English
theorem neg_invalid_claim {α : Type} {A B : Set α} {x : α} (hA : x ∈ A) : x ∈ B := by
  We have hB : x ∈ B by hA
  By hB
"

-- Test 25: Mismatched assumption MUST be rejected by Lean's kernel
#assert_rejected "invalid_assumption" "
open Distill Distill.English
theorem neg_bad_assume {α : Type} {A B : Set α} {x : α} : x ∈ A → x ∈ A := by
  Assume h : x ∈ B
  By assumption
"

-- Test 26: Mismatched conclusion MUST be rejected by Lean's kernel
#assert_rejected "conclusion_mismatch" "
open Distill Distill.English
theorem neg_bad_conclude {α : Type} {A B : Set α} {x : α} (hA : x ∈ A) : x ∈ A := by
  We conclude x ∈ B by hA
"

-- Test 27: Unknown identifier in justification MUST be rejected
#assert_rejected "unknown_identifier" "
open Distill Distill.English
theorem neg_unknown_ident {α : Type} {A : Set α} {x : α} : x ∈ A := by
  By nonexistent_lemma
"

/-! ## Section 4: Round-Trip Verification (Tests 28–31) -/

open Lean Elab Command in
/-- Helper command that round-trips a Lean theorem through `printProofAsEnglishSyntax` and
re-elaborates the resulting `Distill.English` proof in a fresh environment, asserting
0 errors and 0 `sorry`. -/
elab "#assert_roundtrip " label:str src:str : command => do
  let env ← getEnv
  let res ← liftIO <| verifyRoundTrip env src.getString
  if !res.ok then
    let errMsgs := res.errors.map (fun e => s!"[{e.category}] {e.plain} (raw: {e.raw})")
    throwError "Round-trip `{label.getString}` failed (hasSorry={res.hasSorry}):\nEnglish proof:\n{res.englishProof}\nErrors: {errMsgs}"
  if res.hasSorry then
    throwError "Round-trip `{label.getString}` used `sorry`!"

-- Test 28: Round-trip subset transitivity
#assert_roundtrip "subset_trans" "
open Distill Distill.English
theorem rt_subset_trans {α : Type} {A B C : Set α} (hAB : A ⊆ B) (hBC : B ⊆ C) : A ⊆ C := by
  intro x hx
  have hxB : x ∈ B := hAB x hx
  exact hBC x hxB
"

-- Test 29: Round-trip intersection commutativity (inclusion)
#assert_roundtrip "inter_comm_subset" "
open Distill Distill.English
theorem rt_inter_comm_subset {α : Type} (A B : Set α) : A ∩ B ⊆ B ∩ A := by
  intro x hx
  exact ⟨hx.2, hx.1⟩
"

-- Test 30: Round-trip union commutativity (with `cases`)
#assert_roundtrip "union_comm_subset" "
open Distill Distill.English
theorem rt_union_comm_subset {α : Type} (A B : Set α) : A ∪ B ⊆ B ∪ A := by
  intro x hx
  cases hx with
  | inl hA => exact Or.inr hA
  | inr hB => exact Or.inl hB
"

-- Test 31: Round-trip set equality via `Set.ext`
#assert_roundtrip "inter_comm_eq" "
open Distill Distill.English
theorem rt_inter_comm_eq {α : Type} (A B : Set α) : A ∩ B = B ∩ A := by
  apply Set.ext
  · intro x hx
    exact ⟨hx.2, hx.1⟩
  · intro x hx
    exact ⟨hx.2, hx.1⟩
"

end Tests.English.CoreTest
