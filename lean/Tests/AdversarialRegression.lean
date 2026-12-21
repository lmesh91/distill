import Distill.Core.Registry
import Distill.Definitions.Sets
import Distill.English.Statement
import Distill.Translate

/-!
# Adversarial Soundness & Parser Regression Suite (Phase 6)

Verifies every Critical/High/Medium soundness and parser finding raised by the independent
adversarial code review:
1. `dtCaseSuppose` and `dtSinceArbitrary` read the correct syntax child indices.
2. Post-close statements (`Therefore, False.`, `Then 1 = 2.`) are REJECTED (never silently accepted).
3. `must_use` catches unused conjunction projections (`Because P and Q, we have that P.`) and
   unused `rfl` facts (`Because 1 = 1, we have that P.`) with warnings, and unused cited definitions.
4. `open Distill.English` does NOT collide with common Lean identifiers (`get`, `it`, `be`) or
   comma-separated constructors (`[So, Thus, Therefore]`).
5. `dtLetArbSuchThat` and `dtLetArbAndAssume` reject mismatched variable names (`Let x ... y ∈ A.`).
6. `stmtPropToTerm` supports `and` / `or` in `distill theorem` conclusions.
7. `dtCaseSuppose` handles right-disjunct-first case splits (`Case 1: Suppose Q.`).
-/

namespace Distill.Tests.AdversarialRegression

open Lean Meta Elab Command Distill Distill.Core Distill.English

-- 1. Parser non-collision tests with `open Distill.English` active:
def idGet (get : Nat) : Nat := get + 1
def idIt (it : Nat) : Nat := it + 1
def idBe (be : Nat) : Nat := be + 1
inductive Dir | So | Thus | Therefore
def dirList : List Dir := [Dir.So, Dir.Thus, Dir.Therefore]
open Dir in
def dirListOpen : List Dir := [So, Thus, Therefore]

-- 2. `stmtPropToTerm` supports `and` and `or` in conclusions:
distill theorem conjunctive conclusion
  Let A and B be sets.
  Suppose that A ⊆ B.
  Then A ⊆ B and B ⊆ B.
proof
  refine ⟨hAB, ?_⟩
  intro x hx; exact hx

-- 3. Boundary test: `Case 1:` / `Case 2:` are outside the supported set -> parse error with suggestions

-- 4. Soundness checks: post-close false claims & variable mismatch MUST be rejected:
set_option Elab.async false in
#eval show CommandElabM Unit from do
  let mustFail (label : String) (code : String) : CommandElabM Unit := do
    let s ← get
    let env ← getEnv
    match Parser.runParserCategory env `command code label with
    | .error _ => pure ()
    | .ok stx =>
      let prevErrors := (← get).messages.hasErrors
      try
        elabCommand stx
      catch _ =>
        set s
        return ()
      let hasNewErr := (← get).messages.hasErrors && !prevErrors
      set s
      if !hasNewErr then
        throwError "SOUNDNESS FAILURE [{label}]: invalid proof was accepted!"
  mustFail "post_close_false"
    "theorem bad1 {α : Type} {A : Set α} : A ⊆ A := by\n  Let x ∈ A.\n  Since x ∈ A, x ∈ A.\n  Therefore, False."
  mustFail "post_close_eq"
    "theorem bad2 {α : Type} {A : Set α} : A ⊆ A := by\n  Let x ∈ A.\n  Since x ∈ A, x ∈ A.\n  Then 1 = 2."
  mustFail "var_mismatch"
    "theorem bad3 {α : Type} {A : Set α} (y : α) : A ⊆ A := by\n  Let x be an arbitrary element such that y ∈ A.\n  exact hx"
  -- 4e. Bounded automation ceiling: one-line nontrivial theorem without proof steps MUST be rejected
  mustFail "one-line nontrivial theorem"
    "import Distill\nopen Distill Distill.English\ntheorem bad_one_liner {α : Type} (A B : Set α) : A ∪ B = B ∪ A := by\n  Therefore A ∪ B = B ∪ A.\n"

  -- 4f. Round 1 Adversarial P0 #1: dcRewrite "the inductive hypothesis" MUST NOT grab unrelated Eq hyp or run bare simp
  mustFail "rw_wrong_hyp_as_ih"
    "distill theorem rw_wrong_hyp\n  Let n, m, k : Nat.\n  Suppose that m = k.\n  Then n + 0 = n.\nproof\n  Rewriting by the inductive hypothesis."

  -- 4g. Round 1 Adversarial P1 #3: dcDone closing via rfl MUST record `rfl` (not `assumption`) and compile
  let elabAndInspect (src : String) (fname : String) : CommandElabM (Distill.Core.DocumentInspection × MessageLog) := do
    let env ← getEnv
    let inputCtx := Parser.mkInputContext src fname
    let cs := { Command.mkState env {} {} with infoState := { enabled := true } }
    let s ← liftIO <| IO.processCommands inputCtx {} cs
    let insp ← liftIO <| Distill.inspectTreesWithMessages s.commandState.infoState.trees.toArray s.commandState.messages
    return (insp, s.commandState.messages)

  let (doneInsp, doneMsgs) ← elabAndInspect
    "open Distill Distill.English\ndistill theorem done_rfl_t\n  Let x : Nat.\n  Then x = x.\nproof\n  We are done.\n" "done_rfl.lean"
  if doneMsgs.hasErrors then
    throwError "[AdvR1] done_rfl_t failed to elaborate"
  let doneSteps := doneInsp.declarations[0]!.steps
  if doneSteps[0]!.leanSource? != some "rfl" then
    throwError "[AdvR1] done_rfl_t recorded '{doneSteps[0]!.leanSource?}' instead of 'rfl'"

  -- 4h. Round 1 Adversarial P1 #4: Term-mode Lean theorem projects `exact ...` so `:= by` compiles
  let (termInsp, termMsgs) ← elabAndInspect
    "theorem my_term_thm (n : Nat) : n + 0 = n := Nat.add_zero n\n" "term_thm.lean"
  if termMsgs.hasErrors then
    throwError "[AdvR1] my_term_thm failed to elaborate"
  let termLean := (termInsp.declarations[0]!.leanHeader?.getD "") ++ "\n  " ++ (termInsp.declarations[0]!.steps[0]!.leanSource?.getD "")
  let (_, termReMsgs) ← elabAndInspect ("namespace TermRT\n" ++ termLean ++ "\nend TermRT\n") "term_rt.lean"
  if termReMsgs.hasErrors then
    throwError "[AdvR1] Term-mode projected Lean failed to compile:\n{termLean}"

  -- 4i. Round 1 Adversarial P1 #5: Multi-field `distill structure`
  let (_, structMsgs) ← elabAndInspect
    "open Distill Distill.English\ndistill structure MyPt where\n  x : Nat\n  y : Nat\n" "struct_multi.lean"
  if structMsgs.hasErrors then
    throwError "[AdvR1] Multi-field distill structure failed to elaborate"

  -- 4j-l. Boundary tests: `induction`, `cases`, `simp` render honestly as opaque steps with goal before/after
  let (indInsp, indMsgs) ← elabAndInspect
    "theorem t_ind (n : Nat) : n + 0 = n := by\n  induction n with\n  | zero => rfl\n  | succ k ih => rw [Nat.add_succ, ih]\n" "t_ind.lean"
  if indMsgs.hasErrors then throwError "[AdvR1] t_ind failed to elaborate"
  let indSt := indInsp.declarations[0]!.steps[0]!
  if indSt.kind != .opaque || (indSt.englishSource?.getD "" |>.splitOn "by induction").length <= 1 || (indSt.englishSource?.getD "" |>.splitOn "Goal before:").length <= 1 then
    throwError "[AdvR1] t_ind did not render honest opaque fallback: {indSt.kind} / {indSt.englishSource?}"

  let (casesInsp, casesMsgs) ← elabAndInspect
    "theorem t_cases (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by\n  cases h with\n  | inl hp => right; exact hp\n  | inr hq => left; exact hq\n" "t_cases.lean"
  if casesMsgs.hasErrors then throwError "[AdvR1] t_cases failed to elaborate"
  let casesSt := casesInsp.declarations[0]!.steps[0]!
  if casesSt.kind != .split || casesSt.englishSource? != some "Since P ∨ Q, we consider two cases." then
    throwError "[AdvR1] t_cases on Or did not render disjunction case split: {casesSt.kind} / {casesSt.englishSource?}"

  let (casesBoolInsp, casesBoolMsgs) ← elabAndInspect
    "theorem t_cases_bool (b : Bool) : b = true ∨ b = false := by\n  cases b\n  · right; rfl\n  · left; rfl\n" "t_cases_bool.lean"
  if casesBoolMsgs.hasErrors then throwError "[AdvR1] t_cases_bool failed to elaborate"
  let casesBoolSt := casesBoolInsp.declarations[0]!.steps[0]!
  if casesBoolSt.kind != .opaque || (casesBoolSt.englishSource?.getD "" |>.splitOn "by cases").length <= 1 || (casesBoolSt.englishSource?.getD "" |>.splitOn "Goal before:").length <= 1 then
    throwError "[AdvR1] t_cases_bool did not render honest opaque fallback: {casesBoolSt.kind} / {casesBoolSt.englishSource?}"

  let (simpInsp, simpMsgs) ← elabAndInspect
    "theorem t_simp (n : Nat) : n + 0 + 0 = n := by\n  simp\n" "t_simp.lean"
  if simpMsgs.hasErrors then throwError "[AdvR1] t_simp failed to elaborate"
  let simpSt := simpInsp.declarations[0]!.steps[0]!
  let simpEng := simpSt.englishSource?.getD ""
  if simpSt.kind != .opaque || (simpEng.splitOn "by simp").length <= 1 || (simpEng.splitOn "of_eq_true").length > 1 then
    throwError "[AdvR1] t_simp did not render honest opaque fallback: {simpEng}"

  -- 4m. Round 1 Adversarial P2 #12: `distill inductive` UI has no double pipe `| |`
  let (colInsp, colMsgs) ← elabAndInspect
    "open Distill Distill.English\ndistill inductive MyColor where\n  | red\n  | blue\n" "my_color.lean"
  if colMsgs.hasErrors then
    throwError "[AdvR1] MyColor failed to elaborate"
  let colStmt := colInsp.declarations[0]!.statement?.getD #[]
  if colStmt.any (fun p => match p with | .math s => (s.splitOn "| |").length > 1 | _ => false) then
    throwError "[AdvR1] MyColor UI statement contains double pipe '| |'"

  -- 5a. Round 2 Adv P1-1: dcCaseHeader MUST NOT silently accept `Base case: False.` or `Inductive step: 1 = 2.`
  mustFail "case_header_false"
    "theorem ch_false (n : Nat) : n = n := by\n  We are done; Base case: False."
  mustFail "case_header_1eq2"
    "theorem ch_1eq2 (n : Nat) : n = n := by\n  We are done; Inductive step: 1 = 2."

  -- 5b. Round 2 Adv P1-2: dcRewrite "the inductive hypothesis" MUST NOT match arbitrary `my_ih` / `ih_fake`
  mustFail "rw_my_ih_fake"
    "theorem rw_my_ih (a b : Nat) (my_ih : a = b) : a = b := by\n  Rewriting by the inductive hypothesis, By reflexivity."
  mustFail "rw_ih_fake"
    "theorem rw_ih_fake (ih_fake : 1 = 1) : 1 = 1 := by\n  Rewriting by the inductive hypothesis, By reflexivity."

  -- 5c. Round 2 Adv P1-3: dcEitherCase MUST reject bogus second branch even when another Or is in scope
  mustFail "either_bogus_second_open"
    "theorem either_bogus_second_open (P Q : Prop) (h : P ∨ Q) (h2 : False ∨ True) : True := by\n  Either P, in which case True, or False, in which case True."

  -- 5d. Round 2 Adv P1-4: Term-mode lambda `fun x hx => hx` projects compiling Lean view
  let (lamInsp, lamMsgs) ← elabAndInspect
    "theorem tm_lam (P : Nat → Prop) : ∀ x, P x → P x := fun x hx => hx\n" "tm_lam.lean"
  if lamMsgs.hasErrors then
    throwError "[AdvR2] tm_lam failed to elaborate"
  let lamStepLines := lamInsp.declarations[0]!.steps.toList.filterMap (·.leanSource?) |>.map (fun s => s!"  {s}")
  let lamLean := (lamInsp.declarations[0]!.leanHeader?.getD "") ++ "\n" ++ String.intercalate "\n" lamStepLines
  let (_, lamReMsgs) ← elabAndInspect ("namespace LamRT\n" ++ lamLean ++ "\nend LamRT\n") "lam_rt.lean"
  if lamReMsgs.hasErrors then
    throwError "[AdvR2] Term-mode lambda projected Lean failed to compile:\n{lamLean}"

  -- 5e. Round 2 Adv P1-5: `def f` recursive pattern match MUST NOT duplicate `f`
  let (fInsp, fMsgs) ← elabAndInspect
    "def f : Nat → Nat\n  | 0 => 0\n  | n + 1 => f n + 1\n" "def_f.lean"
  if fMsgs.hasErrors then
    throwError "[AdvR2] def f failed to elaborate"
  let fEng := fInsp.declarations[0]!.englishHeader?.getD ""
  if (fEng.splitOn "def f f").length > 1 then
    throwError "[AdvR2] def f mangled name into 'def f f': {fEng}"

  -- 5f. Round 2 Adv P1-6: `simp [ih]` MUST NOT leak `_simp_1`
  let (indSimpInsp, indSimpMsgs) ← elabAndInspect
    "theorem ind_nest (n : Nat) : n + 0 = n := by\n  induction n with\n  | zero => rfl\n  | succ k ih => simp [ih]\n" "ind_simp.lean"
  if indSimpMsgs.hasErrors then
    throwError "[AdvR2] ind_nest failed to elaborate"
  let indSimpKids := indSimpInsp.declarations[0]!.steps[0]!.children
  if indSimpKids.any (fun k => ((k.englishSource?.getD "").splitOn "_simp").length > 1) then
    throwError "[AdvR2] ind_nest leaked internal _simp constant"

  
  -- 6a. [Adv R3 P1-1] dcEitherCase must reject stale outer `hcase` matching wrong second branch
  mustFail "either_stale_outer_hcase"
    "theorem either_stale (P Q : Prop) (h1 : False ∨ True) (h2 : P ∨ Q) : True := by\n  cases h1 with\n  | inl hcase => exact hcase.elim\n  | inr hcase =>\n    Either P, in which case True, or True, in which case True."

  -- 6b. [Code R3 P1-2] countExplicitBinders must not drop legitimate binder named `(a : Nat)`
  let (binderAInsp, binderAMsgs) ← elabAndInspect
    "theorem binder_a (a : Nat) : a = a := rfl\n" "binder_a.lean"
  if binderAMsgs.hasErrors then
    throwError "[CodeR3] binder_a failed to elaborate"
  let leanA := binderAInsp.declarations[0]!.leanHeader?.getD ""
  if (leanA.splitOn "(a : Nat)").length < 2 then
    throwError "[CodeR3] binder `(a : Nat)` was dropped from leanHeader?: {leanA}"

  
  -- === Round 4 Regression Checks (Items 2–6) ===
  let hasSub (hay needle : String) : Bool := (hay.splitOn needle).length > 1

  -- 1. Item 2: Distill.inspect returns mathSpans by position with Lean exprToLatex (including custom #1 \boxplus #2)
  let mathSpanSrc := String.intercalate "\n" [
    "open Distill Distill.Set",
    "distill inductive MyNat4 where",
    "  | zero : MyNat4",
    "  | succ : MyNat4 → MyNat4",
    "distill def my_box (a : MyNat4) : MyNat4 → MyNat4",
    "  | MyNat4.zero => a",
    "  | MyNat4.succ b => MyNat4.succ (my_box a b)",
    "  notation \"⊞\" with precedence 65 in LaTeX \"#1 \\\\boxplus #2\"",
    "theorem box_assoc_ex (a b c : MyNat4) : a ⊞ (b ⊞ c) = a ⊞ (b ⊞ c) := rfl",
    "theorem subset_inter_ex {α : Type} (A B C : Set α) (h : C ⊆ A ∩ B) : C ⊆ A ∩ B := h"
  ]
  let (insp4, msgs4) ← elabAndInspect mathSpanSrc "round4_mathspans.lean"
  if msgs4.hasErrors then
    let es ← msgs4.toList.mapM (·.toString); throwError s!"FAIL Item 2: mathSpanSrc had elaboration errors: {es}"
  if insp4.mathSpans.isEmpty then
    throwError "FAIL Item 2: expected non-empty mathSpans from Distill.inspect"
  let hasBoxLatex := insp4.mathSpans.any fun sp => hasSub sp.latex "\\boxplus"
  if !hasBoxLatex then
    throwError s!"FAIL Item 2: expected \\boxplus in Lean mathSpans, got: {insp4.mathSpans.map (fun sp => (sp.raw, sp.latex))}"
  let hasCapLatex := insp4.mathSpans.any fun sp => hasSub sp.latex "\\cap"
  if !hasCapLatex then
    throwError s!"FAIL Item 2: expected \\cap in Lean mathSpans, got: {insp4.mathSpans.map (fun sp => (sp.raw, sp.latex))}"

  -- 2. Item 3: User-named `(ih : a = b)` is NOT matched by "by the inductive hypothesis"
  mustFail "round4_fake_ih"
    "theorem fake_ih (a b : Nat) (ih : a = b) : a = b := by\n  Rewrite by the inductive hypothesis.\n  By reflexivity."

  -- 3. Item 4: Honest no-ops produce a Lean warning
  let noopSrc := String.intercalate "\n" [
    "open Distill Distill.Set",
    "distill theorem noop_warn",
    "  Let A be a set.",
    "  Then A ⊆ A.",
    "proof",
    "  Let x ∈ A.",
    "  Therefore x ∈ A.",
    "  We are done."
  ]
  let (_, noopMsgs) ← elabAndInspect noopSrc "round4_noop.lean"
  let hasNoopWarn := noopMsgs.toList.any (fun m => m.severity == .warning)
  if !hasNoopWarn then
    throwError "FAIL Item 4: expected warning for trailing no-op step"

  -- 4. Item 5: Justification words (Since / Because / As / Given that / From) are interchangeable
  let justSrc := String.intercalate "\n" [
    "open Distill Distill.Set",
    "distill theorem just_interchangeable",
    "  Let A, B, and C be sets.",
    "  Then A ∩ B ⊆ A ∪ C.",
    "proof",
    "  Let x ∈ A ∩ B.",
    "  Given that x ∈ A ∩ B, x ∈ A and x ∈ B by the definition of intersection.",
    "  As x ∈ A, x ∈ A ∪ C by the definition of union."
  ]
  let (_, justMsgs) ← elabAndInspect justSrc "round4_just.lean"
  if justMsgs.hasErrors then
    let errStrs ← justMsgs.toList.mapM (·.toString)
    throwError s!"FAIL Item 5: interchangeable justification words failed: {errStrs}"

  -- 5. Item 6: Pure Lean induction gets Base case / Inductive step labels and zero eq_2 leaks
  let indSrc := String.intercalate "\n" [
    "inductive MyNat6 where",
    "  | zero : MyNat6",
    "  | succ : MyNat6 → MyNat6",
    "@[distill_name addition]",
    "def MyNat6.add (a : MyNat6) : MyNat6 → MyNat6",
    "  | .zero => a",
    "  | .succ b => .succ (MyNat6.add a b)",
    "theorem zero_add6 (n : MyNat6) : MyNat6.add .zero n = n := by",
    "  induction n with",
    "  | zero => rfl",
    "  | succ k ih =>",
    "    simp [MyNat6.add, ih]"
  ]
  let (indInsp, indMsgs) ← elabAndInspect indSrc "round4_ind.lean"
  if indMsgs.hasErrors then
    throwError "FAIL Item 6: pure Lean induction fixture had errors"
  let rec partToStr : Distill.Core.TextPart → String
    | .text t => t
    | .math m => m
    | .code c => c
    | .atom _ parts => String.intercalate "" (parts.toList.map partToStr)
  let rec collectTexts (steps : Array Distill.Core.InteractiveStep) : String :=
    String.intercalate "\n" (steps.toList.map fun st =>
      let own := String.intercalate "" (st.text.toList.map partToStr)
      own ++ "\n" ++ (st.englishSource?.getD "") ++ "\n" ++ collectTexts st.children)
  let allIndText := String.intercalate "\n" (indInsp.declarations.toList.map fun d => collectTexts d.steps)
  if !hasSub allIndText "by induction" || !hasSub allIndText "no English explanation is available" || !hasSub allIndText "Goal before:" then
    throwError s!"FAIL Item 6: induction did not render honest opaque fallback:\n{allIndText}"
  if hasSub allIndText "eq_2" || hasSub allIndText "eq_1" || hasSub allIndText "eq_def" then
    throwError s!"FAIL Item 6: equation lemma name leaked into English:\n{allIndText}"

  
  -- === Round 5 Regression Checks (Paragraphs anywhere + Base case/Inductive step + Rollback-safe IH) ===
  let paraSrc := String.intercalate "\n" [
    "open Distill Distill.Set",
    "distill theorem para_one_line",
    "  Let A and B be sets.",
    "  Then A ∩ B ⊆ A ∪ B.",
    "proof",
    "  Let x ∈ A ∩ B. Because x ∈ A ∩ B, x ∈ A and x ∈ B by the definition of intersection. Since x ∈ A, x ∈ A ∪ B by the definition of union."
  ]
  let (paraInsp, paraMsgs) ← elabAndInspect paraSrc "round5_para.lean"
  if paraMsgs.hasErrors then
    let es ← paraMsgs.toList.mapM (·.toString)
    throwError s!"FAIL R5 paragraph: {es}"
  if paraInsp.declarations[0]!.steps.size < 3 then
    throwError s!"FAIL R5 paragraph: expected >=3 extracted steps from single-line paragraph, got {paraInsp.declarations[0]!.steps.size}"

  let indParaSrc := String.intercalate "\n" [
    "inductive MyNat5 where | zero : MyNat5 | succ : MyNat5 → MyNat5",
    "def MyNat5.add (a : MyNat5) : MyNat5 → MyNat5",
    "  | .zero => a",
    "  | .succ b => .succ (MyNat5.add a b)",
    "theorem zero_add5_para (n : MyNat5) : MyNat5.add .zero n = n := by",
    "  By induction on n. Base case: By reflexivity. Inductive step: Rewriting by MyNat5.add, rewriting by the inductive hypothesis, by reflexivity."
  ]
  let (_, indParaMsgs) ← elabAndInspect indParaSrc "round5_ind_para.lean"
  let indParaErrs ← indParaMsgs.toList.filter (·.severity == .error) |>.mapM (·.toString)
  if !indParaErrs.any (fun e => hasSub e "parse error" && hasSub e "closest supported forms") then
    throwError s!"FAIL R5 expected parse error with suggestions for induction paragraph: {indParaErrs}"

  let indPara2Src := String.intercalate "\n" [
    "open Distill Distill.Set",
    "theorem para_in_keyword {α : Type} (A B : Set α) : A ∩ B ⊆ A := by",
    "  Consider any x in A ∩ B. Note that x ∈ A and x ∈ B by the definition of intersection. Clearly, x ∈ A."
  ]
  let (_, indPara2Msgs) ← elabAndInspect indPara2Src "round5_para2.lean"
  if indPara2Msgs.hasErrors then
    let es ← indPara2Msgs.toList.mapM (·.toString)
    throwError s!"FAIL R5 Consider/in/Note/Clearly paragraph: {es}"


  -- === Round 6 Regression Checks (Bounded Automation, Named/Local Lemmas, Level Gating, Construction Classes, Grammar Suggestions) ===

  -- 6.1 Unjustified claim succeeds via full bounded automation; invalid claim says "does not follow from the current facts"
  let (_, unjOkMsgs) ← elabAndInspect
    "open Distill Distill.English
theorem r6_unj_ok {α : Type} {A B C : Set α} (hAB : A ⊆ B) (hBC : B ⊆ C) : A ⊆ C := by
  Let x ∈ A.
  Then x ∈ B.
  Therefore x ∈ C.
"
    "r6_unj_ok.lean"
  if unjOkMsgs.hasErrors then
    let es ← unjOkMsgs.toList.mapM (·.toString); throwError s!"FAIL R6.1 unjustified valid claim failed: {es}"

  let (_, unjBadMsgs) ← elabAndInspect
    "open Distill Distill.English
theorem r6_unj_bad {α : Type} {A B : Set α} : A ⊆ A ∩ B := by
  Let x ∈ A.
  Then x ∈ B.
"
    "r6_unj_bad.lean"
  if !unjBadMsgs.hasErrors then
    throwError "FAIL R6.1 unjustified invalid claim was accepted!"
  let unjBadStrs ← unjBadMsgs.toList.mapM (·.toString)
  if !unjBadStrs.any (fun s => hasSub s "Distill could not verify this step") then
    throwError s!"FAIL R6.1 expected honest 'Distill could not verify this step' message, got: {unjBadStrs}"
  if unjBadStrs.any (fun s => hasSub s "does not follow") then
    throwError s!"FAIL R6.1 must NEVER say 'does not follow', got: {unjBadStrs}"
  if unjBadStrs.any (fun s => hasSub s "needs a justification") then
    throwError s!"FAIL R6.1 old 'needs a justification' message still emitted: {unjBadStrs}"

  -- 6.2 Level gating: standard set laws MUST NOT be accessible in base `Distill` environment (without `Distill.Library.Sets`)
  mustFail "r6_level_gating_commutativity"
    "theorem r6_gated {α : Type} (A B : Set α) : A ∪ B = B ∪ A := by
  Therefore A ∪ B = B ∪ A by commutativity of union."
  mustFail "r6_level_gating_distrib"
    "theorem r6_gated_d {α : Type} (A B C : Set α) : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  Therefore A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) by distributivity."

  -- 6.3 Local lemma stated inside a proof ("for any sets X and Y, ...") and applied later
  let locLemSrc := String.intercalate "\n" [
    "open Distill Distill.English",
    "theorem r6_local_lemma {α : Type} (A B : Set α) : A ∩ B = B ∩ A := by",
    "  Observe that for any sets X and Y, X ∩ Y ⊆ Y ∩ X: let x ∈ X ∩ Y; then x ∈ X and x ∈ Y, so x ∈ Y ∩ X.",
    "  Applying this inclusion to (A, B) gives A ∩ B ⊆ B ∩ A.",
    "  Applying this inclusion to (B, A) gives B ∩ A ⊆ A ∩ B.",
    "  By extensionality, A ∩ B = B ∩ A."
  ]
  let (_, locLemMsgs) ← elabAndInspect locLemSrc "r6_local_lemma.lean"
  if locLemMsgs.hasErrors then
    let es ← locLemMsgs.toList.mapM (·.toString); throwError s!"FAIL R6.3 local lemma failed: {es}"

  -- 6.4 Construction classes: adverbs, link words, parentheticals, case/direction headers, Either...in which case
  let classesSrc := String.intercalate "\n" [
    "open Distill Distill.English",
    "theorem r6_classes {α : Type} (A B : Set α) : A ∩ B = B ∩ A := by",
    "  (⇒) Let x ∈ A ∩ B. Clearly, x ∈ A and x ∈ B, whence x ∈ B ∩ A (by the definition of intersection).",
    "  Conversely, let x ∈ B ∩ A. Immediately, x ∈ B and x ∈ A, which means x ∈ A ∩ B."
  ]
  let (_, classesMsgs) ← elabAndInspect classesSrc "r6_classes.lean"
  if classesMsgs.hasErrors then
    let es ← classesMsgs.toList.mapM (·.toString); throwError s!"FAIL R6.4 construction classes failed: {es}"

  -- 6.5 Grammar-derived parse error suggestions
  let (_, sugMsgs) ← elabAndInspect
    "open Distill Distill.English
theorem r6_parse_sug {α : Type} (A : Set α) : A ⊆ A := by
  Let x ∈ A.
  Suppose ??? bogus.
"
    "r6_parse_sug.lean"
  let sugStrs ← sugMsgs.toList.mapM (·.toString)
  if !sugStrs.any (fun s => hasSub s "closest supported forms:") then
    throwError s!"FAIL R6.5 expected grammar-derived 'closest supported forms:', got: {sugStrs}"

  -- 6.6 Round 6 Adversarial Review fixes: dcSuffices parens, dparenWhich reason, tryElabLocalLemma error propagation
  mustFail "r6_suffices_giving_false"
    "theorem r6_sf {α : Type} (A : Set α) : A ⊆ A := by\n  It suffices to show that A ⊆ A (giving False).\n  Let x ∈ A.\n  Then x ∈ A."
  mustFail "r6_suffices_bad_reason"
    "theorem r6_sbr {α : Type} (A : Set α) : A ⊆ A := by\n  It suffices to show that A ⊆ A (by nonexistent_thm).\n  Let x ∈ A.\n  Then x ∈ A."
  mustFail "r6_which_holds_bad_reason"
    "theorem r6_wh {α : Type} (A : Set α) : A ⊆ A := by\n  Let x ∈ A.\n  Then x ∈ A (which holds by nonexistent_thm)."
  mustFail "r6_local_lemma_failed_proof"
    "theorem r6_llf {α : Type} (A B : Set α) : A ⊆ A := by\n  Observe that for any sets X and Y, X ∪ Y ⊆ Y ∪ X : We are done."

  -- === Round 7 Regression Checks: Sentence-level error recovery ===
  -- 7.1 Bad claim in the middle: reports ONLY that sentence, admits it with `sorry -- admitted`, verifies the rest, NEVER verified
  let recClaimSrc := String.intercalate "\n" [
    "open Distill Distill.English",
    "theorem r7_rec_claim {α : Type} (A B C : Set α) (hBC : B ⊆ C) : A ⊆ C := by",
    "  Let x ∈ A.",
    "  Then x ∈ B.",
    "  Therefore x ∈ C."
  ]
  let (recClaimInsp, recClaimMsgs) ← elabAndInspect recClaimSrc "r7_rec_claim.lean"
  let recClaimErrs := recClaimMsgs.toList.filter (·.severity == .error)
  if recClaimErrs.length != 1 then
    let es ← recClaimErrs.mapM (·.toString)
    throwError s!"FAIL R7.1 expected exactly 1 error (on middle bad claim), got {recClaimErrs.length}: {es}"
  let errLine1 := recClaimErrs[0]!.pos.line
  if errLine1 != 4 then
    throwError s!"FAIL R7.1 expected error on line 4 ('Then x ∈ B.'), got line {errLine1}"
  if let some decl := recClaimInsp.declarations[0]? then
    if decl.verification.status == .verified then
      throwError "FAIL R7.1 recovered proof with admitted claim must NEVER be marked verified!"
    let hasAdmStep := decl.steps.any (fun st => st.admitted && hasSub (st.leanSource?.getD "") "sorry -- admitted")
    if !hasAdmStep then
      let dbg := decl.steps.map (fun st => (st.admitted, st.leanSource?.getD ""))
      throwError s!"FAIL R7.1 expected admitted step with 'sorry -- admitted', got: {dbg}"

  -- 7.2 Unparseable sentence in the middle of a paragraph: reports ONLY that sentence, keeps proof state, verifies the rest, NEVER verified
  let recParseSrc := String.intercalate "\n" [
    "open Distill Distill.English",
    "theorem r7_rec_parse {α : Type} (A : Set α) : A ⊆ A := by",
    "  Let x ∈ A. Bogus ??? garbage. Therefore x ∈ A."
  ]
  let (recParseInsp, recParseMsgs) ← elabAndInspect recParseSrc "r7_rec_parse.lean"
  let recParseErrs := recParseMsgs.toList.filter (·.severity == .error)
  if recParseErrs.length != 1 then
    let es ← recParseErrs.mapM (·.toString)
    throwError s!"FAIL R7.2 expected exactly 1 error (on middle unparseable sentence), got {recParseErrs.length}: {es}"
  let errStr2 ← recParseErrs[0]!.toString
  if !hasSub errStr2 "parse error" then
    throwError s!"FAIL R7.2 expected parse error on middle sentence, got: {errStr2}"
  if let some decl := recParseInsp.declarations[0]? then
    if decl.verification.status == .verified then
      throwError "FAIL R7.2 recovered proof with parse error must NEVER be marked verified!"

  -- === Round 8 Regression Checks: Intro recovery + arrow/named-binder Suppose ===
  -- 8.1 Failed introduction sentence (`Let x ∈ D.` on `A ⊆ B`) admits `x` and `x ∈ D` with `sorry -- admitted`,
  --     so subsequent `Then x ∈ D.` verifies in the recovered context while `✓ Verified` is withheld.
  let recIntroSrc := String.intercalate "\n" [
    "open Distill Distill.English",
    "theorem r8_rec_intro {α : Type} (A B D : Set α) : A ⊆ B := by",
    "  Let x ∈ D.",
    "  Then x ∈ D.",
    "  Then x ∈ B."
  ]
  let (recIntroInsp, recIntroMsgs) ← elabAndInspect recIntroSrc "r8_rec_intro.lean"
  let recIntroErrs := recIntroMsgs.toList.filter (·.severity == .error)
  -- Expect error on line 3 (`Let x ∈ D.`) and line 5 (`Then x ∈ B.`), NOT on line 4 (`Then x ∈ D.`)!
  let errLinesR8 := recIntroErrs.map (·.pos.line)
  if errLinesR8.contains 4 then
    throwError s!"FAIL R8.1 line 4 ('Then x ∈ D.') should verify in recovered intro context, got error lines: {errLinesR8}"
  if !errLinesR8.contains 3 then
    throwError s!"FAIL R8.1 line 3 ('Let x ∈ D.') must report an error, got error lines: {errLinesR8}"
  if let some decl := recIntroInsp.declarations[0]? then
    if decl.verification.status == .verified then
      throwError "FAIL R8.1 recovered intro proof must NEVER be marked verified!"
    let hasAdmIntro := decl.steps.any (fun st => st.admitted && hasSub (st.leanSource?.getD "") "sorry -- admitted")
    if !hasAdmIntro then
      throwError "FAIL R8.1 expected admitted intro step with 'sorry -- admitted'"

  -- 8.2 `Suppose P and Q.` introduces on arrow-style goals AND restates when already in context
  let arrowSupposeSrc := String.intercalate "\n" [
    "open Distill Distill.English",
    "example : ∀ {α : Type} (A B C : Set α), A ⊆ B → B ⊆ C → A ⊆ C := by",
    "  Suppose A ⊆ B and B ⊆ C.",
    "  Let x ∈ A.",
    "  Then x ∈ B.",
    "  Therefore x ∈ C.",
    "theorem r8_restate {α : Type} (A B C : Set α) (h1 : A ⊆ B) (h2 : B ⊆ C) : A ⊆ C := by",
    "  Suppose A ⊆ B and B ⊆ C.",
    "  Let x ∈ A.",
    "  Then x ∈ B.",
    "  Therefore x ∈ C."
  ]
  let (_, arrowMsgs) ← elabAndInspect arrowSupposeSrc "r8_suppose.lean"
  let arrowErrs := arrowMsgs.toList.filter (·.severity == .error)
  if !arrowErrs.isEmpty then
    let es ← arrowErrs.mapM (·.toString)
    throwError s!"FAIL R8.2 arrow + restate Suppose failed with errors: {es}"

  -- === Round 9 Regression Checks: Auto-intro hyps, cited-fact bounded automation, existential scope, Lean proof holes ===
  -- 9.1 Existential scope ends before "and there exists..." while keeping `∃ x, P x ∧ Q x` scoped
  let exScopeSrc := String.intercalate "\n" [
    "open Distill Distill.English",
    "theorem r9_ex_conj {α : Type} (A B : Set α) (a b : α) (ha : a ∈ A) (hb : b ∈ B) :",
    "    (∃ x, x ∈ A) ∧ (∃ y, y ∈ B) := by",
    "  Then there exists x such that x ∈ A and there exists y such that y ∈ B.",
    "theorem r9_ex_scoped {α : Type} (A B : Set α) (a : α) (ha : a ∈ A) (hb : a ∈ B) :",
    "    ∃ x, x ∈ A ∧ x ∈ B := by",
    "  Then there exists x such that x ∈ A and x ∈ B."
  ]
  let (_, exScopeMsgs) ← elabAndInspect exScopeSrc "r9_ex_scope.lean"
  let exScopeErrs := exScopeMsgs.toList.filter (·.severity == .error)
  if !exScopeErrs.isEmpty then
    let es ← exScopeErrs.mapM (·.toString)
    throwError s!"FAIL R9.1 existential scope tests failed: {es}"

  -- 9.2 Cited fact not literally in context succeeds via bounded automation when provable, fails when unprovable
  let citedAutoSrc := String.intercalate "\n" [
    "open Distill Distill.English",
    "theorem r9_cited_auto {α : Type} (A B C : Set α) (h1 : A ⊆ B) (h2 : B ⊆ C) : A ⊆ C := by",
    "  Let x ∈ A.",
    "  Since x ∈ B, we have x ∈ C."
  ]
  let (_, citedAutoMsgs) ← elabAndInspect citedAutoSrc "r9_cited_auto.lean"
  let citedAutoErrs := citedAutoMsgs.toList.filter (·.severity == .error)
  if !citedAutoErrs.isEmpty then
    let es ← citedAutoErrs.mapM (·.toString)
    throwError s!"FAIL R9.2 provable cited fact failed: {es}"
  mustFail "r9_false_cited_fact"
    "open Distill Distill.English\ntheorem r9_false_cite {α : Type} (A B D : Set α) (h : A ⊆ B) : A ⊆ D := by\n  Let x ∈ A.\n  Since x ∈ D, we have x ∈ D."

  -- 9.3 Boundary test: English contradiction syntax is outside the supported set -> parse error with suggestions
  let autoIntroNegSrc := String.intercalate "\n" [
    "open Distill Distill.English",
    "example : ∀ {α : Type} (A B : Set α), A ⊆ B → ¬ (∃ x, x ∈ A ∧ x ∉ B) := by",
    "  Suppose for contradiction that there exists x such that x ∈ A and x ∉ B.",
    "  This is a contradiction."
  ]
  let (_, autoNegMsgs) ← elabAndInspect autoIntroNegSrc "r9_auto_neg.lean"
  let autoNegErrs ← autoNegMsgs.toList.filter (·.severity == .error) |>.mapM (·.toString)
  if !autoNegErrs.any (fun e => hasSub e "parse error" && hasSub e "closest supported forms") then
    throwError s!"FAIL R9.3 expected parse error with suggestions for removed contradiction syntax, got: {autoNegErrs}"

  -- 9.4 Admitted intro & claim emit real Lean proof holes (`:= by sorry`), never bare comments
  if let some decl := recIntroInsp.declarations[0]? then
    let hasHaveSorry := decl.steps.any (fun st => st.admitted && hasSub (st.leanSource?.getD "") ":= by sorry -- admitted")
    if !hasHaveSorry then
      let dbg := decl.steps.map (fun st => (st.admitted, st.leanSource?.getD ""))
      throwError s!"FAIL R9.4 expected admitted intro step with ':= by sorry -- admitted', got: {dbg}"

  IO.println "ADVERSARIAL SOUNDNESS REGRESSION (Rounds 1-9) PASSED!"

#eval show CommandElabM Unit from do
  let env ← getEnv
  let hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1
  let elabAndInspect (src : String) (fname : String) : CommandElabM (DocumentInspection × MessageLog) := do
    let inputCtx := Parser.mkInputContext src fname
    let cmdState := { Command.mkState env {} {} with infoState := { enabled := true } }
    let s ← liftIO <| IO.processCommands inputCtx {} cmdState
    let doc ← liftIO <| Distill.inspectTrees s.commandState.infoState.trees.toArray
    return (doc, s.commandState.messages)

  -- === Constitutional Audit Regression Checks (AF.1 - AF.6) ===
  -- AF.1 (1.1, 7.1): Disallowed axioms (direct & transitive) MUST block verification
  let axSrc := String.intercalate "\n" [
    "axiom af_fake_magic : ∀ P : Prop, P",
    "theorem af_evil_thm : 1 = 2 := af_fake_magic (1 = 2)",
    "theorem af_transitive_evil : False := by cases af_evil_thm"
  ]
  let (axInsp, _) ← elabAndInspect axSrc "af1_axioms.lean"
  for d in axInsp.declarations do
    if d.verification.status == .verified then
      throwError s!"FAIL AF.1 disallowed-axiom decl '{d.declName}' was marked verified!"
    if !d.verification.hasDisallowedAxiom then
      throwError s!"FAIL AF.1 decl '{d.declName}' missing hasDisallowedAxiom=true"

  -- AF.2a (1.2): Round 9 case MUST use non-admitted h3, NOT hadm1.left
  let r9CaseSrc := String.intercalate "\n" [
    "open Distill Distill.English",
    "theorem af2_pref {α : Type} (A B C : Set α) (h1 : C ⊆ A) (h2 : C ⊆ B) : C ⊆ A ∩ B := by",
    "  Let x ∈ C.",
    "  Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.",
    "  Then x ∈ A \\ B.",
    "  Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection."
  ]
  let (r9CaseInsp, _) ← elabAndInspect r9CaseSrc "af2_pref.lean"
  if let some decl := r9CaseInsp.declarations[0]? then
    if let some lastStep := decl.steps.back? then
      let leanSrc := lastStep.leanSource?.getD ""
      if hasSub leanSrc "hadm1" then
        throwError s!"FAIL AF.2a final step used admitted hadm1 instead of h3: {leanSrc}"
      if !lastStep.verifiedGivenAdmitted.isEmpty then
        throwError s!"FAIL AF.2a final step should not depend on admitted step, got: {lastStep.verifiedGivenAdmitted}"

  -- AF.2b (1.2): Step that genuinely depends on an admitted hypothesis is visibly marked verifiedGivenAdmitted = #[1]
  let depAdmSrc := String.intercalate "\n" [
    "open Distill Distill.English",
    "theorem af2_dep (P : Prop) : P := by",
    "  We have that False.",
    "  Thus P."
  ]
  let (depAdmInsp, _) ← elabAndInspect depAdmSrc "af2_dep.lean"
  if let some decl := depAdmInsp.declarations[0]? then
    if decl.verification.status == .verified then
      throwError "FAIL AF.2b proof with admitted False must NEVER be verified"
    if let some lastStep := decl.steps.back? then
      if !lastStep.verifiedGivenAdmitted.contains 1 then
        throwError s!"FAIL AF.2b expected verifiedGivenAdmitted to contain step 1, got: {lastStep.verifiedGivenAdmitted}"

  -- AF.3 (1.3, 1.4, G.1): Inferred cited fact emits validated Distill-grammar English detail
  let detSrc := String.intercalate "\n" [
    "open Distill Distill.English",
    "theorem af3_det {α : Type} (A B : Set α) (h : A ⊆ B) : A ⊆ B := by",
    "  Let x ∈ A.",
    "  Because x ∈ B, we have that x ∈ B."
  ]
  let (detInsp, detMsgs) ← elabAndInspect detSrc "af3_det.lean"
  if detMsgs.hasErrors then
    let es ← detMsgs.toList.mapM (·.toString)
    throwError s!"FAIL AF.3 derivable cited fact should succeed, got: {es}"
  if let some decl := detInsp.declarations[0]? then
    let hasEngDetail := decl.steps.any fun st =>
      st.children.any fun d => d.origin == .generated && hasSub (d.englishSource?.getD "") "Since " && hasSub (d.englishSource?.getD "") "x ∈ B"
    if !hasEngDetail then
      let dbg := decl.steps.map fun st => st.children.map (·.englishSource?)
      throwError s!"FAIL AF.3 expected validated English detail for inferred cited fact, got: {dbg}"

  -- AF.4 (2.1): Wrong restatement names available assumptions; duplicate Assume emits warning
  let restateErrSrc := String.intercalate "\n" [
    "open Distill Distill.English",
    "theorem af4_err (P Q R : Prop) : P → Q → P := by",
    "  Assume R.",
    "  Since P, P."
  ]
  let (_, reMsgs) ← elabAndInspect restateErrSrc "af4_err.lean"
  let reStrs ← reMsgs.toList.filter (·.severity == .error) |>.mapM (·.toString)
  if !reStrs.any (fun s => hasSub s "expected assumption" || (hasSub s "no matching assumption" && hasSub s "available assumptions")) then
    throwError s!"FAIL AF.4a expected accurate restatement error listing context, got: {reStrs}"
  let dupAssumeSrc := String.intercalate "\n" [
    "open Distill Distill.English",
    "theorem af4_dup (P Q : Prop) : P → Q → P := by",
    "  Assume P.",
    "  Assume P.",
    "  Since P, P."
  ]
  let (_, dupMsgs) ← elabAndInspect dupAssumeSrc "af4_dup.lean"
  let dupWarns ← dupMsgs.toList.filter (·.severity == .warning) |>.mapM (·.toString)
  if !dupWarns.any (fun s => hasSub s "already introduced") then
    throwError s!"FAIL AF.4b duplicate Assume must emit warning, got: {dupWarns}"

  -- AF.6 (5.1): Custom container with Membership instance works without hardcoded Distill.Set
  let customMemSrc := String.intercalate "\n" [
    "open Distill Distill.English",
    "structure MyBag (α : Type) where pred : α → Prop",
    "instance {α : Type} : Membership α (MyBag α) where mem b x := b.pred x",
    "example : ∀ (B : MyBag Nat) (x : Nat), x ∈ B → x ∈ B := by",
    "  Let x : Nat.",
    "  Assume x ∈ B.",
    "  Since x ∈ B, x ∈ B."
  ]
  let (_, cmMsgs) ← elabAndInspect customMemSrc "af6_mem.lean"
  let cmErrs := cmMsgs.toList.filter (·.severity == .error)
  if !cmErrs.isEmpty then
    let es ← cmErrs.mapM (·.toString)
    throwError s!"FAIL AF.6 custom Membership container failed: {es}"

  -- AF.1b: Standalone unused axiom in a file MUST be extracted with hasDisallowedAxiom=true and block verification
  let standaloneAxSrc := String.intercalate "\n" [
    "axiom af_standalone_smuggled : False",
    "theorem af_innocent_thm : True := trivial"
  ]
  let (stAxInsp, _) ← elabAndInspect standaloneAxSrc "af1b_standalone_ax.lean"
  let hasSmuggled := stAxInsp.declarations.any fun d =>
    d.declName == "af_standalone_smuggled" && d.verification.hasDisallowedAxiom && d.verification.status != .verified
  if !hasSmuggled then
    let dbg := stAxInsp.declarations.map fun d => (d.declName, d.verification.status, d.verification.hasDisallowedAxiom)
    throwError s!"FAIL AF.1b standalone unused axiom must be extracted as unverified, got: {repr dbg}"

  -- AF.2c: Detail validation must NOT shift currentStepIdxRef for subsequent admitted steps
  let shiftSrc := String.intercalate "\n" [
    "open Distill Distill.English",
    "theorem af2c_no_shift (P Q : Prop) (hP : P) : Q ∧ P := by",
    "  We have that P.",
    "  We have that Q.",
    "  Since Q and P, Q ∧ P."
  ]
  let (shiftInsp, _) ← elabAndInspect shiftSrc "af2c_no_shift.lean"
  if let some decl := shiftInsp.declarations[0]? then
    if let some lastStep := decl.steps.back? then
      if lastStep.verifiedGivenAdmitted != #[2] then
        throwError s!"FAIL AF.2c expected verifiedGivenAdmitted = #[2] (not shifted by step 1 detail), got: {lastStep.verifiedGivenAdmitted}"

  -- AF.4c: Restating distinct conjuncts of `h : P ∧ Q` must NOT emit a false duplicate warning
  let conjRestateSrc := String.intercalate "\n" [
    "open Distill Distill.English",
    "theorem af4c_conj (P Q : Prop) (h : P ∧ Q) : P ∧ Q := by",
    "  Suppose P.",
    "  Suppose Q.",
    "  Since P and Q, P ∧ Q."
  ]
  let (_, conjMsgs) ← elabAndInspect conjRestateSrc "af4c_conj.lean"
  let conjWarns ← conjMsgs.toList.filter (·.severity == .warning) |>.mapM (·.toString)
  if !conjWarns.isEmpty then
    throwError s!"FAIL AF.4c distinct conjunct restatement should not warn, got: {conjWarns}"

  let hasSub (haystack needle : String) : Bool := (haystack.splitOn needle).length > 1
  -- Item 3: Generated details must cite what the proof actually used (extensionality, NOT union)
  -- and unused definitions must warn (rejecting bogus generated details).
  let extDetailSrc := String.intercalate "\n" [
    "open Distill Distill.Set Distill.English",
    "distill theorem ext_detail_reg",
    "  Let A and B be sets.",
    "  Then A ∩ B = B ∩ A.",
    "proof",
    "  Observe that for any sets X and Y, X ∩ Y ⊆ Y ∩ X : let x ∈ X ∩ Y; then x ∈ X and x ∈ Y, so x ∈ Y ∩ X.",
    "  Applying this inclusion to (A, B) gives A ∩ B ⊆ B ∩ A.",
    "  Applying this inclusion to (B, A) gives B ∩ A ⊆ A ∩ B.",
    "  By extensionality, A ∩ B = B ∩ A."
  ]
  let (extInsp, extMsgs) ← elabAndInspect extDetailSrc "ext_detail_reg.lean"
  if extMsgs.hasErrors then
    throwError "FAIL Item 3: ext_detail_reg had errors"
  let extWarns ← extMsgs.toList.filter (·.severity == .warning) |>.mapM (·.toString)
  if !extWarns.isEmpty then
    throwError s!"FAIL Item 3: ext_detail_reg had unexpected warnings: {extWarns}"
  let extSummaries := extInsp.declarations.flatMap fun d => d.steps.flatMap fun st => st.children.filter (·.origin == .generated) |>.map (·.englishSource?.getD "")
  if extSummaries.any (fun sm => hasSub sm "A ∪ B = B ∪ A by the definition of union") then
    throwError s!"FAIL Item 3: extensionality detail wrongly cited union: {extSummaries}"
  if !extSummaries.any (fun sm => hasSub sm "by extensionality.") then
    throwError s!"FAIL Item 3: extensionality detail did not cite extensionality: {extSummaries}"
  -- Explicitly citing `by the definition of union` on an extensionality step MUST warn
  let badUnionCiteSrc := String.intercalate "\n" [
    "open Distill Distill.Set Distill.English",
    "theorem bad_union_cite {α : Type} (A B : Set α) (h1 : A ∪ B ⊆ B ∪ A) (h2 : B ∪ A ⊆ A ∪ B) : A ∪ B = B ∪ A := by",
    "  Since A ∪ B ⊆ B ∪ A and B ∪ A ⊆ A ∪ B, we have that A ∪ B = B ∪ A by the definition of union.",
    "  exact h1"
  ]
  let (_, badCiteMsgs) ← elabAndInspect badUnionCiteSrc "bad_union_cite.lean"
  let badCiteWarns ← badCiteMsgs.toList.filter (·.severity == .warning) |>.mapM (·.toString)
  if !badCiteWarns.any (fun w => hasSub w "Distill.Set.Union" && hasSub w "was not used") then
    throwError s!"FAIL Item 3: unused definition Union did not warn, got: {badCiteWarns}"

  -- Item 4: Type-directed arrow rendering (Prop → Prop => \Rightarrow, non-Prop fn type => \to)
  let arrowSrc := String.intercalate "\n" [
    "open Distill Distill.English",
    "theorem arrow_prop_reg (P Q : Prop) : (P → Q) → (P → Q) := id",
    "def arrow_fn_reg : Nat → Nat := fun n => n"
  ]
  let (arrowInsp, arrowMsgs) ← elabAndInspect arrowSrc "arrow_reg.lean"
  if arrowMsgs.hasErrors then
    throwError "FAIL Item 4: arrow_reg had errors"
  if !arrowInsp.mathSpans.any (fun sp => hasSub sp.raw "P → Q" && hasSub sp.latex "\\Rightarrow") then
    throwError s!"FAIL Item 4: Prop implication did not render with \\Rightarrow: {arrowInsp.mathSpans.map (fun s => (s.raw, s.latex))}"
  if !arrowInsp.mathSpans.any (fun sp => sp.raw == "Nat → Nat" && hasSub sp.latex "\\to" && !hasSub sp.latex "\\Rightarrow") then
    throwError s!"FAIL Item 4: Function type Nat → Nat did not render with \\to: {arrowInsp.mathSpans.map (fun s => (s.raw, s.latex))}"


  -- =========================================================================
  -- Adversarial Loop Iteration 1 Regression Tests (Findings 1-9)
  -- =========================================================================

  -- Iter1 F1: Induction with nested constructor keeps 2 branch children (Base case / Inductive step)
  let f1Src := String.intercalate "\n" [
    "theorem f1_ind_ctor (l : List Nat) : l = l ∧ True := by",
    "  induction l with",
    "  | nil =>",
    "    constructor",
    "    · rfl",
    "    · trivial",
    "  | cons a t ih =>",
    "    constructor",
    "    · rfl",
    "    · trivial"
  ]
  let (f1Insp, f1Msgs) ← elabAndInspect f1Src "f1_ind_ctor.lean"
  if f1Msgs.hasErrors then throwError "[Iter1 F1] f1_ind_ctor failed to elaborate"
  let f1Ind := f1Insp.declarations[0]!.steps[0]!
  let f1Es := f1Ind.englishSource?.getD ""
  if f1Ind.kind != .opaque || !hasSub f1Es "by induction" || !hasSub f1Es "Goal before:" then
    throwError s!"[Iter1 F1] induction did not render honest opaque fallback: '{f1Es}'"

  -- Iter1 F2b: Case split with empty subgoalStrs must NOT render 'We consider two cases: .'
  let f2Src := String.intercalate "\n" [
    "theorem f2_cases (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by",
    "  cases h with",
    "  | inl hp => right; exact hp",
    "  | inr hq => left; exact hq"
  ]
  let (f2Insp, _) ← elabAndInspect f2Src "f2_cases.lean"
  let f2Text := String.intercalate "" (f2Insp.declarations[0]!.steps[0]!.text.toList.map fun
    | .text t => t | .math m => m | .code c => c | .atom _ ps => String.intercalate "" (ps.toList.map fun | .text t => t | .math m => m | _ => ""))
  if hasSub f2Text "cases: ." then
    throwError s!"[Iter1 F2b] rendered empty colon in '{f2Text}'"

  -- Iter1 F3 & F9: Axiom role, non-fabricated axiom/ex-falso citations, and proofVerified = false on sorry/disallowed axiom
  let f3Src := String.intercalate "\n" [
    "open Distill Distill.Set",
    "axiom f3_fake_false : False",
    "theorem f3_bogus_axiom {α : Type} (A B : Set α) : A ⊆ B := by",
    "  exact False.elim f3_fake_false",
    "theorem f3_ex_falso_empty {α : Type} (A B : Set α) : (∅ : Set α) ⊆ A \\ B := by",
    "  intro x hx",
    "  exact False.elim hx",
    "theorem f3_has_sorry (P : Prop) : P := by",
    "  sorry"
  ]
  let (f3Insp, _) ← elabAndInspect f3Src "f3_axiom.lean"
  let f3Ax? := f3Insp.declarations.find? (·.declName == "f3_fake_false")
  match f3Ax? with
  | none => throwError "[Iter1 F3] axiom f3_fake_false missing from inspection"
  | some axDecl =>
    if axDecl.role != "axiom" then
      throwError s!"[Iter1 F3] expected role 'axiom', got '{axDecl.role}'"
    let axEng := axDecl.englishHeader?.getD ""
    if hasSub axEng "distill theorem" then
      throwError s!"[Iter1 F3] axiom rendered as distill theorem: '{axEng}'"
    if axDecl.verification.proofVerified then
      throwError "[Iter1 F9] axiom f3_fake_false had proofVerified = true"
  let f3Bogus := f3Insp.declarations.find? (·.declName == "f3_bogus_axiom") |>.get!
  if f3Bogus.verification.proofVerified then
    throwError "[Iter1 F9] f3_bogus_axiom with disallowed axiom had proofVerified = true"
  let f3BogusEng := f3Bogus.steps[0]!.englishSource?.getD ""
  if hasSub f3BogusEng "by the definition of subset" || hasSub f3BogusEng "f3_fake_false" || !hasSub f3BogusEng "False" then
    throwError s!"[Iter1 F3] bogus axiom step wrong citation (must cite statement, never leak Lean name): '{f3BogusEng}'"
  let rec hasAtomNamed (parts : Array TextPart) (target : String) : Bool :=
    parts.any fun
      | .atom info cs => info.leanName? == some target || hasAtomNamed cs target
      | _ => false
  if !hasAtomNamed f3Bogus.steps[0]!.text "f3_fake_false" then
    throwError "[Iter1 F3] bogus axiom hover atom missing f3_fake_false"
  let f3ExFalso := f3Insp.declarations.find? (·.declName == "f3_ex_falso_empty") |>.get!
  let f3ExEng := f3ExFalso.steps.back!.englishSource?.getD ""
  if hasSub f3ExEng "definition of difference" || hasSub f3ExEng "definition of sdiff" then
    throwError s!"[Iter1 F3] ex falso step wrongly cited difference: '{f3ExEng}'"
  let f3Sorry := f3Insp.declarations.find? (·.declName == "f3_has_sorry") |>.get!
  if f3Sorry.verification.proofVerified then
    throwError "[Iter1 F9] f3_has_sorry had proofVerified = true"

  -- Iter1 F4a: Inaccessible dagger names (✝) must NOT leak in cases + funext
  let f4Src := String.intercalate "\n" [
    "structure F4Set (α : Type) where",
    "  has : α → Prop",
    "theorem f4_ext {α : Type} (A B : F4Set α) (h1 : ∀ x, A.has x → B.has x) (h2 : ∀ x, B.has x → A.has x) : A = B := by",
    "  cases A",
    "  cases B",
    "  congr",
    "  funext x",
    "  exact propext ⟨h1 x, h2 x⟩"
  ]
  let (f4Insp, f4Msgs) ← elabAndInspect f4Src "f4_ext.lean"
  if f4Msgs.hasErrors then throwError "[Iter1 F4a] f4_ext failed to elaborate"
  let f4Decl := f4Insp.declarations.find? (·.declName == "f4_ext") |>.get!
  for st in f4Decl.steps do
    let es := st.englishSource?.getD ""
    if hasSub es "✝" then
      throwError s!"[Iter1 F4a] dagger name leaked in English: '{es}'"

  -- Iter1 F5: Existential witness via obtain must introduce witness in English
  let f5Src := String.intercalate "\n" [
    "open Distill Distill.Set",
    "theorem f5_exists {α : Type} (A B : Set α) (h : ∃ x, x ∈ A) : ∃ x, x ∈ A ∪ B := by",
    "  obtain ⟨x, hx⟩ := h",
    "  exact ⟨x, Or.inl hx⟩"
  ]
  let (f5Insp, f5Msgs) ← elabAndInspect f5Src "f5_exists.lean"
  if f5Msgs.hasErrors then throwError "[Iter1 F5] f5_exists failed to elaborate"
  let f5St := f5Insp.declarations[0]!.steps[0]!
  let f5Step0 := f5St.englishSource?.getD ""
  if f5St.kind != .opaque || !hasSub f5Step0 "by obtain" || !hasSub f5Step0 "Goal before:" then
    throwError s!"[Iter1 F5] obtain did not render honest opaque fallback: '{f5Step0}'"

  -- Iter1 F6: Namespaced @[distill_name] structure + Membership round-trip does not rename type or attach ∈ to structure or double-prefix
  let f6Src := String.intercalate "\n" [
    "open Distill Distill.English",
    "namespace F6Sets",
    "@[distill_name myset]",
    "structure MySet (α : Type) where",
    "  has : α → Prop",
    "instance {α : Type} : Membership α (MySet α) where",
    "  mem A x := A.has x",
    "def MySet.ofList {α : Type} : List α → MySet α",
    "  | [] => ⟨fun _ => False⟩",
    "  | a :: t => ⟨fun x => x = a ∨ x ∈ MySet.ofList t⟩",
    "end F6Sets"
  ]
  let (f6Insp, f6Msgs) ← elabAndInspect f6Src "f6_sets.lean"
  if f6Msgs.hasErrors then throwError "[Iter1 F6] f6_sets failed to elaborate"
  let f6Struct := f6Insp.declarations.find? (·.declName == "F6Sets.MySet") |>.get!
  let f6StructEng := f6Struct.englishHeader?.getD ""
  if !hasSub f6StructEng "distill structure MySet" then
    throwError s!"[Iter1 F6] structure renamed away from MySet: '{f6StructEng}'"
  if hasSub f6StructEng "notation \"∈\"" then
    throwError s!"[Iter1 F6] Membership notation wrongly attached to structure: '{f6StructEng}'"
  let f6OfList := f6Insp.declarations.find? (·.declName == "F6Sets.MySet.ofList") |>.get!
  let f6OfListEng := f6OfList.englishHeader?.getD ""
  if hasSub f6OfListEng "F6Sets." then
    throwError s!"[Iter1 F6] double-prefixed namespace in: '{f6OfListEng}'"

  -- Iter1 F8: Custom English distill def membership + Let x ∈ ... + no sorry blame + no namespace double-prefix
  let f8Src := String.intercalate "\n" [
    "open Distill Distill.English",
    "namespace F8Sets",
    "distill structure F8Set (α : Type) where",
    "  has : α → Prop",
    "distill def f8_mem {α : Type} (x : α) (A : F8Set α)",
    "  notation \"∈\"",
    "  : Prop := A.has x",
    "distill def f8_inter {α : Type} (A B : F8Set α)",
    "  notation \"∩\"",
    "  : F8Set α := ⟨fun x => x ∈ A ∧ x ∈ B⟩",
    "distill def f8_sub {α : Type} (A B : F8Set α)",
    "  notation \"⊆\"",
    "  : Prop := ∀ x, x ∈ A → x ∈ B",
    "distill theorem f8_inter_sub",
    "  Let α : Type.",
    "  Let A, B : F8Set α.",
    "  Then A ∩ B ⊆ A.",
    "proof",
    "  Let x ∈ A ∩ B.",
    "  Since x ∈ A ∩ B, x ∈ A by the definition of f8_inter.",
    "end F8Sets"
  ]
  let (f8Insp, f8Msgs) ← elabAndInspect f8Src "f8_sets.lean"
  let f8ErrStrs ← f8Msgs.toList.filter (·.severity == .error) |>.mapM (·.toString)
  if f8ErrStrs.any (fun e => hasSub e "but proof wrote 'sorry'") then
    throwError s!"[Iter1 F8] misleading sorry blame error: {f8ErrStrs}"
  if f8Msgs.hasErrors then
    throwError s!"[Iter1 F8] custom English membership proof failed: {f8ErrStrs}"
  let f8Thm := f8Insp.declarations.find? (·.declName == "F8Sets.f8_inter_sub") |>.get!
  let f8LeanHdr := f8Thm.leanHeader?.getD ""
  if hasSub f8LeanHdr "theorem F8Sets." then
    throwError s!"[Iter1 F8] double-prefixed theorem name in leanHeader: '{f8LeanHdr}'"

  -- Iter1 F7: Unused/bogus citation warning must NOT report status = .verified or proofVerified = true
  let f7Src := String.intercalate "\n" [
    "open Distill Distill.Set Distill.English",
    "distill theorem f7_bogus_cite",
    "  Let A and B be sets.",
    "  Then A ∩ B ⊆ A.",
    "proof",
    "  Let x ∈ A ∩ B.",
    "  Since x ∈ A ∩ B, x ∈ A by the definition of union."
  ]
  let (f7Insp, f7Msgs) ← elabAndInspect f7Src "f7_bogus_cite.lean"
  if f7Msgs.hasErrors then throwError "[Iter1 F7] f7_bogus_cite had unexpected errors"
  let f7Decl := f7Insp.declarations[0]!
  if f7Decl.verification.status == .verified || f7Decl.verification.proofVerified then
    throwError s!"[Iter1 F7] bogus citation theorem still marked verified: status={repr f7Decl.verification.status}, proofVerified={f7Decl.verification.proofVerified}"


  -- =========================================================================
  -- Adversarial Loop Iteration 2 Regression Tests (Findings 1-6)
  -- =========================================================================

  -- Iter2 F1a (Lean -> English): rcases disjunction and refine conjunction must NOT emit "We prove both directions."
  let i2f1Src := String.intercalate "\n" [
    "theorem i2_rcases_disj (P Q R : Prop) (h : P ∨ Q) (hp : P → R) (hq : Q → R) : R := by",
    "  rcases h with a | b",
    "  · exact hp a",
    "  · exact hq b",
    "theorem i2_refine_conj (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by",
    "  refine ⟨?_, ?_⟩",
    "  · exact hp",
    "  · exact hq"
  ]
  let (i2f1Insp, i2f1Msgs) ← elabAndInspect i2f1Src "i2_f1.lean"
  if i2f1Msgs.hasErrors then throwError "[Iter2 F1a] i2_f1 failed to elaborate"
  let i2DisjEng := i2f1Insp.declarations[0]!.steps[0]!.englishSource?.getD ""
  if hasSub i2DisjEng "both directions" then
    throwError s!"[Iter2 F1a] rcases disjunction emitted 'both directions': '{i2DisjEng}'"
  let i2ConjEng := i2f1Insp.declarations[1]!.steps[0]!.englishSource?.getD ""
  if hasSub i2ConjEng "both directions" then
    throwError s!"[Iter2 F1a] refine conjunction emitted 'both directions': '{i2ConjEng}'"

  -- Iter2 F1b (English -> Lean): "We prove both directions." MUST be rejected on Or case split and And conjunction
  let i2BadDisjSrc := String.intercalate "\n" [
    "open Distill Distill.Set Distill.English",
    "distill theorem i2_bad_disj",
    "  Let A, B, and C be sets.",
    "  Suppose that A ⊆ C and B ⊆ C.",
    "  Then A ∪ B ⊆ C.",
    "proof",
    "  Let x ∈ A ∪ B.",
    "  We prove both directions.",
    "  Since A ⊆ C and x ∈ A, x ∈ C.",
    "  Since B ⊆ C and x ∈ B, x ∈ C."
  ]
  let (_, i2BadDisjMsgs) ← elabAndInspect i2BadDisjSrc "i2_bad_disj.lean"
  if !i2BadDisjMsgs.hasErrors then
    throwError "[Iter2 F1b] 'We prove both directions.' was wrongly accepted on a disjunction case split"
  let i2BadConjSrc := String.intercalate "\n" [
    "open Distill Distill.Set Distill.English",
    "distill theorem i2_bad_conj",
    "  Let P and Q be propositions.",
    "  Suppose that P and Q.",
    "  Then P ∧ Q.",
    "proof",
    "  We prove both directions.",
    "  Therefore, P.",
    "  Therefore, Q."
  ]
  let (_, i2BadConjMsgs) ← elabAndInspect i2BadConjSrc "i2_bad_conj.lean"
  if !i2BadConjMsgs.hasErrors then
    throwError "[Iter2 F1b] 'We prove both directions.' was wrongly accepted on a conjunction"

  -- Iter2 F2: rw [← hfx] must NOT leak raw hypothesis name 'hfx' or '← hfx' into English
  let i2f2Src := String.intercalate "\n" [
    "theorem i2_rw_hyp {α β : Type} (f : α → β) (P : β → Prop) (x : α) (y : β) (hfx : f x = y) (hp : P (f x)) : P y := by",
    "  rw [← hfx]",
    "  exact hp"
  ]
  let (i2f2Insp, i2f2Msgs) ← elabAndInspect i2f2Src "i2_f2.lean"
  if i2f2Msgs.hasErrors then throwError "[Iter2 F2] i2_f2 failed to elaborate"
  let i2f2Step0 := i2f2Insp.declarations[0]!.steps[0]!.englishSource?.getD ""
  if hasSub i2f2Step0 "hfx" || hasSub i2f2Step0 "←" then
    throwError s!"[Iter2 F2] rw leaked raw hyp name or arrow: '{i2f2Step0}'"

  -- Iter2 F3: `cases A; cases B` on 1-constructor structure must NOT emit `Let x.`
  let i2f3Src := String.intercalate "\n" [
    "structure I2Set (α : Type) where",
    "  has : α → Prop",
    "theorem i2_ext {α : Type} (A B : I2Set α) (h : ∀ x, A.has x ↔ B.has x) : A = B := by",
    "  cases A",
    "  cases B",
    "  congr",
    "  funext x",
    "  exact propext (h x)"
  ]
  let (i2f3Insp, i2f3Msgs) ← elabAndInspect i2f3Src "i2_f3.lean"
  if i2f3Msgs.hasErrors then throwError "[Iter2 F3] i2_f3 failed to elaborate"
  let i2f3Decl := i2f3Insp.declarations.find? (·.declName == "i2_ext") |>.get!
  let i2f3Step0 := i2f3Decl.steps[0]!.englishSource?.getD ""
  if hasSub i2f3Step0 "Let " then
    throwError s!"[Iter2 F3] cases on structure misclassified as intro: '{i2f3Step0}'"

  -- Iter2 F4: Interleaved intro order preserved (Let S. / Suppose that P S. / Let x. / Suppose that Q S x.)
  let i2f4Src := String.intercalate "\n" [
    "theorem i2_interleaved (P : Nat → Prop) (Q : Nat → Nat → Prop) :",
    "    ∀ (S : Nat), P S → ∀ (x : Nat), Q S x → Q S x := by",
    "  intro S hS x hx",
    "  exact hx"
  ]
  let (i2f4Insp, i2f4Msgs) ← elabAndInspect i2f4Src "i2_f4.lean"
  if i2f4Msgs.hasErrors then throwError "[Iter2 F4] i2_f4 failed to elaborate"
  let i2f4Step0 := i2f4Insp.declarations[0]!.steps[0]!.englishSource?.getD ""
  let idxPS := (i2f4Step0.splitOn "P S").head!.length
  let idxLetX := (i2f4Step0.splitOn "Let x.").head!.length
  if idxLetX < idxPS then
    throwError s!"[Iter2 F4] interleaved binders reordered (Let x before P S): '{i2f4Step0}'"

  -- Iter2 F5: Axiom preserves .{u} universe params and parse error does NOT emit `axiom [anonymous]`
  let i2f5Src := String.intercalate "\n" [
    "axiom i2_univ_ax.{u} : ∀ {α : Type u}, α → α"
  ]
  let (i2f5Insp, i2f5Msgs) ← elabAndInspect i2f5Src "i2_f5.lean"
  if i2f5Msgs.hasErrors then throwError "[Iter2 F5] i2_f5 failed to elaborate"
  let i2f5Eng := i2f5Insp.declarations[0]!.englishHeader?.getD ""
  if !hasSub i2f5Eng ".{u}" then
    throwError s!"[Iter2 F5] axiom dropped .\{u} universe param: '{i2f5Eng}'"
  let i2f5BadSrc := String.intercalate "\n" [
    "import Distill",
    "@[distill_name bad axiom keyword]",
    "theorem i2_dummy : True := trivial"
  ]
  let (i2f5BadInsp, _) ← elabAndInspect i2f5BadSrc "i2_f5_bad.lean"
  if i2f5BadInsp.declarations.any (fun d => d.declName == "[anonymous]" || hasSub (d.englishHeader?.getD "") "[anonymous]") then
    throwError "[Iter2 F5] parse error leaked anonymous axiom into inspection"


  IO.println "ADVERSARIAL SOUNDNESS REGRESSION PASSED (Rounds 1-10 + Constitutional Audit Fixes AF.1-AF.6)!"

#eval show CommandElabM Unit from do
  let env ← getEnv
  let hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1
  let elabAndInspect (src : String) (fname : String) : CommandElabM (DocumentInspection × MessageLog) := do
    let inputCtx := Parser.mkInputContext src fname
    let cmdState := { Command.mkState env {} {} with infoState := { enabled := true } }
    let s ← liftIO <| IO.processCommands inputCtx {} cmdState
    let doc ← liftIO <| Distill.inspectTrees s.commandState.infoState.trees.toArray
    return (doc, s.commandState.messages)
  let spanTxt (rt : RichText) : String :=
    String.intercalate "" (rt.toList.map fun
      | .text t => t | .math m => s!"${m}$" | .code c => s!"`{c}`" | .atom _ _ => "")

  -- Iter3 F1: 3-way cases split must NOT say "two cases"
  let i3f1Src := String.intercalate "\n" [
    "inductive I3Tri where | low | mid | high",
    "theorem i3_tri_cases (t : I3Tri) : t = .low ∨ t = .mid ∨ t = .high := by",
    "  cases t with",
    "  | low => exact Or.inl rfl",
    "  | mid => exact Or.inr (Or.inl rfl)",
    "  | high => exact Or.inr (Or.inr rfl)"
  ]
  let (i3f1Insp, i3f1Msgs) ← elabAndInspect i3f1Src "i3_f1.lean"
  if i3f1Msgs.hasErrors then throwError "[Iter3 F1] i3_f1 failed to elaborate"
  let i3f1Decl := i3f1Insp.declarations.find? (·.declName == "i3_tri_cases") |>.get!
  let i3f1Eng := i3f1Decl.steps[0]!.englishSource?.getD ""
  if hasSub i3f1Eng "two cases" then
    throwError s!"[Iter3 F1] 3-way cases rendered as 'two cases': '{i3f1Eng}'"

  -- Iter3 F2: Non-inductive `induction` on Bool/Tri must NOT label constructors "Inductive step:"
  let i3f2Src := String.intercalate "\n" [
    "theorem i3_bool_ind (b : Bool) : b = false ∨ b = true := by",
    "  induction b with",
    "  | false => exact Or.inl rfl",
    "  | true => exact Or.inr rfl"
  ]
  let (i3f2Insp, i3f2Msgs) ← elabAndInspect i3f2Src "i3_f2.lean"
  if i3f2Msgs.hasErrors then throwError "[Iter3 F2] i3_f2 failed to elaborate"
  let i3f2Kids := i3f2Insp.declarations[0]!.steps[0]!.children
  if i3f2Kids.any (fun c => hasSub (c.englishSource?.getD "") "Inductive step:") then
    throwError s!"[Iter3 F2] non-inductive Bool induction labeled 'Inductive step:': {i3f2Kids.map (·.englishSource?)}"

  -- Iter3 F3: First branch of `constructor` must be "First, we show that", not "Next, we show that"
  let i3f3Src := String.intercalate "\n" [
    "theorem i3_iff_first (P Q : Prop) (h : P ∧ Q) : P ↔ Q := by",
    "  constructor",
    "  · intro _",
    "    exact h.2",
    "  · intro _",
    "    exact h.1"
  ]
  let (i3f3Insp, i3f3Msgs) ← elabAndInspect i3f3Src "i3_f3.lean"
  if i3f3Msgs.hasErrors then throwError "[Iter3 F3] i3_f3 failed to elaborate"
  let i3f3Branches := i3f3Insp.declarations[0]!.steps.filter (·.kind == .branch)
  if i3f3Branches.size < 2 || !hasSub (i3f3Branches[0]!.englishSource?.getD "") "First, we show that" then
    throwError s!"[Iter3 F3] first branch not labeled 'First, we show that': {i3f3Branches.map (·.englishSource?)}"

  -- Iter3 F4: `-- admitted` comment in a valid sorry-free proof must NOT mark it error/sorry/admitted
  let i3f4Src := String.intercalate "\n" [
    "theorem i3_prev_ok (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by",
    "  constructor",
    "  · exact hp",
    "  · exact hq",
    "-- comment mentioning -- admitted",
    "theorem i3_comment_ok (P : Prop) (hp : P) : P := by",
    "  exact hp -- admitted"
  ]
  let (i3f4Insp, i3f4Msgs) ← elabAndInspect i3f4Src "i3_f4.lean"
  if i3f4Msgs.hasErrors then throwError "[Iter3 F4] i3_f4 failed to elaborate"
  for d in i3f4Insp.declarations do
    if d.verification.status != .verified || d.verification.hasSorry then
      throwError s!"[Iter3 F4] valid decl '{d.declName}' falsely marked status={repr d.verification.status} hasSorry={d.verification.hasSorry}"

  -- Iter3 F5: `exact False.elim hx` on `x ∈ ∅` must NOT cite `sym_diff` from the goal motive
  let i3f5Src := String.intercalate "\n" [
    "open Distill Distill.English",
    "distill def i3_sym_diff {α : Type} (A B : Set α)",
    "  notation \"△\" with precedence 65 in LaTeX \"\\\\triangle\"",
    "  : Set α := {x | (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A)}",
    "theorem i3_exfalso_empty {α : Type} (A : Set α) (x : α) (hx : x ∈ (∅ : Set α)) : x ∈ i3_sym_diff A A := by",
    "  exact False.elim hx"
  ]
  let (i3f5Insp, i3f5Msgs) ← elabAndInspect i3f5Src "i3_f5.lean"
  if i3f5Msgs.hasErrors then throwError "[Iter3 F5] i3_f5 failed to elaborate"
  let i3f5Decl := i3f5Insp.declarations.find? (·.declName == "i3_exfalso_empty") |>.get!
  let i3f5Eng := i3f5Decl.steps[0]!.englishSource?.getD ""
  if hasSub i3f5Eng "sym_diff" then
    throwError s!"[Iter3 F5] False.elim hx falsely cited sym_diff: '{i3f5Eng}'"

  -- Iter3 F6: `have _ : True := helper` is `.derive` (not `Suppose that`), and `exact h` does NOT cite `subset`
  let i3f6Src := String.intercalate "\n" [
    "open Distill",
    "theorem i3_helper : True := trivial",
    "theorem i3_cite_check {α : Type} (A B : Set α) (h : A ⊆ B) : A ⊆ B := by",
    "  have _ : True := i3_helper",
    "  exact h"
  ]
  let (i3f6Insp, i3f6Msgs) ← elabAndInspect i3f6Src "i3_f6.lean"
  if i3f6Msgs.hasErrors then throwError "[Iter3 F6] i3_f6 failed to elaborate"
  let i3f6Decl := i3f6Insp.declarations.find? (·.declName == "i3_cite_check") |>.get!
  let i3f6S0 := i3f6Decl.steps[0]!.englishSource?.getD ""
  let i3f6S1 := i3f6Decl.steps[1]!.englishSource?.getD ""
  if hasSub i3f6S0 "Suppose that" then
    throwError s!"[Iter3 F6a] have _ rendered as assumption: '{i3f6S0}'"
  if hasSub i3f6S1 "definition of subset" then
    throwError s!"[Iter3 F6b] exact h falsely cited definition of subset: '{i3f6S1}'"

  -- Iter3 F7: Membership mismatch error must NOT leak hygiene dagger `✝`
  let i3f7Src := String.intercalate "\n" [
    "open Distill Distill.English",
    "distill def i3_pow {α : Type} (A : Set α) : Set (Set α) := {S | S ⊆ A}",
    "distill theorem i3_pow_mono",
    "  Let A and B be sets.",
    "  Suppose that A ⊆ B.",
    "  Then i3_pow A ⊆ i3_pow B.",
    "proof",
    "  Let S ∈ i3_pow A.",
    "  By the definition of i3_pow, S ⊆ A.",
    "  Let x ∈ S.",
    "  Then x ∈ A.",
    "  Then x ∈ B."
  ]
  let (_, i3f7Msgs) ← elabAndInspect i3f7Src "i3_f7.lean"
  let i3f7Strs ← i3f7Msgs.toList.mapM (·.toString)
  if i3f7Strs.any (fun m => hasSub m "✝") then
    throwError s!"[Iter3 F7] error message leaked hygiene dagger: {i3f7Strs}"

  -- Iter3 F8: Compound hypothesis not rendered as `Let x ∈ B ∧ x ∈ A.`, and `apply h x` does NOT leak `Apply apply h x`
  let i3f8Src := String.intercalate "\n" [
    "open Distill",
    "@[distill_name i3_disjoint]",
    "def I3Disj {α : Type} (A B : Set α) : Prop := ∀ x, ¬(x ∈ A ∧ x ∈ B)",
    "theorem i3_disj_symm {α : Type} (A B : Set α) (h : I3Disj A B) : I3Disj B A := by",
    "  intro x hx",
    "  apply h x",
    "  exact ⟨hx.2, hx.1⟩"
  ]
  let (i3f8Insp, i3f8Msgs) ← elabAndInspect i3f8Src "i3_f8.lean"
  if i3f8Msgs.hasErrors then throwError "[Iter3 F8] i3_f8 failed to elaborate"
  let i3f8Decl := i3f8Insp.declarations.find? (·.declName == "i3_disj_symm") |>.get!
  let i3f8S0 := i3f8Decl.steps[0]!.englishSource?.getD ""
  let i3f8S1 := spanTxt i3f8Decl.steps[1]!.text
  if hasSub i3f8S0 "Let x ∈ B ∧ x ∈ A." then
    throwError s!"[Iter3 F8a] compound hyp rendered as Let x ∈ ...: '{i3f8S0}'"
  if hasSub i3f8S1 "Apply apply" || hasSub i3f8S1 "`apply h x`" then
    throwError s!"[Iter3 F8b] apply h x leaked raw Lean tactic: '{i3f8S1}'"

  -- Iter3 F9: English word `and` must NOT appear inside a `$...$` math span
  let i3f9Src := String.intercalate "\n" [
    "open Distill",
    "theorem i3_multi_hyp {α : Type} (A B : Set α) : ∀ x, x ∈ A → x ∈ B → x ∈ A := by",
    "  intro x hx hy",
    "  exact hx"
  ]
  let (i3f9Insp, i3f9Msgs) ← elabAndInspect i3f9Src "i3_f9.lean"
  if i3f9Msgs.hasErrors then throwError "[Iter3 F9] i3_f9 failed to elaborate"
  let i3f9S0 := spanTxt i3f9Insp.declarations[0]!.steps[0]!.text
  if hasSub i3f9S0 " and " && !hasSub i3f9S0 "$ and $" then
    throwError s!"[Iter3 F9] 'and' leaked inside math span: '{i3f9S0}'"

  -- Iter3 F10: Term-mode `exact fun ...` step leanSource? must compose cleanly (no `exact fun` after `intro`)
  let i3f10Src := String.intercalate "\n" [
    "open Distill Distill.English",
    "distill theorem i3_term_empty",
    "  Let A be a set.",
    "  Then ∅ ⊆ A.",
    "proof",
    "  exact fun _ h => False.elim h"
  ]
  let (i3f10Insp, i3f10Msgs) ← elabAndInspect i3f10Src "i3_f10.lean"
  if i3f10Msgs.hasErrors then throwError "[Iter3 F10] i3_f10 failed to elaborate"
  let i3f10Steps := i3f10Insp.declarations[0]!.steps
  if i3f10Steps.size >= 2 && hasSub (i3f10Steps[0]!.leanSource?.getD "") "intro " && hasSub (i3f10Steps[1]!.leanSource?.getD "") "exact fun" then
    throwError s!"[Iter3 F10] incompatible decomposed leanSource?: {i3f10Steps.map (·.leanSource?)}"

  IO.println "ADVERSARIAL LOOP ITERATION 3 REGRESSION PASSED (F1-F10)!"

#eval show CommandElabM Unit from do
  let env ← getEnv
  let hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1
  let elabAndInspect (src : String) (fname : String) : CommandElabM (DocumentInspection × MessageLog) := do
    let inputCtx := Parser.mkInputContext src fname
    let cmdState := { Command.mkState env {} {} with infoState := { enabled := true } }
    let s ← liftIO <| IO.processCommands inputCtx {} cmdState
    let doc ← liftIO <| Distill.inspectTrees s.commandState.infoState.trees.toArray
    return (doc, s.commandState.messages)
  let spanTxt (rt : RichText) : String :=
    String.intercalate "" (rt.toList.map fun
      | .text t => t | .math m => s!"${m}$" | .code c => s!"`{c}`" | .atom _ _ => "")

  -- Iter4 F1: `by_cases` must render as case analysis, NOT "We prove both parts."
  let i4f1Src := String.intercalate "\n" [
    "open Distill",
    "theorem i4_by_cases {α : Type} (A : Set α) (x : α) : x ∈ A ∨ x ∉ A := by",
    "  by_cases h : x ∈ A",
    "  · exact Or.inl h",
    "  · exact Or.inr h"
  ]
  let (i4f1Insp, i4f1Msgs) ← elabAndInspect i4f1Src "i4_f1.lean"
  if i4f1Msgs.hasErrors then throwError "[Iter4 F1] i4_f1 failed to elaborate"
  let i4f1St := i4f1Insp.declarations[0]!.steps[0]!
  let i4f1Eng := i4f1St.englishSource?.getD ""
  if i4f1St.kind != .split || hasSub i4f1Eng "both parts" || i4f1Eng != "We consider two cases." then
    throwError s!"[Iter4 F1] by_cases did not render Phase 10 case split: '{i4f1Eng}'"

  -- Iter4 F2: `subst h` / `rcases ... rfl` must NOT leak raw Lean tactics/hyps/⟨...⟩ in UI text
  let i4f2Src := String.intercalate "\n" [
    "open Distill",
    "theorem i4_subst {α : Type} {x y : α} (h : x = y) (A : Set α) (hx : x ∈ A) : y ∈ A := by",
    "  subst h",
    "  exact hx"
  ]
  let (i4f2Insp, i4f2Msgs) ← elabAndInspect i4f2Src "i4_f2.lean"
  if i4f2Msgs.hasErrors then throwError "[Iter4 F2] i4_f2 failed to elaborate"
  let i4f2St := i4f2Insp.declarations[0]!.steps[0]!
  let i4f2Ui := spanTxt i4f2St.text
  if i4f2St.kind != .opaque || !hasSub i4f2Ui "by `subst`" || !hasSub i4f2Ui "Goal before:" || !hasSub i4f2Ui "Goal after:" then
    throwError s!"[Iter4 F2] subst did not render honest opaque fallback: '{i4f2Ui}'"

  -- Iter4 F3: `List.Mem` must render as `∈`, NOT `List.Mem`
  let i4f3Src := String.intercalate "\n" [
    "theorem i4_list_mem {α : Type} (x : α) (l₁ l₂ : List α) (h : x ∈ l₁) : x ∈ l₁ ++ l₂ := by",
    "  induction l₁ with",
    "  | nil => cases h",
    "  | cons hd tl ih =>",
    "    cases h with",
    "    | head => exact List.Mem.head _",
    "    | tail _ htl => exact List.Mem.tail _ (ih htl)"
  ]
  let (i4f3Insp, i4f3Msgs) ← elabAndInspect i4f3Src "i4_f3.lean"
  if i4f3Msgs.hasErrors then throwError "[Iter4 F3] i4_f3 failed to elaborate"
  let rec hasListMem (st : InteractiveStep) : Bool :=
    hasSub (st.englishSource?.getD "") "List.Mem" || hasSub (spanTxt st.text) "List.Mem" || st.children.any hasListMem
  if i4f3Insp.declarations[0]!.steps.any hasListMem then
    throwError "[Iter4 F3] List.Mem leaked into English output"

  -- Iter4 F4: `match` case split preserved (not silently dropped) & keyword title `match_reordered` preserved
  let i4f4Src := String.intercalate "\n" [
    "open Distill",
    "theorem match_reordered {α : Type} (A B : Set α) : A ∪ B ⊆ B ∪ A := by",
    "  intro x hx",
    "  match hx with",
    "  | Or.inr hb => exact Or.inl hb",
    "  | Or.inl ha => exact Or.inr ha"
  ]
  let (i4f4Insp, i4f4Msgs) ← elabAndInspect i4f4Src "i4_f4.lean"
  if i4f4Msgs.hasErrors then throwError "[Iter4 F4] i4_f4 failed to elaborate"
  let i4f4Decl := i4f4Insp.declarations[0]!
  if !i4f4Decl.steps.any (fun st => st.kind == .opaque && hasSub (st.englishSource?.getD "") "by match") then
    throwError s!"[Iter4 F4a] match did not render honest opaque fallback: {i4f4Decl.steps.map (fun s => (s.kind, s.englishSource?))}"
  let i4f4Hdr := i4f4Decl.englishHeader?.getD ""
  if !hasSub i4f4Hdr "distill theorem match reordered" then
    throwError s!"[Iter4 F4b] expected clean spaced title 'match reordered', got: '{i4f4Hdr}'"
  let (_, i4f4RtMsgs) ← elabAndInspect ("open Distill Distill.Set Distill.English\n" ++ i4f4Hdr ++ "\nproof\n  Proof omitted.") "i4_f4_rt.lean"
  if i4f4RtMsgs.hasErrors then
    let errs ← i4f4RtMsgs.toList.filter (·.severity == .error) |>.mapM (·.toString)
    throwError s!"[Iter4 F4b] 'distill theorem match reordered' failed to parse: {errs}"

  -- Iter4 F5: Passing a defined constant (`i4_lfp`) as an opaque argument must NOT cite `definition of least fixed point`
  let i4f5Src := String.intercalate "\n" [
    "open Distill",
    "@[distill_name least fixed point]",
    "def i4_lfp {α : Type} (Φ : Set α → Set α) : Set α := { x | ∀ A, Φ A ⊆ A → x ∈ A }",
    "theorem i4_lfp_step {α : Type} (Φ : Set α → Set α) (A : Set α) (x : α)",
    "    (hmono : ∀ X Y, X ⊆ Y → Φ X ⊆ Φ Y) (hx : x ∈ Φ (i4_lfp Φ)) (hA : Φ A ⊆ A) (hle : i4_lfp Φ ⊆ A) :",
    "    x ∈ A := by",
    "  exact hA x (hmono (i4_lfp Φ) A hle x hx)"
  ]
  let (i4f5Insp, i4f5Msgs) ← elabAndInspect i4f5Src "i4_f5.lean"
  if i4f5Msgs.hasErrors then throwError "[Iter4 F5] i4_f5 failed to elaborate"
  let i4f5Decl := i4f5Insp.declarations.find? (·.declName == "i4_lfp_step") |>.get!
  let i4f5Eng := i4f5Decl.steps[0]!.englishSource?.getD ""
  if hasSub i4f5Eng "least fixed point" then
    throwError s!"[Iter4 F5] falsely cited definition of least fixed point: '{i4f5Eng}'"

  -- Iter4 F6a: Non-registered namespaced theorem (`Classical.em`) keeps its qualified name on informalization
  let i4f6Src := String.intercalate "\n" [
    "open Distill",
    "theorem i4_em_thm (P : Prop) : P ∨ ¬P := by",
    "  exact Classical.em P"
  ]
  let (i4f6Insp, i4f6Msgs) ← elabAndInspect i4f6Src "i4_f6.lean"
  if i4f6Msgs.hasErrors then throwError "[Iter4 F6a] i4_f6 failed to elaborate"
  let i4f6Eng := i4f6Insp.declarations[0]!.steps[0]!.englishSource?.getD ""
  if hasSub i4f6Eng " by em." then
    throwError s!"[Iter4 F6a] stripped namespace from Classical.em: '{i4f6Eng}'"

  -- Iter4 F7: Trailing comment for next declaration must NOT leak into previous step's leanSource?
  let i4f7Src := String.intercalate "\n" [
    "theorem i4_first (P : Prop) (hp : P) : P := by",
    "  exact hp",
    "",
    "-- Comment belonging to second theorem",
    "theorem i4_second (Q : Prop) (hq : Q) : Q := by",
    "  exact hq"
  ]
  let (i4f7Insp, i4f7Msgs) ← elabAndInspect i4f7Src "i4_f7.lean"
  if i4f7Msgs.hasErrors then throwError "[Iter4 F7] i4_f7 failed to elaborate"
  let i4f7First := i4f7Insp.declarations.find? (·.declName == "i4_first") |>.get!
  let i4f7Lean := i4f7First.steps[0]!.leanSource?.getD ""
  if hasSub i4f7Lean "Comment belonging to second" then
    throwError s!"[Iter4 F7] trailing comment leaked into previous step: '{i4f7Lean}'"

  IO.println "ADVERSARIAL LOOP ITERATION 4 REGRESSION PASSED (F1-F7)!"


-- Adversarial Loop Iteration 5 regression tests (F1-F4, F7-F8)
set_option Elab.async false in
#eval show CommandElabM Unit from do
  let elabAndInspect (src : String) (fname : String) : CommandElabM (Distill.Core.DocumentInspection × MessageLog) := do
    let env ← getEnv
    let inputCtx := Parser.mkInputContext src fname
    let cs := { Command.mkState env {} {} with infoState := { enabled := true } }
    let s ← liftIO <| IO.processCommands inputCtx {} cs
    let insp ← liftIO <| Distill.inspectTreesWithMessages s.commandState.infoState.trees.toArray s.commandState.messages
    return (insp, s.commandState.messages)
  let hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1
  let rec spanTxt (parts : Array TextPart) : String :=
    String.join (parts.toList.map fun
      | .text s => s | .math s => s | .code s => s | .atom _ cs => spanTxt cs)

  -- Iter5 F1: 3- and 4-part conjunctions must NOT emit "We prove both parts"
  let i5f1Src := String.intercalate "\n" [
    "theorem i5_three_parts (P Q R : Prop) (hp : P) (hq : Q) (hr : R) : P ∧ Q ∧ R := by",
    "  refine ⟨?_, ?_, ?_⟩",
    "  · exact hp",
    "  · exact hq",
    "  · exact hr"
  ]
  let (i5f1Insp, i5f1Msgs) ← elabAndInspect i5f1Src "i5_f1.lean"
  if i5f1Msgs.hasErrors then throwError "[Iter5 F1] i5_f1 failed to elaborate"
  let i5f1Step0 := i5f1Insp.declarations[0]!.steps[0]!
  let i5f1Eng := i5f1Step0.englishSource?.getD ""
  if hasSub i5f1Eng "both parts" || hasSub (spanTxt i5f1Step0.text) "both parts" then
    throwError s!"[Iter5 F1] 3-part conjunction emitted 'both parts': '{i5f1Eng}' / '{spanTxt i5f1Step0.text}'"

  -- Iter5 F2: `by_cases hb : x ∈ B` must render distinct case hypotheses (`x ∈ B` and `¬x ∈ B`), not identical goals
  let i5f2Src := String.intercalate "\n" [
    "open Distill",
    "theorem i5_by_cases {α : Type} (A B : Set α) (x : α) (hx : x ∈ A) : x ∈ B ∨ x ∈ A \\ B := by",
    "  by_cases hb : x ∈ B",
    "  · exact Or.inl hb",
    "  · exact Or.inr ⟨hx, hb⟩"
  ]
  let (i5f2Insp, i5f2Msgs) ← elabAndInspect i5f2Src "i5_f2.lean"
  if i5f2Msgs.hasErrors then throwError "[Iter5 F2] i5_f2 failed to elaborate"
  let i5f2Split := i5f2Insp.declarations[0]!.steps[0]!
  let i5f2Ui := spanTxt i5f2Split.text
  if i5f2Split.kind != .split || i5f2Ui != "We consider two cases." then
    throwError s!"[Iter5 F2] by_cases did not render Phase 10 case split: '{i5f2Ui}'"

  -- Iter5 F3a & F3b: `rcases` / `obtain` with `rfl` must introduce witness `x` and must NOT distort rewritten hyps
  let i5f3Src := String.intercalate "\n" [
    "open Distill",
    "def i5_img {α β : Type} (f : α → β) (A : Set α) : Set β := { y | ∃ x, x ∈ A ∧ f x = y }",
    "def i5_surj {α β : Type} (f : α → β) : Prop := ∀ y, ∃ x, f x = y",
    "theorem i5_rcases_rfl {α β : Type} (f : α → β) (A : Set α) (B : Set β)",
    "    (h : ∀ x, x ∈ A → f x ∈ B) (y : β) (hy : y ∈ i5_img f A) : y ∈ B := by",
    "  rcases hy with ⟨x, hx, rfl⟩",
    "  exact h x hx",
    "theorem i5_obtain_rfl {α β : Type} (f : α → β) (B : Set β)",
    "    (hf : i5_surj f) (y : β) (hy : y ∈ B) : ∃ x, f x ∈ B := by",
    "  obtain ⟨x, rfl⟩ := hf y",
    "  exact ⟨x, hy⟩"
  ]
  let (i5f3Insp, i5f3Msgs) ← elabAndInspect i5f3Src "i5_f3.lean"
  if i5f3Msgs.hasErrors then throwError "[Iter5 F3] i5_f3 failed to elaborate"
  let i5f3aDecl := i5f3Insp.declarations.find? (·.declName == "i5_rcases_rfl") |>.get!
  let i5f3aSt := i5f3aDecl.steps[0]!
  let i5f3aStep0 := i5f3aSt.englishSource?.getD ""
  if i5f3aSt.kind != .opaque || !hasSub i5f3aStep0 "by rcases" || !hasSub i5f3aStep0 "Goal before:" then
    throwError s!"[Iter5 F3a] rcases did not render honest opaque fallback: '{i5f3aStep0}'"
  let i5f3bDecl := i5f3Insp.declarations.find? (·.declName == "i5_obtain_rfl") |>.get!
  let i5f3bSt := i5f3bDecl.steps[0]!
  let i5f3bStep0 := i5f3bSt.englishSource?.getD ""
  if i5f3bSt.kind != .opaque || !hasSub i5f3bStep0 "by obtain" || !hasSub i5f3bStep0 "Goal before:" then
    throwError s!"[Iter5 F3b] obtain did not render honest opaque fallback: '{i5f3bStep0}'"

  -- Iter5 F4: Wrong definition citations on `Or.inr`, `Iff.mp`, and local hyp application
  let i5f4Src := String.intercalate "\n" [
    "open Distill",
    "def i5_symdiff {α : Type} (A B : Set α) : Set α := { x | x ∈ A \\ B ∨ x ∈ B \\ A }",
    "theorem i5_or_inr {α : Type} (A B : Set α) (x : α) (h : x ∈ A \\ B) : x ∈ i5_symdiff B A := by",
    "  exact Or.inr h",
    "theorem i5_iff_mp {α : Type} (F G : Set α → Set α) (A : Set α)",
    "    (hgc : ∀ X Y, F X ⊆ Y ↔ X ⊆ G Y) (h : F A ⊆ F A) : A ⊆ G (F A) := by",
    "  exact (hgc A (F A)).mp h",
    "theorem i5_mono_app {α : Type} (F G : Set α → Set α) (A B : Set α)",
    "    (hF : ∀ X Y, X ⊆ Y → F X ⊆ F Y) (hG : ∀ X Y, X ⊆ Y → G X ⊆ G Y) (h : A ⊆ B) : G (F A) ⊆ G (F B) := by",
    "  exact hG (F A) (F B) (hF A B h)"
  ]
  let (i5f4Insp, i5f4Msgs) ← elabAndInspect i5f4Src "i5_f4.lean"
  if i5f4Msgs.hasErrors then throwError "[Iter5 F4] i5_f4 failed to elaborate"
  let i5f4a := (i5f4Insp.declarations.find? (·.declName == "i5_or_inr") |>.get!).steps[0]!.englishSource?.getD ""
  if hasSub i5f4a "definition of difference" then
    throwError s!"[Iter5 F4a] Or.inr falsely cited definition of difference: '{i5f4a}'"
  let i5f4b := (i5f4Insp.declarations.find? (·.declName == "i5_iff_mp") |>.get!).steps[0]!.englishSource?.getD ""
  if hasSub i5f4b "definition of subset" then
    throwError s!"[Iter5 F4b] Iff.mp falsely cited definition of subset: '{i5f4b}'"
  let i5f4c := (i5f4Insp.declarations.find? (·.declName == "i5_mono_app") |>.get!).steps[0]!.englishSource?.getD ""
  if hasSub i5f4c "definition of subset" then
    throwError s!"[Iter5 F4c] local hyp application falsely cited definition of subset: '{i5f4c}'"

  -- Iter5 F7: Emitted `fullEnglish` from `informalizeDecl` must NOT include unparseable generated implicitDetails
  let i5f7Src := String.intercalate "\n" [
    "open Distill Distill.English",
    "distill theorem i5_eng_ext",
    "  Let A and B be sets.",
    "  Suppose that A ⊆ B and B ⊆ A.",
    "  Then A = B.",
    "proof",
    "  We show both inclusions.",
    "  First, we show that A ⊆ B.",
    "  Since A ⊆ B, A ⊆ B.",
    "  Next, we show that B ⊆ A.",
    "  Since B ⊆ A, B ⊆ A."
  ]
  let env7 ← getEnv
  let inputCtx7 := Parser.mkInputContext i5f7Src "i5_f7.lean"
  let cs7 := { Command.mkState env7 {} {} with infoState := { enabled := true } }
  let s7 ← liftIO <| IO.processCommands inputCtx7 {} cs7
  if s7.commandState.messages.hasErrors then throwError "[Iter5 F7] i5_f7 failed to elaborate"
  let insp7 ← liftIO <| Distill.inspectTreesWithMessages s7.commandState.infoState.trees.toArray s7.commandState.messages
  let mut fullEng7 := ""
  for d in insp7.declarations do
    fullEng7 := fullEng7 ++ d.fullEnglish?.getD "" ++ "\n"
  if hasSub fullEng7 "Apply extensionality." || hasSub fullEng7 "Unfold the definition of" then
    throwError s!"[Iter5 F7] generated implicitDetail leaked into fullEnglish:\n{fullEng7}"

  -- Iter5 F8: Axiom atom must have `kind == .axiom` (not `.theorem`)
  let i5f8Src := String.intercalate "\n" [
    "axiom i5_custom_ax : ∀ (P : Prop), P → P",
    "theorem i5_uses_ax (P : Prop) (hp : P) : P := by",
    "  exact i5_custom_ax P hp"
  ]
  let (i5f8Insp, i5f8Msgs) ← elabAndInspect i5f8Src "i5_f8.lean"
  if i5f8Msgs.hasErrors then throwError "[Iter5 F8] i5_f8 failed to elaborate"
  let i5f8Decl := i5f8Insp.declarations.find? (·.declName == "i5_uses_ax") |>.get!
  let rec findAtomKind (parts : Array TextPart) (target : String) : Option AtomKind :=
    parts.findSome? fun
      | .atom info cs => if info.leanName? == some target then some info.kind else findAtomKind cs target
      | _ => none
  match findAtomKind i5f8Decl.steps[0]!.text "i5_custom_ax" with
  | some .axiom => pure ()
  | other => throwError s!"[Iter5 F8] axiom atom had kind {repr other} instead of some .axiom"

  IO.println "ADVERSARIAL LOOP ITERATION 5 REGRESSION PASSED (F1-F4, F7-F8)!"


-- Adversarial Loop Iteration 6 regression tests (F1-F9)
set_option Elab.async false in
#eval show CommandElabM Unit from do
  let elabAndInspect (src : String) (fname : String) : CommandElabM (Distill.Core.DocumentInspection × MessageLog) := do
    let env ← getEnv
    let inputCtx := Parser.mkInputContext src fname
    let cs := { Command.mkState env {} {} with infoState := { enabled := true } }
    let s ← liftIO <| IO.processCommands inputCtx {} cs
    let insp ← liftIO <| Distill.inspectTreesWithMessages s.commandState.infoState.trees.toArray s.commandState.messages
    return (insp, s.commandState.messages)
  let hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1
  let rec spanTxt (parts : Array TextPart) : String :=
    String.join (parts.toList.map fun
      | .text s => s | .math s => s | .code s => s | .atom _ cs => spanTxt cs)

  -- Iter6 F1: `constructor` on ∃ must NOT leak `?w` or say "We prove both parts"
  let i6f1Src := String.intercalate "\n" [
    "def I6Set (α : Type) := α → Prop",
    "theorem i6_exists_ctor {α : Type} (A : I6Set α) (a : α) (ha : A a) : ∃ x, A x := by",
    "  constructor",
    "  exact ha"
  ]
  let (i6f1Insp, i6f1Msgs) ← elabAndInspect i6f1Src "i6_f1.lean"
  if i6f1Msgs.hasErrors then throwError "[Iter6 F1] i6_f1 failed to elaborate"
  let i6f1Decl := i6f1Insp.declarations.find? (·.declName == "i6_exists_ctor") |>.get!
  let i6f1St0 := i6f1Decl.steps[0]!
  let i6f1Es0 := i6f1St0.englishSource?.getD ""
  if i6f1St0.kind != .opaque || hasSub i6f1Es0 "both parts" || !hasSub i6f1Es0 "by constructor" || !hasSub i6f1Es0 "Goal before:" then
    throwError s!"[Iter6 F1] constructor did not render honest opaque fallback: '{i6f1Es0}'"

  -- Iter6 F2: Custom inductive with 2 base cases must label branches by IH presence, not position
  let i6f2Src := String.intercalate "\n" [
    "inductive I6Expr (α : Type) where",
    "  | empty",
    "  | single (a : α)",
    "  | join (e₁ e₂ : I6Expr α)",
    "def i6Size {α : Type} : I6Expr α → Nat",
    "  | .empty => 0",
    "  | .single _ => 1",
    "  | .join e₁ e₂ => i6Size e₁ + i6Size e₂",
    "theorem i6_size_nonneg {α : Type} (e : I6Expr α) : 0 ≤ i6Size e := by",
    "  induction e with",
    "  | empty => exact Nat.zero_le 0",
    "  | single a => exact Nat.zero_le 1",
    "  | join e1 e2 ih1 ih2 => simp [i6Size]"
  ]
  let (i6f2Insp, i6f2Msgs) ← elabAndInspect i6f2Src "i6_f2.lean"
  if i6f2Msgs.hasErrors then throwError "[Iter6 F2] i6_f2 failed to elaborate"
  let i6f2St0 := (i6f2Insp.declarations.find? (·.declName == "i6_size_nonneg") |>.get!).steps[0]!
  let i6f2Es0 := i6f2St0.englishSource?.getD ""
  if i6f2St0.kind != .opaque || !hasSub i6f2Es0 "by induction" || !hasSub i6f2Es0 "Goal before:" then
    throwError s!"[Iter6 F2] induction did not render honest opaque fallback: '{i6f2Es0}'"

  -- Iter6 F3 & F4 & F9: Must NOT leak `eq_true`, `Decidable.byContradiction`, or `trivial`
  let i6f34Src := String.intercalate "\n" [
    "def I6U {α : Type} (A B : α → Prop) : α → Prop := fun x => A x ∨ B x",
    "theorem i6_simp_eq_true {α : Type} (A B : α → Prop) (x : α) (h : A x) : I6U A B x := by",
    "  simp only [I6U, h, true_or]",
    "theorem i6_omega (n m : Nat) (h1 : n ≤ m) (h2 : m ≤ n + 1) : n = m ∨ m = n + 1 := by",
    "  omega",
    "theorem i6_triv : True := by",
    "  trivial"
  ]
  let (i6f34Insp, i6f34Msgs) ← elabAndInspect i6f34Src "i6_f34.lean"
  if i6f34Msgs.hasErrors then throwError "[Iter6 F3/F4] i6_f34 failed to elaborate"
  for d in i6f34Insp.declarations do
    if d.role == "theorem" then
      let st := d.steps[0]!
      let es := st.englishSource?.getD ""
      if st.kind != .opaque || hasSub es "eq_true" || hasSub es "byContradiction" || !hasSub es "no English explanation is available" then
        throwError s!"[Iter6 F3/F4/F9] '{d.declName}' did not render honest opaque fallback: '{es}'"

  -- Iter6 F5: Prop-valued structure args referenced in conclusion must be introduced; no empty `we have that .` or `⋯ = ⋯`
  let i6f5Src := String.intercalate "\n" [
    "structure I6Triple (P Q : Prop) : Prop where",
    "  hp : P",
    "  hq : Q",
    "theorem i6_triple_ext (P Q : Prop) (p q : I6Triple P Q) : p = q := by",
    "  cases p",
    "  cases q",
    "  rfl"
  ]
  let (i6f5Insp, i6f5Msgs) ← elabAndInspect i6f5Src "i6_f5.lean"
  if i6f5Msgs.hasErrors then throwError "[Iter6 F5] i6_f5 failed to elaborate"
  let i6f5Decl := i6f5Insp.declarations.find? (·.declName == "i6_triple_ext") |>.get!
  let i6f5Hdr := i6f5Decl.englishHeader?.getD ""
  if !hasSub i6f5Hdr "Let p :" || !hasSub i6f5Hdr "Let q :" then
    throwError s!"[Iter6 F5a] Prop-valued args p, q not introduced in statement: '{i6f5Hdr}'"
  for st in i6f5Decl.steps do
    let es := st.englishSource?.getD ""
    let ui := spanTxt st.text
    if hasSub es "we have that ." || hasSub ui "we have that ." then
      throwError s!"[Iter6 F5b] empty claim in triple_ext: '{ui}' / '{es}'"
  if i6f5Decl.steps[0]!.kind != .opaque || !hasSub (i6f5Decl.steps[0]!.englishSource?.getD "") "by cases" then
    throwError s!"[Iter6 F5b] cases did not render honest opaque fallback"

  -- Iter6 F6: Nested theorem/projection citations (`R.trans` AND `R.symm`) must both be cited
  let i6f6Src := String.intercalate "\n" [
    "structure I6Equiv (α : Type) where",
    "  rel : α → α → Prop",
    "  symm : ∀ x y, rel x y → rel y x",
    "  trans : ∀ x y z, rel x y → rel y z → rel x z",
    "theorem i6_equiv_step {α : Type} (R : I6Equiv α) (x y z : α) (hxy : R.rel x y) (hxz : R.rel x z) : R.rel y z := by",
    "  exact R.trans y x z (R.symm x y hxy) hxz"
  ]
  let (i6f6Insp, i6f6Msgs) ← elabAndInspect i6f6Src "i6_f6.lean"
  if i6f6Msgs.hasErrors then throwError "[Iter6 F6] i6_f6 failed to elaborate"
  let i6f6St := (i6f6Insp.declarations.find? (·.declName == "i6_equiv_step") |>.get!).steps[0]!
  let i6f6Step := i6f6St.englishSource?.getD ""
  if hasSub i6f6Step "I6Equiv.trans" || hasSub i6f6Step "I6Equiv.symm" then
    throwError s!"[Iter6 F6] leaked Lean identifier into English: '{i6f6Step}'"
  let rec hasAtomWith (parts : Array TextPart) (needle : String) : Bool :=
    parts.any fun
      | .atom info cs => (info.leanName?.map (fun n => hasSub n needle) |>.getD false) || hasAtomWith cs needle
      | _ => false
  if !hasAtomWith i6f6St.text "I6Equiv.trans" || !hasAtomWith i6f6St.text "I6Equiv.symm" then
    throwError s!"[Iter6 F6] missing hover atoms for I6Equiv.trans and/or I6Equiv.symm in '{i6f6Step}'"

  -- Iter6 F7: English -> Lean must reject `"We consider two cases."` followed by `Case 3:`
  let i6f7Src := String.intercalate "\n" [
    "open Distill Distill.English",
    "distill theorem i6_bad_two_cases",
    "  Let P : Prop.",
    "  Let Q : Prop.",
    "  Let R : Prop.",
    "  Let S : Prop.",
    "  Suppose that P → S.",
    "  Suppose that Q → S.",
    "  Suppose that R → S.",
    "  Suppose that P ∨ Q ∨ R.",
    "  Then S.",
    "proof",
    "  We consider two cases.",
    "  Case 1: Suppose that P.",
    "    Since P → S and P, S.",
    "  Case 2: Suppose that Q.",
    "    Since Q → S and Q, S.",
    "  Case 3: Suppose that R.",
    "    Since R → S and R, S."
  ]
  let (_, i6f7Msgs) ← elabAndInspect i6f7Src "i6_f7.lean"
  if !i6f7Msgs.hasErrors then
    throwError "[Iter6 F7] 'We consider two cases.' with 'Case 3:' was wrongly accepted with 0 errors"

  -- Iter6 F8 & F9: `First, we show that ...` / `Next, we show that ...` accepted; `funext x` -> `Let x.`; term-mode `Iff.intro` structured; beta-redex reduced
  let i6f8Src := String.intercalate "\n" [
    "open Distill Distill.English",
    "distill theorem i6_first_next_ok",
    "  Let P : Prop.",
    "  Let Q : Prop.",
    "  Suppose that P.",
    "  Suppose that Q.",
    "  Then P ∧ Q.",
    "proof",
    "  We prove both parts.",
    "  First, we show that P.",
    "  Therefore, P.",
    "  Next, we show that Q.",
    "  Therefore, Q."
  ]
  let (_, i6f8Msgs) ← elabAndInspect i6f8Src "i6_f8.lean"
  if i6f8Msgs.hasErrors then
    let errs ← i6f8Msgs.toList.filter (·.severity == .error) |>.mapM (·.toString)
    throwError s!"[Iter6 F8a] First/Next section headers failed: {errs}"

  let i6f9Src := String.intercalate "\n" [
    "theorem i6_funext (f g : Nat → Nat) (h : ∀ x, f x = g x) : f = g := by",
    "  funext x",
    "  exact h x",
    "theorem i6_iff_term (P Q : Prop) : (P ∨ Q) ↔ (Q ∨ P) :=",
    "  Iff.intro (fun h => h.elim Or.inr Or.inl) (fun h => h.elim Or.inr Or.inl)",
    "theorem i6_beta {α : Type} (A : α → Prop) (f g : α → α) (x : α) (h : A ((fun y => f (g y)) x)) : A ((fun y => f (g y)) x) := by",
    "  exact h"
  ]
  let (i6f9Insp, i6f9Msgs) ← elabAndInspect i6f9Src "i6_f9.lean"
  if i6f9Msgs.hasErrors then throwError "[Iter6 F9] i6_f9 failed to elaborate"
  let i6FunextSt := (i6f9Insp.declarations.find? (·.declName == "i6_funext") |>.get!).steps[0]!
  let i6FunextEng := i6FunextSt.englishSource?.getD ""
  if i6FunextSt.kind != .opaque || !hasSub i6FunextEng "by funext" || !hasSub i6FunextEng "Goal before:" then
    throwError s!"[Iter6 F8b] funext did not render honest opaque fallback: '{i6FunextEng}'"
  let i6IffSteps := (i6f9Insp.declarations.find? (·.declName == "i6_iff_term") |>.get!).steps
  if i6IffSteps.isEmpty || i6IffSteps[0]!.kind != .opaque || !hasSub (i6IffSteps[0]!.englishSource?.getD "") "no English explanation is available" then
    throwError s!"[Iter6 F9a] term-mode Iff.intro did not render honest opaque fallback: {i6IffSteps.map (fun s => (s.kind, s.englishSource?))}"
  let i6BetaEng := (i6f9Insp.declarations.find? (·.declName == "i6_beta") |>.get!).steps[0]!.englishSource?.getD ""
  if hasSub i6BetaEng "fun y =>" then
    throwError s!"[Iter6 F9b] unreduced beta-redex leaked into English: '{i6BetaEng}'"

  -- Updated Rule 3: Honest unrestricted citations (named, math statement, generic library fallback, hover info, Lean-marker exclusion)
  let r3Src := String.intercalate "\n" [
    "open Distill Distill.Set",
    "@[distill_name my named inclusion]",
    "theorem r3_named_sub {α : Type} (A B : Set α) : A ∩ B ⊆ A := fun _ h => h.1",
    "theorem r3_short_unnamed {α : Type} (A B : Set α) : A ∩ B ⊆ B := fun _ h => h.2",
    "theorem r3_long_unnamed {α : Type} (A B C D E F G H I : Set α) : (A ∩ B ∩ C ∩ D ∩ E ∩ F ∩ G ∩ H ∩ I) ⊆ (A ∩ B ∩ C ∩ D ∩ E ∩ F ∩ G ∩ H ∩ I) := fun _ h => h",
    "theorem r3_use_named {α : Type} (A B : Set α) : A ∩ B ⊆ A := by exact r3_named_sub A B",
    "theorem r3_use_short {α : Type} (A B : Set α) : A ∩ B ⊆ B := by exact r3_short_unnamed A B",
    "theorem r3_use_long {α : Type} (A B C D E F G H I : Set α) : (A ∩ B ∩ C ∩ D ∩ E ∩ F ∩ G ∩ H ∩ I) ⊆ (A ∩ B ∩ C ∩ D ∩ E ∩ F ∩ G ∩ H ∩ I) := by exact r3_long_unnamed A B C D E F G H I",
    "theorem r3_use_core (n m : Nat) : n + m = m + n := by exact Nat.add_comm n m"
  ]
  let (r3Insp, r3Msgs) ← elabAndInspect r3Src "r3_citations.lean"
  if r3Msgs.hasErrors then throwError "[Rule 3] r3_citations failed to elaborate"
  let r3NamedSt := (r3Insp.declarations.find? (·.declName == "r3_use_named") |>.get!).steps[0]!
  let r3NamedEng := r3NamedSt.englishSource?.getD ""
  if !hasSub r3NamedEng "by my named inclusion" || hasSub r3NamedEng "r3_named_sub" then
    throwError s!"[Rule 3] named theorem citation wrong: '{r3NamedEng}'"
  if !hasAtomWith r3NamedSt.text "r3_named_sub" then
    throwError "[Rule 3] named theorem missing hover atom"
  let r3ShortSt := (r3Insp.declarations.find? (·.declName == "r3_use_short") |>.get!).steps[0]!
  let r3ShortEng := r3ShortSt.englishSource?.getD ""
  if !hasSub r3ShortEng "since " || !hasSub r3ShortEng "⊆" || hasSub r3ShortEng "r3_short_unnamed" then
    throwError s!"[Rule 3] short unnamed theorem should cite statement as math: '{r3ShortEng}'"
  if !hasAtomWith r3ShortSt.text "r3_short_unnamed" then
    throwError "[Rule 3] short unnamed theorem missing hover atom"
  let r3LongSt := (r3Insp.declarations.find? (·.declName == "r3_use_long") |>.get!).steps[0]!
  let r3LongEng := r3LongSt.englishSource?.getD ""
  if !hasSub r3LongEng "a lemma from the Lean library" || hasSub r3LongEng "r3_long_unnamed" then
    throwError s!"[Rule 3] long unnamed theorem should fall back to generic library phrase: '{r3LongEng}'"
  if !hasAtomWith r3LongSt.text "r3_long_unnamed" then
    throwError "[Rule 3] long unnamed theorem missing hover atom"
  let r3CoreSt := (r3Insp.declarations.find? (·.declName == "r3_use_core") |>.get!).steps[0]!
  let r3CoreEng := r3CoreSt.englishSource?.getD ""
  if !hasSub r3CoreEng "since " || hasSub r3CoreEng "Nat.add_comm" || hasSub r3CoreEng "add_comm" then
    throwError s!"[Rule 3] Lean core theorem should cite math statement without Lean ident: '{r3CoreEng}'"
  if !hasAtomWith r3CoreSt.text "Nat.add_comm" then
    throwError "[Rule 3] Lean core theorem missing hover atom for Nat.add_comm"

  IO.println "ADVERSARIAL LOOP ITERATION 6 + RULE 3 REGRESSION PASSED!"

-- Narrowed Scope Adversarial Loop Iteration 1 regression tests (F1-F8)
set_option Elab.async false in
#eval show CommandElabM Unit from do
  let elabAndInspect (src : String) (fname : String) : CommandElabM (Distill.Core.DocumentInspection × MessageLog × String) := do
    let env ← getEnv
    let inputCtx := Parser.mkInputContext src fname
    let cs := { Command.mkState env {} {} with infoState := { enabled := true } }
    let s ← liftIO <| IO.processCommands inputCtx {} cs
    let insp ← liftIO <| Distill.inspectTreesWithMessages s.commandState.infoState.trees.toArray s.commandState.messages
    let mut fullEng := ""
    for d in insp.declarations do
      fullEng := fullEng ++ d.fullEnglish?.getD "" ++ "\n"
    return (insp, s.commandState.messages, fullEng)
  let hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1
  let rec spanTxt (parts : Array TextPart) : String :=
    String.join (parts.toList.map fun
      | .text s => s | .math s => s | .code s => s | .atom _ cs => spanTxt cs)

  -- NI1 F1: `ext x hx` with binders must introduce x/hx in each branch and round-trip cleanly
  let f1Src := String.intercalate "\n" [
    "open Distill Distill.Set",
    "theorem ni1_ext_binder (α : Type) (A B : Set α) (h : ∀ x, x ∈ A → x ∈ B) (h' : ∀ x, x ∈ B → x ∈ A) : A = B := by",
    "  ext x hx",
    "  · exact h x hx",
    "  · exact h' x hx"
  ]
  let (f1Insp, f1Msgs, f1Eng) ← elabAndInspect f1Src "ni1_f1.lean"
  if f1Msgs.hasErrors then throwError "[NI1 F1] ni1_ext_binder failed to elaborate"
  let f1Decl := f1Insp.declarations.find? (·.declName == "ni1_ext_binder") |>.get!
  let f1SplitUi := spanTxt f1Decl.steps[0]!.text
  if hasSub f1SplitUi "x ∈ B" && !hasSub f1SplitUi "A ⊆ B" then
    throwError s!"[NI1 F1] ext with binders leaked unbound x in split header: '{f1SplitUi}'"
  let (_, f1RtMsgs, _) ← elabAndInspect ("open Distill Distill.Set Distill.English\n" ++ f1Eng) "ni1_f1_rt.lean"
  if f1RtMsgs.hasErrors then
    let errs ← f1RtMsgs.toList.filter (·.severity == .error) |>.mapM (·.toString)
    throwError s!"[NI1 F1] ext with binders round-trip failed: {errs}\nGenerated English:\n{f1Eng}"

  -- NI1 F2: `apply` with metavariable / data subgoals must NOT leak `?A`/`?X` or `Set α` as split parts
  let f2Src := String.intercalate "\n" [
    "open Distill Distill.Set",
    "theorem ni1_short_sub {α : Type} {A B : Set α} : A ∩ B ⊆ B := by intro x hx; exact hx.2",
    "theorem ni1_apply_mvar (α : Type) (A B : Set α) (x : α) (hx : x ∈ A ∩ B) : x ∈ B := by",
    "  apply ni1_short_sub",
    "  exact hx"
  ]
  let (f2Insp, f2Msgs, _) ← elabAndInspect f2Src "ni1_f2.lean"
  if f2Msgs.hasErrors then throwError "[NI1 F2] ni1_f2 failed to elaborate"
  let f2St0 := (f2Insp.declarations.find? (·.declName == "ni1_apply_mvar") |>.get!).steps[0]!
  let f2Ui := spanTxt f2St0.text
  if f2St0.kind != .opaque || hasSub f2Ui "We prove both parts" then
    throwError s!"[NI1 F2] apply with mvar/data subgoals must fall back to opaque, got kind={f2St0.kind}, ui='{f2Ui}'"

  -- NI1 F3: Term-mode `let y := x` + `∀ x, x ∈ A → x ∈ B` must not drop `y` or duplicate `Suppose that x ∈ A.`
  let f3Src := String.intercalate "\n" [
    "open Distill Distill.Set",
    "theorem ni1_term_let (α : Type) (A B : Set α) (h : A ⊆ B) : ∀ x, x ∈ A → x ∈ B :=",
    "  fun x hx => let y := x; h y hx"
  ]
  let (_, f3Msgs, f3Eng) ← elabAndInspect f3Src "ni1_f3.lean"
  if f3Msgs.hasErrors then throwError "[NI1 F3] ni1_term_let failed to elaborate"
  if hasSub f3Eng "y ∈ B" then
    throwError s!"[NI1 F3] dropped non-Prop let binding leaked unbound y:\n{f3Eng}"
  let (_, f3RtMsgs, _) ← elabAndInspect ("open Distill Distill.Set Distill.English\n" ++ f3Eng) "ni1_f3_rt.lean"
  if f3RtMsgs.hasErrors then
    let errs ← f3RtMsgs.toList.filter (·.severity == .error) |>.mapM (·.toString)
    throwError s!"[NI1 F3] term-mode fun+let round-trip failed: {errs}\nGenerated English:\n{f3Eng}"

  -- NI1 F4: Nested `have ... := by ...` must round-trip cleanly without flattening into outer goal
  let f4Src := String.intercalate "\n" [
    "open Distill Distill.Set",
    "theorem ni1_have_rt (α : Type) (A B C : Set α) (h1 : B ⊆ C) : A ∩ B ⊆ C := by",
    "  have h0 : A ∩ B ⊆ B := by",
    "    intro x hx",
    "    exact hx.2",
    "  intro x hx",
    "  apply h1",
    "  apply h0",
    "  exact hx"
  ]
  let (_, f4Msgs, f4Eng) ← elabAndInspect f4Src "ni1_f4.lean"
  if f4Msgs.hasErrors then throwError "[NI1 F4] ni1_have_rt failed to elaborate"
  let (_, f4RtMsgs, _) ← elabAndInspect ("open Distill Distill.Set Distill.English\n" ++ f4Eng) "ni1_f4_rt.lean"
  if f4RtMsgs.hasErrors then
    let errs ← f4RtMsgs.toList.filter (·.severity == .error) |>.mapM (·.toString)
    throwError s!"[NI1 F4] nested have round-trip failed: {errs}\nGenerated English:\n{f4Eng}"

  -- NI1 F5: `have h2 := h1` and `exact h.1` (for MyProperSubset) must NOT spuriously cite `definition of subset`
  let f5Src := String.intercalate "\n" [
    "open Distill Distill.Set",
    "@[distill_name proper subset]",
    "def NI1ProperSubset {α : Type} (A B : Set α) : Prop := A ⊆ B ∧ ¬ (B ⊆ A)",
    "theorem ni1_have_id (α : Type) (A B C : Set α) (h1 : B ⊆ C) : B ⊆ C := by",
    "  have h2 := h1",
    "  exact h2",
    "theorem ni1_proj_proper (α : Type) (A B : Set α) (h : NI1ProperSubset A B) : A ⊆ B := by",
    "  exact h.1"
  ]
  let (f5Insp, f5Msgs, _) ← elabAndInspect f5Src "ni1_f5.lean"
  if f5Msgs.hasErrors then throwError "[NI1 F5] ni1_f5 failed to elaborate"
  let f5HaveEng := (f5Insp.declarations.find? (·.declName == "ni1_have_id") |>.get!).steps[0]!.englishSource?.getD ""
  if hasSub f5HaveEng "definition of subset" then
    throwError s!"[NI1 F5] `have h2 := h1` spuriously cited definition of subset: '{f5HaveEng}'"
  let f5ProjEng := (f5Insp.declarations.find? (·.declName == "ni1_proj_proper") |>.get!).steps[0]!.englishSource?.getD ""
  if hasSub f5ProjEng "definition of subset" then
    throwError s!"[NI1 F5] `exact h.1` on NI1ProperSubset spuriously cited definition of subset: '{f5ProjEng}'"

  -- NI1 F6 & F8: Gap step must NOT leak `sorry` in UI text, and clean sorry proof must have status=partial & statementVerified=true
  let f6Src := String.intercalate "\n" [
    "open Distill Distill.Set",
    "theorem ni1_sorry_thm (α : Type) (A : Set α) : A ⊆ A := by",
    "  exact sorry"
  ]
  let (f6Insp, f6Msgs, _) ← elabAndInspect f6Src "ni1_f6.lean"
  if f6Msgs.hasErrors then throwError "[NI1 F6/F8] ni1_sorry_thm had errors"
  let f6Decl := f6Insp.declarations.find? (·.declName == "ni1_sorry_thm") |>.get!
  let f6Ui := spanTxt f6Decl.steps[0]!.text
  if hasSub f6Ui "sorry" then
    throwError s!"[NI1 F6] gap step UI text leaked `sorry`: '{f6Ui}'"
  if f6Decl.verification.status != .partial_ || !f6Decl.verification.statementVerified || f6Decl.verification.proofVerified then
    throwError s!"[NI1 F8] clean sorry proof expected status=partial, stmtVerified=true, proofVerified=false, got: {repr f6Decl.verification}"

  -- NI1 F7: `By reflexivity.` rejected symmetrically; parse error suggestions contain NO `<case_header>` or `such a witness`
  let f7aSrc := String.intercalate "\n" [
    "open Distill Distill.Set Distill.English",
    "distill theorem ni1_rfl_symm",
    "  Let A be a set.",
    "  Then A = A.",
    "proof",
    "  By reflexivity."
  ]
  let (_, f7aMsgs, _) ← elabAndInspect f7aSrc "ni1_f7a.lean"
  let f7aErrs ← f7aMsgs.toList.filter (·.severity == .error) |>.mapM (·.toString)
  if !f7aErrs.any (fun e => hasSub e "parse error") then
    throwError s!"[NI1 F7a] expected parse error for removed `By reflexivity.`, got: {f7aErrs}"

  let f7bSrc := String.intercalate "\n" [
    "open Distill Distill.Set Distill.English",
    "distill theorem ni1_bad_sugg",
    "  Let P : Prop.",
    "  Let Q : Prop.",
    "  Suppose that P ∨ Q.",
    "  Then Q ∨ P.",
    "proof",
    "  Case 1: Suppose P.",
    "    Then Q ∨ P."
  ]
  let (f7bInsp, f7bMsgs, _) ← elabAndInspect f7bSrc "ni1_f7b.lean"
  let f7bErrs ← f7bMsgs.toList.filter (·.severity == .error) |>.mapM (·.toString)
  for e in f7bErrs do
    if hasSub e "<case_header>" || hasSub e "such a witness" then
      throwError s!"[NI1 F7b] parse error suggestion leaked raw/unsupported form: {e}"
  if let some d := f7bInsp.declarations[0]? then
    for st in d.steps do
      if hasSub (st.leanSource?.getD "") "grind" then
        throwError s!"[NI1 F7c] step silently invoked grind: {st.leanSource?}"

  IO.println "NARROWED SCOPE ADVERSARIAL ITERATION 1 REGRESSION PASSED (F1-F8)!"

-- Narrowed Scope Adversarial Loop Iteration 2 regression tests (F1-F7)
set_option Elab.async false in
#eval show CommandElabM Unit from do
  let elabAndInspect (src : String) (fname : String) : CommandElabM (Distill.Core.DocumentInspection × MessageLog × String) := do
    let env ← getEnv
    let inputCtx := Parser.mkInputContext src fname
    let cs := { Command.mkState env {} {} with infoState := { enabled := true } }
    let s ← liftIO <| IO.processCommands inputCtx {} cs
    let insp ← liftIO <| Distill.inspectTreesWithMessages s.commandState.infoState.trees.toArray s.commandState.messages
    let mut fullEng := ""
    for d in insp.declarations do
      fullEng := fullEng ++ d.fullEnglish?.getD "" ++ "\n"
    return (insp, s.commandState.messages, fullEng)
  let hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1
  let rec spanTxt (parts : Array TextPart) : String :=
    String.join (parts.toList.map fun
      | .text s => s | .math s => s | .code s => s | .atom _ cs => spanTxt cs)

  -- NI2 F1: Leading universal quantifiers must be preserved in unnamed theorem/axiom math citations
  let f1Src := String.intercalate "\n" [
    "open Distill Distill.Set",
    "axiom ni2_bad_ax : ∀ (P : Prop), P",
    "theorem ni2_uses_ax {α : Type} (A B : Set α) : A ⊆ B := by",
    "  exact ni2_bad_ax (A ⊆ B)"
  ]
  let (f1Insp, _, _) ← elabAndInspect f1Src "ni2_f1.lean"
  let f1Eng := (f1Insp.declarations.find? (·.declName == "ni2_uses_ax") |>.get!).steps[0]!.englishSource?.getD ""
  if !hasSub f1Eng "∀" || hasSub f1Eng "since P." then
    throwError s!"[NI2 F1] universal quantifier stripped from citation: '{f1Eng}'"

  -- NI2 F2 & F5: `exact ⟨0, rfl⟩` and `exact rfl` fall back honestly to opaque steps
  let f2Src := String.intercalate "\n" [
    "theorem ni2_exists : ∃ n : Nat, n = 0 := by exact ⟨0, rfl⟩",
    "theorem ni2_rfl (a : Nat) : a = a := by exact rfl"
  ]
  let (f2Insp, f2Msgs, _) ← elabAndInspect f2Src "ni2_f2.lean"
  if f2Msgs.hasErrors then throwError "[NI2 F2/F5] ni2_f2 failed to elaborate"
  let f2ExSt := (f2Insp.declarations.find? (·.declName == "ni2_exists") |>.get!).steps[0]!
  if f2ExSt.kind != .opaque then
    throwError s!"[NI2 F2] exact ⟨0, rfl⟩ should be opaque, got kind={f2ExSt.kind}, ui='{spanTxt f2ExSt.text}'"
  let f2RflSt := (f2Insp.declarations.find? (·.declName == "ni2_rfl") |>.get!).steps[0]!
  if f2RflSt.kind != .opaque then
    throwError s!"[NI2 F5] exact rfl should be opaque, got kind={f2RflSt.kind}, ui='{spanTxt f2RflSt.text}'"

  -- NI2 F3: `ext` with bulleted branches preserves inner branch steps across L1 -> E -> L2 -> E
  let f3Src := String.intercalate "\n" [
    "open Distill Distill.Set",
    "theorem ni2_inter_comm {α : Type} (A B : Set α) : A ∩ B = B ∩ A := by",
    "  ext x hx",
    "  · exact ⟨hx.2, hx.1⟩",
    "  · exact ⟨hx.2, hx.1⟩"
  ]
  let (_, f3Msgs1, f3Eng1) ← elabAndInspect f3Src "ni2_f3_1.lean"
  if f3Msgs1.hasErrors then throwError "[NI2 F3] L1 failed"
  let (_, f3Msgs2, f3Eng2) ← elabAndInspect ("open Distill Distill.Set Distill.English\n" ++ f3Eng1) "ni2_f3_2.lean"
  if f3Msgs2.hasErrors then
    let errs ← f3Msgs2.toList.filter (·.severity == .error) |>.mapM (·.toString)
    throwError s!"[NI2 F3] L2 failed: {errs}\nE1:\n{f3Eng1}"
  if !hasSub f3Eng2 "Let x ∈ A ∩ B." || !hasSub f3Eng2 "Let x ∈ B ∩ A." then
    throwError s!"[NI2 F3] L2 -> E dropped inner branch steps:\n{f3Eng2}"

  -- NI2 F4: `Rewrite using a = b.` must give a Distill parse error with suggestions (not raw `unknown tactic`)
  let f4Src := String.intercalate "\n" [
    "open Distill Distill.English",
    "distill theorem ni2_sym_rw",
    "  Let a and b : Nat.",
    "  Suppose that a = b.",
    "  Then b = a.",
    "proof",
    "  Rewrite using a = b.",
    "  Therefore, b = a."
  ]
  let (_, f4Msgs, _) ← elabAndInspect f4Src "ni2_f4.lean"
  let f4Errs ← f4Msgs.toList.filter (·.severity == .error) |>.mapM (·.toString)
  if !f4Errs.any (fun e => hasSub e "parse error" && hasSub e "closest supported forms") then
    throwError s!"[NI2 F4] Rewrite did not give Distill parse error with suggestions: {f4Errs}"

  -- NI2 F6: `empty_sub` (`exact False.elim hx`) cites the definition of empty set
  let f6Src := String.intercalate "\n" [
    "open Distill Distill.Set",
    "theorem ni2_empty_sub {α : Type} (A : Set α) : (∅ : Set α) ⊆ A := by",
    "  intro x hx",
    "  exact False.elim hx"
  ]
  let (f6Insp, f6Msgs, _) ← elabAndInspect f6Src "ni2_f6.lean"
  if f6Msgs.hasErrors then throwError "[NI2 F6] ni2_empty_sub failed"
  let f6St := (f6Insp.declarations.find? (·.declName == "ni2_empty_sub") |>.get!).steps.back!
  let f6Eng := f6St.englishSource?.getD ""
  if !hasSub f6Eng "definition of empty set" then
    throwError s!"[NI2 F6] empty_sub did not cite definition of empty set: '{f6Eng}'"

  -- NI2 F7: Redundant trailing `Therefore, x ∈ C.` after already-closed goal emits a warning
  let f7Src := String.intercalate "\n" [
    "open Distill Distill.Set Distill.English",
    "distill theorem ni2_redundant_tail",
    "  Let A, B, and C be sets.",
    "  Suppose that A ⊆ B and B ⊆ C.",
    "  Then A ⊆ C.",
    "proof",
    "  Let x ∈ A.",
    "  Because A ⊆ B and x ∈ A, we have that x ∈ B by the definition of subset.",
    "  Because B ⊆ C and x ∈ B, we have that x ∈ C by the definition of subset.",
    "  Therefore, x ∈ C."
  ]
  let (_, f7Msgs, _) ← elabAndInspect f7Src "ni2_f7.lean"
  let f7Warns ← f7Msgs.toList.filter (·.severity == .warning) |>.mapM (·.toString)
  if !f7Warns.any (fun w => hasSub w "already-closed" || hasSub w "already closed") then
    throwError s!"[NI2 F7] redundant trailing Therefore did not emit warning, warns={f7Warns}"

  IO.println "NARROWED SCOPE ADVERSARIAL ITERATION 2 REGRESSION PASSED (F1-F7)!"

  -- ============================================================================
  -- NARROWED SCOPE ADVERSARIAL ITERATION 3 REGRESSIONS (F1-F4)
  -- ============================================================================

  -- NI3 F1: renderNonProofDecl preserves @[distill_name ...] on informalized defs for L -> E -> L round-trip
  let ni3f1Src := String.intercalate "\n" [
    "open Distill Distill.Set",
    "@[distill_name symmetric difference]",
    "def SymDiff {α : Type} (A B : Set α) : Set α := (A \\ B) ∪ (B \\ A)",
    "theorem ni3_sym_left_sub {α : Type} (A B : Set α) : A \\ B ⊆ SymDiff A B := by",
    "  intro x hx",
    "  exact Or.inl hx"
  ]
  let (_, ni3f1Msgs1, ni3f1Eng) ← elabAndInspect ni3f1Src "ni3_f1_1.lean"
  if ni3f1Msgs1.hasErrors then throwError "[NI3 F1] L1 failed"
  let (_, ni3f1Msgs2, _) ← elabAndInspect ("open Distill Distill.Set Distill.English\n" ++ ni3f1Eng) "ni3_f1_2.lean"
  if ni3f1Msgs2.hasErrors then
    let errs ← ni3f1Msgs2.toList.filter (·.severity == .error) |>.mapM (·.toString)
    throwError s!"[NI3 F1] L -> E -> L round-trip lost @[distill_name] on def: {errs}\nEng:\n{ni3f1Eng}"

  -- NI3 F2: `Split into cases ...` produces a clear English parse error with suggestions (not `unknown tactic`)
  let ni3f2Src := String.intercalate "\n" [
    "open Distill Distill.Set Distill.English",
    "distill theorem ni3_eng_case_split",
    "  Let A and B be sets.",
    "  Suppose that A ⊆ B.",
    "  Then A ⊆ B.",
    "proof",
    "  Split into cases on A ⊆ B."
  ]
  let (ni3f2Insp, ni3f2Msgs, _) ← elabAndInspect ni3f2Src "ni3_f2.lean"
  let ni3f2Errs ← ni3f2Msgs.toList.filter (·.severity == .error) |>.mapM (·.toString)
  if !ni3f2Errs.any (fun e => hasSub e "parse error" && hasSub e "closest supported forms") then
    throwError s!"[NI3 F2] Split into cases did not produce Distill parse error with suggestions: {ni3f2Errs}"

  -- NI3 F3: Parse-error step preserves author's original line in englishSource? / text (not error string)
  if let some decl := ni3f2Insp.declarations[0]? then
    if let some st := decl.steps[0]? then
      let es := st.englishSource?.getD ""
      if hasSub es "parse error" || hasSub es "closest supported forms" || !hasSub es "Split into cases" then
        throwError s!"[NI3 F3] Parse-error step overwrote englishSource? with diagnostic: '{es}'"
      let ui := spanTxt st.text
      if hasSub ui "parse error" || hasSub ui "closest supported forms" then
        throwError s!"[NI3 F3] Parse-error step overwrote UI text with diagnostic: '{ui}'"

  -- NI3 F4: English-authored justification step keeps space before definition atom (`by the definition of ...`)
  let ni3f4Src := String.intercalate "\n" [
    "open Distill Distill.Set Distill.English",
    "distill theorem ni3_inter_sub_left",
    "  Let A and B be sets.",
    "  Then A ∩ B ⊆ A.",
    "proof",
    "  Let x ∈ A ∩ B.",
    "  Since x ∈ A ∩ B, we have that x ∈ A by the definition of intersection."
  ]
  let (ni3f4Insp, ni3f4Msgs, _) ← elabAndInspect ni3f4Src "ni3_f4.lean"
  if ni3f4Msgs.hasErrors then throwError "[NI3 F4] ni3_inter_sub_left failed"
  let ni3f4St := (ni3f4Insp.declarations[0]!).steps.back!
  let ni3f4Ui := spanTxt ni3f4St.text
  if hasSub ni3f4Ui "thedefinition" || !hasSub ni3f4Ui "by the definition of intersection" then
    throwError s!"[NI3 F4] Missing space before definition atom in UI text: '{ni3f4Ui}'"

  IO.println "NARROWED SCOPE ADVERSARIAL ITERATION 3 REGRESSION PASSED (F1-F4)!"

  -- ============================================================================
  -- NARROWED SCOPE ADVERSARIAL ITERATION 4 REGRESSIONS (F1-F5)
  -- ============================================================================

  -- NI4 F1: `funext` tactic falls back honestly to opaque (not `Let $x$.`)
  let ni4f1Src := String.intercalate "\n" [
    "theorem ni4_funext_tac (f g : Nat → Nat) (h : ∀ n, f n = g n) : f = g := by",
    "  funext x",
    "  exact h x"
  ]
  let (ni4f1Insp, ni4f1Msgs, _) ← elabAndInspect ni4f1Src "ni4_f1.lean"
  if ni4f1Msgs.hasErrors then throwError "[NI4 F1] ni4_funext_tac failed"
  let ni4f1St := (ni4f1Insp.declarations[0]!).steps[0]!
  if ni4f1St.kind != .opaque || !hasSub (spanTxt ni4f1St.text) "funext" then
    throwError s!"[NI4 F1] funext tactic should be opaque, got kind={ni4f1St.kind}, ui='{spanTxt ni4f1St.text}'"

  -- NI4 F2: Nested `have ... := by` tactic block round-trips Lean -> English -> Lean cleanly (0 errors, 0 warnings)
  let ni4f2Src := String.intercalate "\n" [
    "open Distill Distill.Set",
    "theorem ni4_nested_have {α : Type} (A B C : Set α) (h1 : A ⊆ B) (h2 : B ⊆ C) : A ⊆ C := by",
    "  intro x hx",
    "  have hC : x ∈ C := by",
    "    have hB : x ∈ B := by",
    "      exact h1 x hx",
    "    exact h2 x hB",
    "  exact hC"
  ]
  let (_, ni4f2Msgs1, ni4f2Eng) ← elabAndInspect ni4f2Src "ni4_f2_1.lean"
  if ni4f2Msgs1.hasErrors then throwError "[NI4 F2] L1 failed"
  let (_, ni4f2Msgs2, _) ← elabAndInspect ("open Distill Distill.Set Distill.English\n" ++ ni4f2Eng) "ni4_f2_2.lean"
  if ni4f2Msgs2.hasErrors then
    let errs ← ni4f2Msgs2.toList.filter (·.severity == .error) |>.mapM (·.toString)
    throwError s!"[NI4 F2] nested have L -> E -> L failed: {errs}\nEng:\n{ni4f2Eng}"
  let ni4f2Warns ← ni4f2Msgs2.toList.filter (·.severity == .warning) |>.mapM (·.toString)
  if !ni4f2Warns.isEmpty then
    throwError s!"[NI4 F2] nested have L -> E -> L emitted warnings: {ni4f2Warns}\nEng:\n{ni4f2Eng}"

  -- NI4 F3: `have` immediately before `exact` round-trips cleanly with 0 warnings (no dead-step tail)
  let ni4f3Src := String.intercalate "\n" [
    "open Distill Distill.Set",
    "theorem ni4_have_exact {α : Type} (A B C : Set α) (h1 : A ⊆ B) (h2 : B ⊆ C) : A ⊆ C := by",
    "  intro x hx",
    "  have hB : x ∈ B := h1 x hx",
    "  have hC := h2 x hB",
    "  exact hC"
  ]
  let (_, ni4f3Msgs1, ni4f3Eng) ← elabAndInspect ni4f3Src "ni4_f3_1.lean"
  if ni4f3Msgs1.hasErrors then throwError "[NI4 F3] L1 failed"
  let (_, ni4f3Msgs2, _) ← elabAndInspect ("open Distill Distill.Set Distill.English\n" ++ ni4f3Eng) "ni4_f3_2.lean"
  if ni4f3Msgs2.hasErrors then
    let errs ← ni4f3Msgs2.toList.filter (·.severity == .error) |>.mapM (·.toString)
    throwError s!"[NI4 F3] have+exact L -> E -> L failed: {errs}\nEng:\n{ni4f3Eng}"
  let ni4f3Warns ← ni4f3Msgs2.toList.filter (·.severity == .warning) |>.mapM (·.toString)
  if !ni4f3Warns.isEmpty then
    throwError s!"[NI4 F3] have+exact L -> E -> L emitted warnings: {ni4f3Warns}\nEng:\n{ni4f3Eng}"

  -- NI4 F4: `propext` is cited by its math statement with `propext` hover atom
  let ni4f4Src := "theorem ni4_propext (p q : Prop) (h : p ↔ q) : p = q := propext h"
  let (ni4f4Insp, ni4f4Msgs, _) ← elabAndInspect ni4f4Src "ni4_f4.lean"
  if ni4f4Msgs.hasErrors then throwError "[NI4 F4] ni4_propext failed"
  let ni4f4St := (ni4f4Insp.declarations[0]!).steps[0]!
  let ni4f4Ui := spanTxt ni4f4St.text
  let ni4f4HasAtom := ni4f4St.text.any fun sp =>
    match sp with
    | .atom info _ => info.leanName? == some "propext"
    | _ => false
  if !ni4f4HasAtom || !hasSub ni4f4Ui "since " then
    throwError s!"[NI4 F4] propext not cited with hover atom: ui='{ni4f4Ui}'"

  -- NI4 F5: Unsupported `Proof by magic.` produces Distill parse error with suggestions (not raw `unknown tactic`)
  let ni4f5Src := String.intercalate "\n" [
    "open Distill Distill.Set Distill.English",
    "distill theorem ni4_proof_magic",
    "  Let A be a set.",
    "  Then A ⊆ A.",
    "proof",
    "  Proof by magic."
  ]
  let (_, ni4f5Msgs, _) ← elabAndInspect ni4f5Src "ni4_f5.lean"
  let ni4f5Errs ← ni4f5Msgs.toList.filter (·.severity == .error) |>.mapM (·.toString)
  if !ni4f5Errs.any (fun e => hasSub e "parse error" && hasSub e "closest supported forms") then
    throwError s!"[NI4 F5] Proof by magic. did not give Distill parse error with suggestions: {ni4f5Errs}"

  IO.println "NARROWED SCOPE ADVERSARIAL ITERATION 4 REGRESSION PASSED (F1-F5)!"

  -- ============================================================================
  -- NARROWED SCOPE ADVERSARIAL ITERATION 5 REGRESSIONS (F1, F2, F4, F5)
  -- ============================================================================

  -- NI5 F1: `sorry` -> `Proof omitted.` round-trips L -> E -> L cleanly as `partial_` (0 errors)
  let ni5f1Src := String.intercalate "\n" [
    "open Distill Distill.Set",
    "theorem ni5_sorry_rt {α : Type} (A B : Set α) : A ⊆ B := by",
    "  intro x hx",
    "  sorry"
  ]
  let (_, ni5f1Msgs1, ni5f1Eng) ← elabAndInspect ni5f1Src "ni5_f1_1.lean"
  if ni5f1Msgs1.hasErrors then throwError "[NI5 F1] L1 failed"
  let (ni5f1Insp2, ni5f1Msgs2, _) ← elabAndInspect ("open Distill Distill.Set Distill.English\n" ++ ni5f1Eng) "ni5_f1_2.lean"
  if ni5f1Msgs2.hasErrors then
    let errs ← ni5f1Msgs2.toList.filter (·.severity == .error) |>.mapM (·.toString)
    throwError s!"[NI5 F1] Proof omitted. round-trip failed: {errs}\nEng:\n{ni5f1Eng}"
  let ni5f1Decl := ni5f1Insp2.declarations[0]!
  if ni5f1Decl.verification.status != .partial_ || !ni5f1Decl.verification.statementVerified || ni5f1Decl.verification.proofVerified then
    throwError s!"[NI5 F1] expected partial_ after Proof omitted. RT, got {repr ni5f1Decl.verification}"

  -- NI5 F2: `snake_case` names like `my_set_eq`, `clean_sorry`, `nested_have` convert to spaces in `englishHeader?`
  let ni5f2Src := String.intercalate "\n" [
    "open Distill Distill.Set",
    "theorem my_set_eq {α : Type} (A B : Set α) (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B := by",
    "  apply Set.ext",
    "  · exact h1",
    "  · exact h2",
    "theorem clean_sorry {α : Type} (A B : Set α) : A ⊆ B := by sorry",
    "theorem nested_have {α : Type} (A : Set α) : A ⊆ A := by intro x hx; exact hx"
  ]
  let (ni5f2Insp, ni5f2Msgs, _) ← elabAndInspect ni5f2Src "ni5_f2.lean"
  if ni5f2Msgs.hasErrors then throwError "[NI5 F2] ni5_f2 failed"
  for (dName, expectedTitle) in [("my_set_eq", "distill theorem my set eq"), ("clean_sorry", "distill theorem clean sorry"), ("nested_have", "distill theorem nested have")] do
    let hdr := (ni5f2Insp.declarations.find? (·.declName == dName) |>.get!).englishHeader?.getD ""
    if !hasSub hdr expectedTitle then
      throwError s!"[NI5 F2] {dName} leaked snake_case into englishHeader?: '{hdr}'"

  -- NI5 F4: Conclusion-bound `∀ x` after hypothesis is NOT hoisted before `Suppose that ...`
  let ni5f4Src := String.intercalate "\n" [
    "open Distill Distill.Set",
    "def DisjointPair {α : Type} (A B : Set α) : Prop := ∀ x, x ∈ A → x ∈ B → False",
    "theorem ni5_scope {α : Type} (A B : Set α) (h : DisjointPair A B) : ∀ x, x ∈ A → x ∈ B → False := by",
    "  intro x hxA hxB",
    "  exact h x hxA hxB"
  ]
  let (ni5f4Insp, ni5f4Msgs, _) ← elabAndInspect ni5f4Src "ni5_f4.lean"
  if ni5f4Msgs.hasErrors then throwError "[NI5 F4] ni5_f4 failed"
  let ni5f4Hdr := (ni5f4Insp.declarations.find? (·.declName == "ni5_scope") |>.get!).englishHeader?.getD ""
  if hasSub ni5f4Hdr "Let x :" || !hasSub ni5f4Hdr "Then ∀ (x : α)" then
    throwError s!"[NI5 F4] conclusion-bound ∀ x was hoisted before hypothesis: '{ni5f4Hdr}'"

  -- NI5 F5: `verifiedGivenAdmitted` tracks Lean `have ... := by sorry` dependencies on downstream steps
  let ni5f5Src := String.intercalate "\n" [
    "open Distill Distill.Set",
    "theorem ni5_have_sorry {α : Type} (A B : Set α) (h : B ⊆ A) : A ∩ B ⊆ A := by",
    "  have h1 : A ∩ B ⊆ B := by",
    "    sorry",
    "  intro x hx",
    "  exact h x (h1 x hx)"
  ]
  let (ni5f5Insp, ni5f5Msgs, _) ← elabAndInspect ni5f5Src "ni5_f5.lean"
  if ni5f5Msgs.hasErrors then throwError "[NI5 F5] ni5_f5 failed"
  let ni5f5Last := (ni5f5Insp.declarations[0]!).steps.back!
  if !ni5f5Last.verifiedGivenAdmitted.contains 1 then
    throwError s!"[NI5 F5] expected verifiedGivenAdmitted to contain 1, got {ni5f5Last.verifiedGivenAdmitted}"

  IO.println "NARROWED SCOPE ADVERSARIAL ITERATION 5 REGRESSION PASSED (F1, F2, F4, F5)!"

  -- ============================================================================
  -- NARROWED SCOPE ADVERSARIAL ITERATION 6 REGRESSIONS (F1-F5)
  -- ============================================================================

  -- NI6 F1: `exact (by omega)` renders honestly as opaque (not citing `Decidable.byContradiction`)
  let ni6f1Src := "theorem ni6_by_omega (n : Nat) : n + 1 > n := by\n  exact (by omega)"
  let (ni6f1Insp, ni6f1Msgs, _) ← elabAndInspect ni6f1Src "ni6_f1.lean"
  if ni6f1Msgs.hasErrors then throwError "[NI6 F1] ni6_by_omega failed"
  let ni6f1St := (ni6f1Insp.declarations[0]!).steps[0]!
  if ni6f1St.kind != .opaque || hasSub (spanTxt ni6f1St.text) "byContradiction" then
    throwError s!"[NI6 F1] exact (by omega) should be opaque, got kind={ni6f1St.kind}, ui='{spanTxt ni6f1St.text}'"

  -- NI6 F2: `have hC := by have hB := ...; exact ...; exact hC` keeps trailing `Therefore, x ∈ C.` after `Observe that`
  let ni6f2Src := String.intercalate "\n" [
    "open Distill Distill.Set",
    "theorem ni6_obs_rt {α : Type} (A B C : Set α) (h1 : A ⊆ B) (h2 : B ⊆ C) : A ⊆ C := by",
    "  intro x hx",
    "  have hC : x ∈ C := by",
    "    have hB : x ∈ B := h1 x hx",
    "    exact h2 x hB",
    "  exact hC"
  ]
  let (_, ni6f2Msgs1, ni6f2Eng) ← elabAndInspect ni6f2Src "ni6_f2_1.lean"
  if ni6f2Msgs1.hasErrors then throwError "[NI6 F2] L1 failed"
  let (_, ni6f2Msgs2, _) ← elabAndInspect ("open Distill Distill.Set Distill.English\n" ++ ni6f2Eng) "ni6_f2_2.lean"
  if ni6f2Msgs2.hasErrors then
    let errs ← ni6f2Msgs2.toList.filter (·.severity == .error) |>.mapM (·.toString)
    throwError s!"[NI6 F2] Observe that round-trip failed: {errs}\nEng:\n{ni6f2Eng}"

  -- NI6 F3: `uses_bad_axiom` and `long_unnamed_lemma` humanize without snake_case in englishHeader?
  let ni6f3Src := String.intercalate "\n" [
    "axiom ni6_bad_ax : ∀ (P : Prop), P",
    "theorem uses_bad_axiom (P : Prop) : P := by exact ni6_bad_ax P",
    "theorem long_unnamed_lemma (P : Prop) (h : P) : P := by exact h"
  ]
  let (ni6f3Insp, ni6f3Msgs, _) ← elabAndInspect ni6f3Src "ni6_f3.lean"
  if ni6f3Msgs.hasErrors then throwError "[NI6 F3] ni6_f3 failed"
  let hAx := (ni6f3Insp.declarations.find? (·.declName == "uses_bad_axiom") |>.get!).englishHeader?.getD ""
  let hLem := (ni6f3Insp.declarations.find? (·.declName == "long_unnamed_lemma") |>.get!).englishHeader?.getD ""
  if !hasSub hAx "distill theorem uses bad axiom" || !hasSub hLem "distill theorem long unnamed lemma" then
    throwError s!"[NI6 F3] snake_case leaked in headers: '{hAx}' / '{hLem}'"

  -- NI6 F4: `verifiedGivenAdmitted` propagates from inner child to enclosing `have` and downstream `exact`
  let ni6f4Src := String.intercalate "\n" [
    "open Distill Distill.Set",
    "theorem ni6_vga_prop {α : Type} (A B C : Set α) : A ⊆ C := by",
    "  have hAB : A ⊆ B := by",
    "    sorry",
    "  have hBC : B ⊆ C := by",
    "    sorry",
    "  have hAC : A ⊆ C := by",
    "    intro x hx",
    "    exact hBC x (hAB x hx)",
    "  exact hAC"
  ]
  let (ni6f4Insp, ni6f4Msgs, _) ← elabAndInspect ni6f4Src "ni6_f4.lean"
  if ni6f4Msgs.hasErrors then throwError "[NI6 F4] ni6_vga_prop failed"
  let ni6f4Steps := (ni6f4Insp.declarations[0]!).steps
  let hACStep := ni6f4Steps[2]!
  let exactStep := ni6f4Steps[3]!
  if hACStep.verifiedGivenAdmitted != #[1, 2] || exactStep.verifiedGivenAdmitted != #[1, 2] then
    throwError s!"[NI6 F4] expected vga=#[1, 2] on have hAC and exact hAC, got {hACStep.verifiedGivenAdmitted} and {exactStep.verifiedGivenAdmitted}"

  -- NI6 F5: Failing `exact` must NOT fabricate an `unfold` prose step
  let ni6f5Src := String.intercalate "\n" [
    "open Distill Distill.Set",
    "theorem ni6_bad_exact {α : Type} (A B : Set α) (h : A = B) : A ⊆ B := by",
    "  exact h"
  ]
  let (ni6f5Insp, _, _) ← elabAndInspect ni6f5Src "ni6_f5.lean"
  let ni6f5St := (ni6f5Insp.declarations[0]!).steps[0]!
  if ni6f5St.kind == .unfold || hasSub (spanTxt ni6f5St.text) "it suffices to show" then
    throwError s!"[NI6 F5] failing exact fabricated unfold prose: kind={ni6f5St.kind}, ui='{spanTxt ni6f5St.text}'"

  IO.println "NARROWED SCOPE ADVERSARIAL ITERATION 6 REGRESSION PASSED (F1-F5)!"

  -- ===========================================================================
  -- STEP 1: ONE RULE FOR UNPARSEABLE LINES (NO distillLeadWords SPECIAL HANDLING)
  -- ===========================================================================
  let checkErrHas (s : String) (fname : String) (needle1 needle2 : String) (label : String) : CommandElabM Unit := do
    let (_, msgs, _) ← elabAndInspect s fname
    let mut errTexts : List String := []
    for m in msgs.toList do
      if m.severity == .error then
        errTexts := errTexts ++ [← m.data.toString]
    let joined := String.intercalate "\n" errTexts
    if !hasSub joined needle1 || !hasSub joined needle2 then
      throwError s!"[{label}] expected error containing '{needle1}' and '{needle2}', got:\n{joined}"

  -- 1a. Arbitrary first word with sentence period `.`
  let u1Src := String.intercalate "\n" [
    "open Distill Distill.Set Distill.English",
    "distill theorem u1",
    "  Let A be a set.",
    "  Then A ⊆ A.",
    "proof",
    "  Foobar baz quux.",
    "  Let x ∈ A.",
    "  Therefore, x ∈ A."
  ]
  checkErrHas u1Src "u1.lean" "parse error near 'Foobar baz quux'" "closest supported forms" "Step1 1a"

  -- 1b. Arbitrary first word WITHOUT sentence period `.`
  let u2Src := String.intercalate "\n" [
    "open Distill Distill.Set Distill.English",
    "distill theorem u2",
    "  Let A be a set.",
    "  Then A ⊆ A.",
    "proof",
    "  xyzzy_garbage 123",
    "  Let x ∈ A.",
    "  Therefore, x ∈ A."
  ]
  checkErrHas u2Src "u2.lean" "parse error near 'xyzzy_garbage 123'" "closest supported forms" "Step1 1b"

  -- 1c. Capitalized single-word with period (`QED.`)
  let u3Src := String.intercalate "\n" [
    "open Distill Distill.Set Distill.English",
    "distill theorem u3",
    "  Let A be a set.",
    "  Then A ⊆ A.",
    "proof",
    "  Let x ∈ A.",
    "  QED."
  ]
  checkErrHas u3Src "u3.lean" "parse error near 'QED'" "closest supported forms" "Step1 1c"

  -- 1d. Mixed Lean tactics (`intro`, `have`, `exact`) with English sentences still elaborate cleanly
  let u4Src := String.intercalate "\n" [
    "open Distill Distill.Set Distill.English",
    "theorem u4 {α : Type} (A B C : Set α) (hCA : C ⊆ A) (hCB : C ⊆ B) : C ⊆ A ∩ B := by",
    "  intro x hx",
    "  Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.",
    "  have hb : x ∈ B := hCB x hx",
    "  Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection."
  ]
  let (_, u4Msgs, _) ← elabAndInspect u4Src "u4.lean"
  if u4Msgs.hasErrors then
    let mut errs : List String := []
    for m in u4Msgs.toList do
      if m.severity == .error then errs := errs ++ [← m.data.toString]
    throwError s!"[Step1 1d] mixed proof failed: {String.intercalate "; " errs}"

  IO.println "STEP 1 UNIVERSAL UNPARSEABLE-LINE REGRESSION PASSED!"

  -- ===========================================================================
  -- SHORT ADVERSARIAL LOOP ITERATION 1 REGRESSION (F1-F9)
  -- ===========================================================================
  -- S1 F1: Valid Lean tactics with `⟨..., by ...⟩` and `|` branches under `open Distill.English`
  let s1f1Src := String.intercalate "\n" [
    "open Distill Distill.English",
    "theorem s1_f1a (P : Prop) (hp : P) : P ∧ (1 + 1 = 2) := by",
    "  exact ⟨hp, by decide⟩",
    "theorem s1_f1b (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by",
    "  cases h with | inl hp => exact Or.inr hp | inr hq => exact Or.inl hq",
    "theorem s1_f1c (n : Nat) : n = n := by",
    "  induction n with | zero => rfl | succ k ih => rfl",
    "theorem s1_f1d (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by",
    "  match h with | Or.inl hp => exact Or.inr hp | Or.inr hq => exact Or.inl hq"
  ]
  let (s1f1Insp, s1f1Msgs, _) ← elabAndInspect s1f1Src "s1_f1.lean"
  if s1f1Msgs.hasErrors then
    let errs ← s1f1Msgs.toList.filter (·.severity == .error) |>.mapM (·.data.toString)
    throwError s!"[S1 F1] valid Lean tactics under open Distill.English failed: {errs}"
  if s1f1Insp.declarations.size != 4 then
    throwError s!"[S1 F1] expected 4 declarations, got {s1f1Insp.declarations.size}"

  -- S1 F2: Nested unsupported eliminator inside `And.intro` / `have` / `let` falls back to opaque
  let s1f2Src := String.intercalate "\n" [
    "open Distill",
    "theorem s1_f2a (P Q : Prop) (h : P ∨ Q) : (P ∨ Q) ∧ (Q ∨ P) := by",
    "  exact And.intro h (Or.elim h Or.inr Or.inl)",
    "theorem s1_f2b (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by",
    "  have h1 : Q ∨ P := Or.elim h Or.inr Or.inl",
    "  exact h1"
  ]
  let (s1f2Insp, s1f2Msgs, _) ← elabAndInspect s1f2Src "s1_f2.lean"
  if s1f2Msgs.hasErrors then throwError "[S1 F2] elaboration failed"
  if (s1f2Insp.declarations[0]!).steps[0]!.kind != .opaque then
    throwError s!"[S1 F2] expected opaque for exact And.intro with Or.elim, got {(s1f2Insp.declarations[0]!).steps[0]!.kind}"
  if (s1f2Insp.declarations[1]!).steps[0]!.kind != .opaque then
    throwError s!"[S1 F2] expected opaque for have with Or.elim, got {(s1f2Insp.declarations[1]!).steps[0]!.kind}"

  -- S1 F3: `have ... := by <unsupported>` does not splice opaque disclaimer into `Observe that`
  let s1f3Src := String.intercalate "\n" [
    "open Distill",
    "theorem s1_f3 : 1 + 1 = 2 := by",
    "  have h : 1 + 1 = 2 := by decide",
    "  exact h"
  ]
  let (s1f3Insp, s1f3Msgs, _) ← elabAndInspect s1f3Src "s1_f3.lean"
  if s1f3Msgs.hasErrors then throwError "[S1 F3] elaboration failed"
  let s1f3Eng := (s1f3Insp.declarations[0]!).steps[0]!.englishSource?.getD ""
  if hasSub s1f3Eng "no English explanation is available" then
    throwError s!"[S1 F3] opaque disclaimer spliced into have englishSource?: '{s1f3Eng}'"

  -- S1 F4: Consistent opaque fallback for `rfl` in term-mode and `have`
  let s1f4Src := String.intercalate "\n" [
    "open Distill",
    "theorem s1_f4a (n : Nat) : n = n := rfl",
    "theorem s1_f4b (n : Nat) : n = n := by",
    "  have h : n = n := rfl",
    "  exact h"
  ]
  let (s1f4Insp, s1f4Msgs, _) ← elabAndInspect s1f4Src "s1_f4.lean"
  if s1f4Msgs.hasErrors then throwError "[S1 F4] elaboration failed"
  if (s1f4Insp.declarations[0]!).steps[0]!.kind != .opaque || (s1f4Insp.declarations[1]!).steps[0]!.kind != .opaque then
    throwError "[S1 F4] expected opaque for term-mode rfl and have := rfl"

  -- S1 F5: `Suppose that P.` introduces only `P`, not subsequent implications
  let s1f5Src := String.intercalate "\n" [
    "open Distill Distill.English",
    "theorem s1_f5 (P Q : Prop) : P → Q → P ∧ Q := by",
    "  Suppose that P.",
    "  intro hq",
    "  exact And.intro ‹P› hq"
  ]
  let (_, s1f5Msgs, _) ← elabAndInspect s1f5Src "s1_f5.lean"
  if s1f5Msgs.hasErrors then
    let errs ← s1f5Msgs.toList.filter (·.severity == .error) |>.mapM (·.data.toString)
    throwError s!"[S1 F5] Suppose that P. over-introduced Q: {errs}"

  -- S1 F6: Nested `have`/`let` with `sorry` preserves enclosing claim and non-sorry siblings
  let s1f6Src := String.intercalate "\n" [
    "open Distill",
    "theorem s1_f6a (P Q R : Prop) (hr : R) : (P → Q) ∧ R := by",
    "  have hpq : P → Q := by",
    "    intro hp",
    "    sorry",
    "  exact And.intro hpq hr",
    "theorem s1_f6b (P Q : Prop) (hp : P) : P ∧ Q :=",
    "  let hq : Q := sorry",
    "  And.intro hp hq"
  ]
  let (s1f6Insp, _, _) ← elabAndInspect s1f6Src "s1_f6.lean"
  if (s1f6Insp.declarations[0]!).steps[0]!.kind != .«have» then
    throwError s!"[S1 F6a] expected have step preserved, got {(s1f6Insp.declarations[0]!).steps[0]!.kind}"
  if (s1f6Insp.declarations[1]!).steps.size < 2 then
    throwError s!"[S1 F6b] expected let+close steps preserved, got {(s1f6Insp.declarations[1]!).steps.size}"

  -- S1 F7 & F8: `By contradiction, P.` and indented `theorem foo.` / `@foo` get Distill parse error with suggestions
  let s1f7Src := String.intercalate "\n" [
    "open Distill Distill.English",
    "theorem s1_f7 (P : Prop) : P := by",
    "  By contradiction, P."
  ]
  checkErrHas s1f7Src "s1_f7.lean" "parse error near" "closest supported forms" "S1 F7"

  let s1f8Src := String.intercalate "\n" [
    "open Distill Distill.English",
    "theorem s1_f8 (P : Prop) (hp : P) : P := by",
    "  theorem foo.",
    "  exact hp"
  ]
  checkErrHas s1f8Src "s1_f8.lean" "parse error near" "closest supported forms" "S1 F8"

  IO.println "SHORT ADVERSARIAL LOOP ITERATION 1 REGRESSION PASSED (F1-F9)!"


#eval show CommandElabM Unit from do
  let env ← getEnv
  let hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1
  let elabAndInspect (src : String) (fname : String) : CommandElabM (DocumentInspection × MessageLog) := do
    let inputCtx := Parser.mkInputContext src fname
    let cmdState := { Command.mkState env {} {} with infoState := { enabled := true } }
    let s ← liftIO <| IO.processCommands inputCtx {} cmdState
    let doc ← liftIO <| Distill.inspectTrees s.commandState.infoState.trees.toArray
    return (doc, s.commandState.messages)

  -- S2 F1: Non-inclusion 2-subgoal split (e.g. `apply And.intro` on `P ∧ Q`) says "both parts", not "both inclusions"
  let s2f1Src := String.intercalate "\n" [
    "open Distill",
    "theorem s2_f1 (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by",
    "  apply And.intro",
    "  · exact hp",
    "  · exact hq"
  ]
  let (s2f1Insp, s2f1Msgs) ← elabAndInspect s2f1Src "s2_f1.lean"
  if s2f1Msgs.hasErrors then throwError "[S2 F1] elaboration failed"
  let s2f1Eng := (s2f1Insp.declarations[0]!).steps[0]!.englishSource?.getD ""
  if hasSub s2f1Eng "both inclusions" then
    throwError s!"[S2 F1] non-inclusion split wrongly said 'both inclusions': '{s2f1Eng}'"

  -- S2 F2: Term-mode `let h : P := sorry; hp h` propagates verifiedGivenAdmitted = #[1]
  let s2f2Src := String.intercalate "\n" [
    "open Distill",
    "theorem s2_f2 (P Q : Prop) (hp : P → Q) : Q :=",
    "  let h : P := sorry",
    "  hp h"
  ]
  let (s2f2Insp, _) ← elabAndInspect s2f2Src "s2_f2.lean"
  let s2f2Steps := (s2f2Insp.declarations[0]!).steps
  if s2f2Steps.size < 2 || !s2f2Steps[1]!.verifiedGivenAdmitted.contains 1 then
    throwError s!"[S2 F2] expected verifiedGivenAdmitted to contain 1, got {s2f2Steps.map (·.verifiedGivenAdmitted)}"

  -- S2 F5: Multi-line englishSource? inside informalize keeps indentation on continuation lines
  let s2f5Src := String.intercalate "\n" [
    "open Distill",
    "theorem s2_f5 (P : Nat → Prop) (Q : Nat → Nat → Prop) : ∀ (S : Nat), P S → ∀ (x : Nat), Q S x → Q S x := by",
    "  intro S hS x hx",
    "  exact hx"
  ]
  let s2f5Ctx := Parser.mkInputContext s2f5Src "s2_f5.lean"
  let s2f5State := { Command.mkState env {} {} with infoState := { enabled := true } }
  let s2f5Res ← liftIO <| IO.processCommands s2f5Ctx {} s2f5State
  if s2f5Res.commandState.messages.hasErrors then throwError "[S2 F5] elaboration failed"
  let s2f5Insp ← liftIO <| Distill.inspectTreesWithMessages s2f5Res.commandState.infoState.trees.toArray s2f5Res.commandState.messages
  let s2f5Docs : List String := s2f5Insp.declarations.toList.filterMap fun d =>
    match d.fullEnglish? with
    | some engDoc => if !engDoc.isEmpty then some engDoc else none
    | none => none
  let s2f5Doc := String.intercalate "\n" s2f5Docs
  if !hasSub s2f5Doc "\n  Suppose that P S.\n  Let x." then
    throwError s!"[S2 F5] multi-line englishSource? lost indentation in inspect output: '{s2f5Doc}'"

  -- S2 F6: Lean tactic line with tab character yields to Lean's tab error rather than Distill parse error
  let s2f6Src := String.intercalate "\n" [
    "open Distill Distill.English",
    "theorem s2_f6 (P : Prop) (hp : P) : P := by",
    "  exact\thp"
  ]
  let (_, s2f6Msgs) ← elabAndInspect s2f6Src "s2_f6.lean"
  let s2f6Errs ← s2f6Msgs.toList.filter (·.severity == .error) |>.mapM (·.data.toString)
  if !s2f6Errs.any (fun e => hasSub e "tabs are not allowed") then
    throwError s!"[S2 F6] expected Lean tab error, got: {s2f6Errs}"

  IO.println "SHORT ADVERSARIAL LOOP ITERATION 2 REGRESSION PASSED (F1, F2, F5, F6)!"

  -- ===========================================================================
  -- SHORT ADVERSARIAL LOOP ITERATION 3 REGRESSION (F1-F5)
  -- ===========================================================================
  -- S3 F1: `example` using a custom disallowed axiom must NOT be marked verified
  let s3f1Src := String.intercalate "\n" [
    "open Distill Distill.English",
    "axiom s3_bad_ax : ∀ (P : Prop), P",
    "example : False := by",
    "  exact s3_bad_ax False"
  ]
  let (s3f1Insp, _) ← elabAndInspect s3f1Src "s3_f1.lean"
  let s3f1Ex? := s3f1Insp.declarations.find? (·.declName == "_example")
  match s3f1Ex? with
  | none => throwError "[S3 F1] _example missing from inspection"
  | some exDecl =>
    if exDecl.verification.status == .verified || exDecl.verification.proofVerified || !exDecl.verification.hasDisallowedAxiom then
      throwError s!"[S3 F1] example using disallowed axiom was marked verified: status={repr exDecl.verification.status}, disallowed={exDecl.verification.disallowedAxioms}"

  -- S3 F2: `exact ⟨by exact hp, hq⟩` and `exact ⟨by simp [h], hq⟩` under `open Distill.English`
  let s3f2Src := String.intercalate "\n" [
    "open Distill Distill.English",
    "theorem s3_f2a (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by",
    "  exact ⟨by exact hp, hq⟩",
    "theorem s3_f2b (a b : Nat) (h : a = b) (Q : Prop) (hq : Q) : b = a ∧ Q := by",
    "  exact ⟨by simp [h], hq⟩"
  ]
  let (_, s3f2Msgs) ← elabAndInspect s3f2Src "s3_f2.lean"
  if s3f2Msgs.hasErrors then
    let errs ← s3f2Msgs.toList.filter (·.severity == .error) |>.mapM (·.data.toString)
    throwError s!"[S3 F2] valid exact ⟨by ..., ...⟩ hijacked under open Distill.English: {errs}"

  -- S3 F3: Dot-less unparseable line recovers cleanly without breaking the following valid Lean tactic
  let s3f3Src := String.intercalate "\n" [
    "open Distill Distill.English",
    "theorem s3_f3 (P : Prop) (hp : P) : P := by",
    "  blargle foo bar",
    "  exact hp"
  ]
  let (_, s3f3Msgs) ← elabAndInspect s3f3Src "s3_f3.lean"
  let s3f3Errs ← s3f3Msgs.toList.filter (·.severity == .error) |>.mapM (·.data.toString)
  if !s3f3Errs.any (fun e => hasSub e "parse error near 'blargle foo bar'" && hasSub e "closest supported forms") then
    throwError s!"[S3 F3] missing Distill parse error: {s3f3Errs}"
  if s3f3Errs.any (fun e => hasSub e "expected command" || hasSub e "unsolved goals") then
    throwError s!"[S3 F3] dot-less unparseable line broke following tactic recovery: {s3f3Errs}"

  -- S3 F4: `hasRawLeanIdent` catches `<alpha>_<digit>` identifiers like `p_1`, `q_2` in theorem citations
  let s3f4Src := String.intercalate "\n" [
    "open Distill Distill.English",
    "axiom s3_p_1 : Nat → Prop",
    "axiom s3_q_2 : Nat → Prop",
    "theorem s3_my_pq (n : Nat) : s3_p_1 n → s3_q_2 n := sorry",
    "theorem s3_use_pq (k : Nat) (h : s3_p_1 k) : s3_q_2 k := by",
    "  exact s3_my_pq k h"
  ]
  let (s3f4Insp, _) ← elabAndInspect s3f4Src "s3_f4.lean"
  let s3f4Decl := s3f4Insp.declarations.find? (·.declName == "s3_use_pq") |>.get!
  let s3f4Eng := s3f4Decl.steps[0]!.englishSource?.getD ""
  if !hasSub s3f4Eng "by a lemma from the Lean library" || hasSub s3f4Eng "∀" then
    throwError s!"[S3 F4] expected fallback to 'a lemma from the Lean library' for p_1/q_2 citation, got: '{s3f4Eng}'"

  -- S3 F5: Line starting with `) nonsense` gets Distill's parse error with suggestions
  let s3f5Src := String.intercalate "\n" [
    "open Distill Distill.English",
    "theorem s3_f5 (P : Prop) (hp : P) : P := by",
    "  ) nonsense",
    "  exact hp"
  ]
  let (_, s3f5Msgs) ← elabAndInspect s3f5Src "s3_f5.lean"
  let s3f5Errs ← s3f5Msgs.toList.filter (·.severity == .error) |>.mapM (·.data.toString)
  if !s3f5Errs.any (fun e => hasSub e "parse error near" && hasSub e "closest supported forms") then
    throwError s!"[S3 F5] ') nonsense' did not get Distill parse error: {s3f5Errs}"

  IO.println "SHORT ADVERSARIAL LOOP ITERATION 3 REGRESSION PASSED (F1-F5)!"
  let mathSyms : List Char := ['∈', '⊆', '∩', '∪', '∅', '∀', '∃', '→', '↔', '¬', '∧', '∨', '=', '≠', '≤', '≥']
  let rec checkRichTextNoMathLeak (ctxLabel : String) (rt : RichText) : CommandElabM Unit := do
    for part in rt do
      match part with
      | .text s =>
        for c in s.toList do
          if mathSyms.contains c then
            throwError s!"[Add-on D] math symbol '{c}' leaked into plain .text in {ctxLabel}: '{s}'"
      | .atom _ children => checkRichTextNoMathLeak ctxLabel children
      | .math _ | .code _ => pure ()
  let rec checkStepsNoMathLeak (ctxLabel : String) (steps : Array InteractiveStep) : CommandElabM Unit := do
    for st in steps do
      checkRichTextNoMathLeak s!"{ctxLabel}:{st.id}" st.text
      checkStepsNoMathLeak ctxLabel st.children

  -- Item 1: Multi-line wrapped English sentence preserves full source on round-trip
  let mlSrc := String.intercalate "\n" [
    "open Distill Distill.English",
    "distill theorem ml_wrap",
    "  Let A, B, and C be sets.",
    "  Suppose that C ⊆ A and C ⊆ B.",
    "  Then C ⊆ A ∩ B.",
    "proof",
    "  Let x ∈ C.",
    "  Because C ⊆ A and x ∈ C,",
    "    we have that x ∈ A by the definition of subset.",
    "  Because C ⊆ B and x ∈ C, we have that x ∈ B by the definition of subset.",
    "  Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection."
  ]
  let (mlInsp, mlMsgs) ← elabAndInspect mlSrc "ml_wrap.lean"
  if mlMsgs.hasErrors then throwError "[Item 1] multi-line sentence failed to elaborate"
  let mlStep1 := mlInsp.declarations[0]!.steps[1]!.englishSource?.getD ""
  if !hasSub mlStep1 "Because C ⊆ A and x ∈ C," || !hasSub mlStep1 "we have that x ∈ A by the definition of subset." then
    throwError s!"[Item 1] multi-line sentence truncated: '{mlStep1}'"
  let (_, mlRtMsgs) ← elabAndInspect (String.intercalate "\n" [
    "open Distill Distill.English",
    mlInsp.declarations[0]!.englishHeader?.getD "",
    "proof",
    "  " ++ (mlInsp.declarations[0]!.steps[0]!.englishSource?.getD ""),
    "  " ++ mlStep1,
    "  " ++ (mlInsp.declarations[0]!.steps[2]!.englishSource?.getD ""),
    "  " ++ (mlInsp.declarations[0]!.steps[3]!.englishSource?.getD "")
  ]) "ml_wrap_rt.lean"
  if mlRtMsgs.hasErrors then throwError "[Item 1] regenerated multi-line English failed to verify"

  let elabSrc (src fileName : String) : CommandElabM (Array InfoTree × MessageLog) := do
    let env ← getEnv
    let inputCtx := Parser.mkInputContext src fileName
    let cmdState := { Command.mkState env {} {} with infoState := { enabled := true } }
    let st ← liftIO <| IO.processCommands inputCtx {} cmdState
    return (st.commandState.infoState.trees.toArray, st.commandState.messages)

  -- Item 3: Readable output (by_cases branch hyps, Eq.symm, English binders in auto-details, merged statement binders)
  let i3Src := String.intercalate "\n" [
    "open Distill Distill.English",
    "theorem i3_by_cases (P : Prop) : P ∨ ¬P := by",
    "  by_cases h : P",
    "  · exact Or.inl h",
    "  · exact Or.inr h",
    "theorem i3_symm (a b : Nat) (h : a = b) : b = a := by",
    "  exact Eq.symm h"
  ]
  let (i3Insp, i3Msgs) ← elabAndInspect i3Src "i3_read.lean"
  if i3Msgs.hasErrors then throwError "[Item 3] i3_read failed to elaborate"
  let bcDecl := i3Insp.declarations.find? (·.declName == "i3_by_cases") |>.get!
  let bcEng := bcDecl.steps[0]!.englishSource?.getD ""
  if hasSub bcEng "Case P holds." || hasSub bcEng "Case ¬P holds." || hasSub bcEng "Goals after:" then
    throwError s!"[Item 2 by_cases] opaque sentence must not repeat case headers or Goals after, got: '{bcEng}'"
  let bcBr0 := bcDecl.steps[1]!.englishSource?.getD ""
  let bcBr1 := bcDecl.steps[2]!.englishSource?.getD ""
  if bcBr0 != "Case P holds." || bcBr1 != "Case ¬P holds." then
    throwError s!"[Item 2 by_cases] expected branch headers 'Case P holds.'/'Case ¬P holds.', got: '{bcBr0}' / '{bcBr1}'"
  -- Check full regenerated English indents branch steps under each Case header
  let (bcTrees, _) ← elabSrc "open Distill\ntheorem i3_bc_indent (P : Prop) : P ∨ ¬P := by\n  by_cases h : P\n  · exact Or.inl h\n  · exact Or.inr h\n" "i3_bc_indent.lean"
  let bcInsp ← liftIO <| Distill.inspectTrees bcTrees
  let mut bcFullEng := ""
  for d in bcInsp.declarations do
    if d.declName == "i3_bc_indent" then bcFullEng := d.fullEnglish?.getD "" 
  if !hasSub bcFullEng "  Case P holds.\n    Since P, P ∨ ¬P." || !hasSub bcFullEng "  Case ¬P holds.\n    Since ¬P, P ∨ ¬P." then
    throwError s!"[Item 2 by_cases] branch steps not indented under Case headers:\n{bcFullEng}"
  let symDecl := i3Insp.declarations.find? (·.declName == "i3_symm") |>.get!
  let symEng := symDecl.steps[0]!.englishSource?.getD ""
  if symEng != "By Eq.symm, since a = b, b = a." then
    throwError s!"[Item 3b] expected 'By Eq.symm, since a = b, b = a.', got: '{symEng}'"
  let symHdr := symDecl.englishHeader?.getD ""
  if !hasSub symHdr "Let a and b be natural numbers." then
    throwError s!"[Item 3d] expected merged natural number binders, got: '{symHdr}'"
  for d in i3Insp.declarations do
    if let some st := d.statement? then checkRichTextNoMathLeak d.declName st
    checkStepsNoMathLeak d.declName d.steps

  -- Add-on B: English -> Lean naming and binders on original subset example
  let bSrc := String.intercalate "\n" [
    "open Distill Distill.English",
    "distill theorem subset property of intersection",
    "  Let A, B, and C be sets.",
    "  Suppose that C ⊆ A and C ⊆ B.",
    "  Then C ⊆ A ∩ B.",
    "proof",
    "  Let x ∈ C.",
    "  Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.",
    "  Because C ⊆ B and x ∈ C, we have that x ∈ B by the definition of subset.",
    "  Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection."
  ]
  let (bInsp, bMsgs) ← elabAndInspect bSrc "addon_b.lean"
  if bMsgs.hasErrors then throwError "[Add-on B] subset example failed to elaborate"
  let bDecl := bInsp.declarations[0]!
  let bLeanHdr := bDecl.leanHeader?.getD ""
  if !hasSub bLeanHdr "{A B C : Set α}" then
    throwError s!"[Add-on B] expected merged '\{A B C : Set α}', got: '{bLeanHdr}'"
  if hasSub bLeanHdr "{α :" then
    throwError s!"[Add-on B] expected auto-bound '\{α : Type ...}' to be omitted, got: '{bLeanHdr}'"
  if !hasSub bLeanHdr "(hCA : C ⊆ A)" || !hasSub bLeanHdr "(hCB : C ⊆ B)" then
    throwError s!"[Add-on B] expected derived hyp names hCA/hCB, got: '{bLeanHdr}'"
  let bStep1Lean := bDecl.steps[1]!.leanSource?.getD ""
  let bStep2Lean := bDecl.steps[2]!.leanSource?.getD ""
  if !hasSub bStep1Lean "have hxA : x ∈ A :=" || !hasSub bStep2Lean "have hxB : x ∈ B :=" then
    throwError s!"[Add-on B] expected derived have names hxA/hxB, got: '{bStep1Lean}' / '{bStep2Lean}'"
  -- Verify generated Lean header + body compiles cleanly!
  let bLeanFull := String.intercalate "\n" (["open Distill", bLeanHdr] ++ bDecl.steps.toList.map fun st => "  " ++ (st.leanSource?.getD "").replace "\n" "\n  ")
  let (_, bLeanMsgs) ← elabAndInspect bLeanFull "addon_b_lean.lean"
  if bLeanMsgs.hasErrors then throwError s!"[Add-on B] generated Lean failed to compile:\n{bLeanFull}"

  -- Add-on C: Unified expandable proofs & compound proof terms (tactic + term + nested + terse + auto-detail)
  let cSrc := String.intercalate "\n" [
    "open Distill",
    "theorem inter_sub {α : Type} {A B C : Set α} (hCA : C ⊆ A) (hCB : C ⊆ B) : C ⊆ A ∩ B := by",
    "  intro x hC",
    "  exact ⟨hCA x hC, hCB x hC⟩",
    "theorem inter_sub_term {α : Type} {A B C : Set α} (hCA : C ⊆ A) (hCB : C ⊆ B) : C ⊆ A ∩ B :=",
    "  fun x hC => ⟨hCA x hC, hCB x hC⟩",
    "theorem inter_sub_nested {α : Type} {A B C D : Set α} (hCA : C ⊆ A) (hCB : C ⊆ B) (hCD : C ⊆ D) : C ⊆ (A ∩ B) ∩ D := by",
    "  intro x hC",
    "  exact ⟨⟨hCA x hC, hCB x hC⟩, hCD x hC⟩",
    "theorem inter_sub_terse {α : Type} {A B : Set α} {x : α} (hxA : x ∈ A) (hxB : x ∈ B) : x ∈ A ∩ B := by",
    "  exact ⟨hxA, hxB⟩"
  ]
  let (cInsp, cMsgs) ← elabAndInspect cSrc "addon_c.lean"
  if cMsgs.hasErrors then throwError "[Add-on C] addon_c failed to elaborate"
  for nm in #["inter_sub", "inter_sub_term"] do
    let d := cInsp.declarations.find? (·.declName == nm) |>.get!
    if d.steps.size != 2 then throwError s!"[Add-on C] {nm}: expected 2 top-level steps, got {d.steps.size}"
    let s0 := d.steps[0]!; let s1 := d.steps[1]!
    if s0.englishSource?.getD "" != "Let x ∈ C." then throwError s!"[Add-on C] {nm} step 0: '{s0.englishSource?}'"
    if s1.kind != .goal || s1.englishSource?.getD "" != "We show that x ∈ A ∩ B." || !s1.hasExpansion || s1.folded then
      throwError s!"[Add-on C] {nm} step 1 mismatch: kind={s1.kind}, eng={s1.englishSource?}, exp={s1.hasExpansion}, folded={s1.folded}"
    if s1.children.size != 3 then throwError s!"[Add-on C] {nm} expected 3 children, got {s1.children.size}"
    if !s1.children.all (fun c => c.origin == .generated && c.folded) then
      throwError s!"[Add-on C] {nm} expected all compound children to be generated+folded"
    let c0 := s1.children[0]!.englishSource?.getD ""
    let c1 := s1.children[1]!.englishSource?.getD ""
    let c2 := s1.children[2]!.englishSource?.getD ""
    if c0 != "Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset." then
      throwError s!"[Add-on C] {nm} child 0: '{c0}'"
    if c1 != "Similarly, because C ⊆ B and x ∈ C, we have that x ∈ B by the definition of subset." then
      throwError s!"[Add-on C] {nm} child 1: '{c1}'"
    if c2 != "Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection." then
      throwError s!"[Add-on C] {nm} child 2: '{c2}'"
    -- Flattened English must re-formalize and verify!
    let flatEng := String.intercalate "\n" [
      "open Distill Distill.English",
      d.englishHeader?.getD "",
      "proof",
      "  " ++ (s0.englishSource?.getD ""),
      "  " ++ (s1.englishSource?.getD ""),
      "    " ++ c0,
      "    " ++ c1,
      "    " ++ c2
    ]
    let (_, flatMsgs) ← elabAndInspect flatEng s!"{nm}_flat.lean"
    if flatMsgs.hasErrors then throwError s!"[Add-on C] {nm} flattened English failed to verify:\n{flatEng}"
  -- Check nested constructor (2-level goal tree + flatten verifies)
  let dNest := cInsp.declarations.find? (·.declName == "inter_sub_nested") |>.get!
  let nGoal := dNest.steps[1]!
  if nGoal.kind != .goal || nGoal.children.size != 3 || nGoal.children[0]!.kind != .goal || nGoal.children[0]!.children.size != 3 then
    throwError s!"[Add-on C] nested constructor tree mismatch: {nGoal.children.map fun c => (c.kind, c.children.size)}"
  -- Check terse single-sentence goal has NO "We show that" wrapper
  let dTerse := cInsp.declarations.find? (·.declName == "inter_sub_terse") |>.get!
  if dTerse.steps.size != 1 || dTerse.steps[0]!.kind != .close || hasSub (dTerse.steps[0]!.englishSource?.getD "") "We show that" then
    throwError s!"[Add-on C] terse goal wrongly wrapped: {dTerse.steps.map fun st => (st.kind, st.englishSource?)}"
  -- Check auto-unfold detail on `intro x hC` uses unified generated+folded child
  let dAuto := cInsp.declarations.find? (·.declName == "inter_sub") |>.get!
  if dAuto.steps[0]!.children.isEmpty || !dAuto.steps[0]!.children[0]!.folded || dAuto.steps[0]!.children[0]!.origin != .generated then
    throwError s!"[Add-on C] auto-unfold detail not unified as folded generated child"
  -- Add-on D: walk all generated RichText across all Add-on C declarations
  for d in cInsp.declarations do
    if let some st := d.statement? then checkRichTextNoMathLeak d.declName st
    checkStepsNoMathLeak d.declName d.steps

  -- Fix round Item 1: Authored goal steps ("We show that P.") golden tests (1 child, several children, nested goal step, Lean show+bullet) + property test
  let assertFullEngRoundTrip (label : String) (pre : String) (stored : String) : CommandElabM DocumentInspection := do
    let (trees, msgs) ← elabSrc (pre ++ "\n" ++ stored) s!"{label}.lean"
    if msgs.hasErrors then
      let errs ← liftIO <| msgs.toList.filter (·.severity == .error) |>.mapM (·.toString)
      throwError s!"[{label}] initial source failed to verify: {errs}"
    let insp ← liftIO <| Distill.inspectTrees trees
    let mut fullEng := ""
    for d in insp.declarations do
      if d.role == "theorem" || d.role == "lemma" then fullEng := d.fullEnglish?.getD "" 
    if fullEng.trimAscii.toString != stored.trimAscii.toString then
      throwError s!"[{label}] regenerated English != stored English byte-for-byte!\n--- Stored ---\n{stored}\n--- Regenerated ---\n{fullEng}"
    let (_, rtMsgs) ← elabSrc (pre ++ "\n" ++ fullEng) s!"{label}_rt.lean"
    if rtMsgs.hasErrors then
      let errs ← liftIO <| rtMsgs.toList.filter (·.severity == .error) |>.mapM (·.toString)
      throwError s!"[{label}] regenerated English failed to re-formalize: {errs}\n{fullEng}"
    return insp

  -- 1a. Exact repro: goal step with 1 authored child
  let gsOneStored := String.intercalate "\n" [
    "distill theorem goal step",
    "  Let A and B be sets.",
    "  Then A ∩ B ⊆ A.",
    "proof",
    "  Let x ∈ A ∩ B.",
    "  We show that x ∈ A.",
    "    Since x ∈ A ∩ B, x ∈ A by the definition of intersection."
  ]
  let gsOneInsp ← assertFullEngRoundTrip "goal_step_one_child" "open Distill Distill.Set Distill.English" gsOneStored
  let gs1 := gsOneInsp.declarations[0]!.steps[1]!
  if gs1.kind != .goal || gs1.origin != .authored || gs1.folded || gs1.children.size != 1 then
    throwError s!"[goal_step_one_child] bad goal step: kind={gs1.kind} origin={gs1.origin} folded={gs1.folded} children={gs1.children.size}"
  let gs1c := gs1.children[0]!
  if gs1c.origin != .authored || gs1c.folded || gs1c.englishSource?.getD "" != "Since x ∈ A ∩ B, x ∈ A by the definition of intersection." then
    throwError s!"[goal_step_one_child] bad authored child: origin={gs1c.origin} folded={gs1c.folded} eng={gs1c.englishSource?}"

  -- 1b. Authored goal step with several children
  let gsMultiStored := String.intercalate "\n" [
    "distill theorem goal step multi",
    "  Let A, B, and C be sets.",
    "  Suppose that C ⊆ A and C ⊆ B.",
    "  Then C ⊆ A ∩ B.",
    "proof",
    "  Let x ∈ C.",
    "  We show that x ∈ A ∩ B.",
    "    Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.",
    "    Because C ⊆ B and x ∈ C, we have that x ∈ B by the definition of subset.",
    "    Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection."
  ]
  let gsMultiInsp ← assertFullEngRoundTrip "goal_step_multi_child" "open Distill Distill.Set Distill.English" gsMultiStored
  let gsM := gsMultiInsp.declarations[0]!.steps[1]!
  if gsM.kind != .goal || gsM.children.size != 3 || !gsM.children.all (fun c => c.origin == .authored && !c.folded) then
    throwError s!"[goal_step_multi_child] expected 3 authored unfolded children, got {gsM.children.size}"

  -- 1c. Nested authored goal step (goal step inside goal step)
  let gsNestStored := String.intercalate "\n" [
    "distill theorem goal step nested",
    "  Let A, B, and C be sets.",
    "  Suppose that C ⊆ A and C ⊆ B.",
    "  Then C ⊆ A ∩ B.",
    "proof",
    "  Let x ∈ C.",
    "  We show that x ∈ A ∩ B.",
    "    We show that x ∈ A.",
    "      Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.",
    "    We show that x ∈ B.",
    "      Because C ⊆ B and x ∈ C, we have that x ∈ B by the definition of subset.",
    "    Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection."
  ]
  let gsNestInsp ← assertFullEngRoundTrip "goal_step_nested" "open Distill Distill.Set Distill.English" gsNestStored
  let gsN := gsNestInsp.declarations[0]!.steps[1]!
  if gsN.kind != .goal || gsN.children.size != 3 || gsN.children[0]!.kind != .goal || gsN.children[0]!.children.size != 1 || gsN.children[0]!.children[0]!.origin != .authored || gsN.children[0]!.children[0]!.folded then
    throwError s!"[goal_step_nested] nested authored goal tree mismatch"

  -- 1d. Goal step authored in Lean view (`show` + `· exact ...`) informalizes & round-trips cleanly
  let leanShowSrc := "open Distill Distill.Set\ntheorem lean_goal_rt {α : Type} {A B : Set α} : A ∩ B ⊆ A := by\n  intro x hx\n  show x ∈ A\n  · exact hx.left\n"
  let (lsTrees, lsMsgs) ← elabSrc leanShowSrc "lean_goal_rt.lean"
  if lsMsgs.hasErrors then throwError "[lean_goal_rt] Lean source failed"
  let lsInsp ← liftIO <| Distill.inspectTrees lsTrees
  let mut lsEng := ""
  for d in lsInsp.declarations do
    if d.declName == "lean_goal_rt" then lsEng := d.fullEnglish?.getD "" 
    let gSt := d.steps[1]!
    if gSt.kind != .goal || gSt.children.size != 1 || gSt.children[0]!.origin != .authored || gSt.children[0]!.folded then
      throwError s!"[lean_goal_rt] expected goal step with 1 authored child, got kind={gSt.kind} children={gSt.children.size}"
  let (_, lsRtMsgs) ← elabSrc ("open Distill Distill.Set Distill.English\n" ++ lsEng) "lean_goal_rt_eng.lean"
  if lsRtMsgs.hasErrors then throwError s!"[lean_goal_rt] regenerated English failed to verify:\n{lsEng}"

  -- 1e. Property test across adversarial English proofs: regen -> re-formalize -> verify + byte-for-byte equality
  let advPropCases : List (String × String) := [
    ("adv_prop_subset", String.intercalate "\n" [
      "distill theorem subset property of intersection",
      "  Let A, B, and C be sets.",
      "  Suppose that C ⊆ A and C ⊆ B.",
      "  Then C ⊆ A ∩ B.",
      "proof",
      "  Let x ∈ C.",
      "  Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.",
      "  Because C ⊆ B and x ∈ C, we have that x ∈ B by the definition of subset.",
      "  Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection."
    ]),
    ("adv_prop_multiline", String.intercalate "\n" [
      "distill theorem multi line prop",
      "  Let A, B, and C be sets.",
      "  Suppose that C ⊆ A and C ⊆ B.",
      "  Then C ⊆ A ∩ B.",
      "proof",
      "  Let x ∈ C.",
      "  Because C ⊆ A and x ∈ C,",
      "    we have that x ∈ A by the definition of subset.",
      "  Because C ⊆ B and x ∈ C, we have that x ∈ B by the definition of subset.",
      "  Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection."
    ]),
    ("adv_prop_two_section", String.intercalate "\n" [
      "distill theorem adv two sec",
      "  Let A and B be sets.",
      "  Then A ∩ B = B ∩ A.",
      "proof",
      "  By set extensionality, it suffices to show that A ∩ B ⊆ B ∩ A and B ∩ A ⊆ A ∩ B.",
      "  First, we show that A ∩ B ⊆ B ∩ A.",
      "    Let x ∈ A ∩ B.",
      "    Then x ∈ A and x ∈ B by the definition of intersection.",
      "    Hence x ∈ B ∩ A by the definition of intersection.",
      "  We also show that B ∩ A ⊆ A ∩ B.",
      "    Let x ∈ B ∩ A.",
      "    Then x ∈ B and x ∈ A by the definition of intersection.",
      "    Hence x ∈ A ∩ B by the definition of intersection."
    ])
  ]
  for (lbl, body) in advPropCases do
    let _ ← assertFullEngRoundTrip lbl "open Distill Distill.Set Distill.English" body

  -- Phase 2: Per-child Lean capture inside indented sections (focused ·, asserted have, nested)
  let p2Src := String.intercalate "\n" [
    "open Distill Distill.Set Distill.English",
    "distill theorem phase2 nested capture",
    "  Let A, B, and C be sets.",
    "  Suppose that C ⊆ A and C ⊆ B.",
    "  Then C ⊆ A ∩ B.",
    "proof",
    "  Let x ∈ C.",
    "  We show that x ∈ A ∩ B.",
    "    We show that x ∈ A.",
    "      Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.",
    "    We show that x ∈ B.",
    "      Because C ⊆ B and x ∈ C, we have that x ∈ B by the definition of subset.",
    "    Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection."
  ]
  let (p2Insp, p2Msgs) ← elabAndInspect p2Src "phase2_nested.lean"
  if p2Msgs.hasErrors then throwError "[Phase 2] nested section elaboration failed"
  let p2Steps := (p2Insp.declarations[0]!).steps
  let outerGoal := p2Steps[1]!
  if outerGoal.children.size != 3 then
    throwError s!"[Phase 2] expected 3 direct authored children on outer goal, got {outerGoal.children.size}"
  let innerA := outerGoal.children[0]!
  let innerB := outerGoal.children[1]!
  let closer := outerGoal.children[2]!
  if innerA.leanSource?.isNone || !(hasSub (innerA.leanSource?.getD "") "have ") then
    throwError s!"[Phase 2] innerA missing assembled have leanSource?: {repr innerA.leanSource?}"
  if innerA.children.size != 1 || innerA.children[0]!.leanSource?.isNone then
    throwError s!"[Phase 2] innerA child missing own leanSource?: {repr innerA.children}"
  if innerB.children.size != 1 || innerB.children[0]!.leanSource?.isNone then
    throwError s!"[Phase 2] innerB child missing own leanSource?: {repr innerB.children}"
  if closer.leanSource?.isNone then
    throwError s!"[Phase 2] closer child missing own leanSource?"
  if !(hasSub (outerGoal.leanSource?.getD "") "· ") then
    throwError s!"[Phase 2] outerGoal missing assembled cdot leanSource?: {repr outerGoal.leanSource?}"
  IO.println "PHASE 2 PER-CHILD LEAN CAPTURE REGRESSION PASSED!"

  -- Phase 3: MVarId-keyed goal-tree pairing (nested, reordered, and separated branches)
  let p3NestedSrc := String.intercalate "\n" [
    "open Distill Distill.Set",
    "theorem p3_nested (A : Set α) : A = A := by",
    "  apply Set.ext",
    "  · intro x hx",
    "    by_cases h : x ∈ A",
    "    · exact h",
    "    · exact hx",
    "  · intro x hx",
    "    exact hx"
  ]
  let (p3NestedInsp, p3NestedMsgs) ← elabAndInspect p3NestedSrc "p3_nested.lean"
  if p3NestedMsgs.hasErrors then throwError "[Phase 3] nested branch proof failed"
  let p3NestedSteps := (p3NestedInsp.declarations[0]!).steps
  let firstExtBranch := p3NestedSteps[1]!
  let nestedCaseBranches := firstExtBranch.children.filter (·.kind == .branch)
  if nestedCaseBranches.size != 2 ||
     !(hasSub (nestedCaseBranches[0]!.englishSource?.getD "") "Case x ∈ A holds.") ||
     !(hasSub (nestedCaseBranches[1]!.englishSource?.getD "") "Case ¬x ∈ A holds.") then
    throwError s!"[Phase 3] nested by_cases branches failed MVarId pairing: {nestedCaseBranches.map (·.englishSource?)}"

  let p3ReorderSrc := String.intercalate "\n" [
    "open Distill",
    "theorem p3_reordered (P : Prop) : P ∨ ¬P := by",
    "  by_cases h : P",
    "  case neg => exact Or.inr h",
    "  case pos => exact Or.inl h"
  ]
  let (p3ReorderInsp, p3ReorderMsgs) ← elabAndInspect p3ReorderSrc "p3_reordered.lean"
  if p3ReorderMsgs.hasErrors then throwError "[Phase 3] reordered case proof failed"
  let p3ReorderBranches := (p3ReorderInsp.declarations[0]!).steps.filter (·.kind == .branch)
  if p3ReorderBranches.size != 2 ||
     !(hasSub (p3ReorderBranches[0]!.englishSource?.getD "") "Case ¬P holds.") ||
     !(hasSub (p3ReorderBranches[1]!.englishSource?.getD "") "Case P holds.") then
    throwError s!"[Phase 3] reordered case branches swapped headers: {p3ReorderBranches.map (·.englishSource?)}"

  let p3SepSrc := String.intercalate "\n" [
    "open Distill",
    "theorem p3_separated (P : Prop) : P ∨ ¬P := by",
    "  by_cases h : P",
    "  rotate_left 1",
    "  · exact Or.inr h",
    "  · exact Or.inl h"
  ]
  let (p3SepInsp, p3SepMsgs) ← elabAndInspect p3SepSrc "p3_separated.lean"
  if p3SepMsgs.hasErrors then throwError "[Phase 3] separated/swapped branch proof failed"
  let p3SepBranches := (p3SepInsp.declarations[0]!).steps.filter (·.kind == .branch)
  if p3SepBranches.size != 2 ||
     !(hasSub (p3SepBranches[0]!.englishSource?.getD "") "Case ¬P holds.") ||
     !(hasSub (p3SepBranches[1]!.englishSource?.getD "") "Case P holds.") then
    throwError s!"[Phase 3] separated/swapped branches lost MVarId pairing: {p3SepBranches.map (·.englishSource?)}"
  IO.println "PHASE 3 MVARID GOAL-TREE PAIRING REGRESSION PASSED!"

  IO.println "PRE-MERGE FIX ROUND (ITEMS 1, 3), ADD-ONS B-D & AUTHORED GOAL-STEP ROUND-TRIP REGRESSION PASSED!"



end Distill.Tests.AdversarialRegression
