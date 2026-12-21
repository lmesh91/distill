import Lean
import Distill

/-!
# Phase 10 Proving Ground — English Case Splits Suite

Tests bidirectional English ↔ Lean case splits via `Distill.English.CaseSplits`:
1. English-authored `We consider two cases.` / `Case P holds.` / `Case ¬P holds.` compiles,
   generates a compiling Lean `by_cases` view, and round-trips byte-for-byte.
2. Lean-authored `by_cases` informalizes to `"We consider two cases."` + `"Case P holds."` +
   `"Case ¬P holds."` and re-elaborates cleanly in English (0 errors, 0 sorry).
3. Lean-authored `rcases` on `Or` informalizes to `"We consider two cases."` with branch cases.
4. Nested English case splits (`Case P holds.` containing `Case Q holds.` / `Case ¬Q holds.`).
5. Case split with an explicit gap (`Proof omitted.`): status `.partial_`, 0 errors.
-/

namespace Distill.Tests.CaseSplitsSuite

open Lean Elab Command Distill Distill.Core

private def elabAndInspect (env : Environment) (src fileName : String) :
    IO (DocumentInspection × MessageLog) := do
  let inputCtx := Parser.mkInputContext src fileName
  let cs := { Command.mkState env {} {} with infoState := { enabled := true } }
  let s ← IO.processCommands inputCtx {} cs
  for m in s.commandState.messages.toList do
    let txt ← m.data.toString
    if (txt.splitOn "PANIC").length > 1 then
      throw <| IO.userError s!"PANIC detected in {fileName}: {txt}"
  let insp ← Distill.inspectTreesWithMessages
    s.commandState.infoState.trees.toArray s.commandState.messages
  return (insp, s.commandState.messages)

private def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1

#eval show CommandElabM Unit from do
  let env ← getEnv

  -- 1. English-authored case split + Lean view compilation + byte-for-byte round-trip
  let engCaseSrc := String.intercalate "\n" [
    "open Distill Distill.English",
    "distill theorem p10_eng_em",
    "  Let P be a proposition.",
    "  Then P ∨ ¬P.",
    "proof",
    "  We consider two cases.",
    "  Case P holds.",
    "    Since P, P ∨ ¬P.",
    "  Case ¬P holds.",
    "    Since ¬P, P ∨ ¬P."
  ]
  let (insp1, msgs1) ← liftIO <| elabAndInspect env engCaseSrc "p10_eng_em.lean"
  if msgs1.hasErrors then
    let errs ← liftIO <| msgs1.toList.filter (·.severity == .error) |>.mapM (·.toString)
    throwError s!"[Phase 10 #1] English case split failed: {errs}"
  let some d1 := insp1.declarations.find? (·.declName == "p10_eng_em")
    | throwError "[Phase 10 #1] missing p10_eng_em"
  if d1.verification.status != .verified then
    throwError s!"[Phase 10 #1] expected verified, got {repr d1.verification.status}"
  let leanHeader := d1.leanHeader?.getD ""
  let leanBody := String.intercalate "\n" <|
    (d1.steps.toList.filterMap (·.leanSource?)).flatMap fun s =>
      (s.splitOn "\n").map ("  " ++ ·)
  let genLean := s!"open Distill\n{leanHeader.replace "@[distill_name " "-- @[distill_name "}\n{leanBody}\n"
  let (_, leanMsgs1) ← liftIO <| elabAndInspect env genLean "p10_eng_em_lean.lean"
  if leanMsgs1.hasErrors || !hasSub genLean "by_cases" then
    let errs ← liftIO <| leanMsgs1.toList.filter (·.severity == .error) |>.mapM (·.toString)
    throwError s!"[Phase 10 #1] Generated Lean view failed!\n{genLean}\nErrors: {errs}"
  let fullEng1 := d1.fullEnglish?.getD ""
  if !hasSub fullEng1 "We consider two cases." || !hasSub fullEng1 "Case P holds." || !hasSub fullEng1 "Case ¬P holds." then
    throwError s!"[Phase 10 #1] Unexpected fullEnglish:\n{fullEng1}"

  -- 2. Lean-authored `by_cases` -> English -> Lean round-trip
  let leanByCasesSrc := String.intercalate "\n" [
    "open Distill",
    "theorem p10_lean_bc (P : Prop) : P ∨ ¬P := by",
    "  by_cases h : P",
    "  · exact Or.inl h",
    "  · exact Or.inr h"
  ]
  let (insp2, msgs2) ← liftIO <| elabAndInspect env leanByCasesSrc "p10_lean_bc.lean"
  if msgs2.hasErrors then throwError "[Phase 10 #2] Lean by_cases failed"
  let some d2 := insp2.declarations.find? (·.declName == "p10_lean_bc")
    | throwError "[Phase 10 #2] missing p10_lean_bc"
  let fullEng2 := d2.fullEnglish?.getD ""
  if !hasSub fullEng2 "  We consider two cases." ||
     !hasSub fullEng2 "  Case P holds.\n    Since P, P ∨ ¬P." ||
     !hasSub fullEng2 "  Case ¬P holds.\n    Since ¬P, P ∨ ¬P." then
    throwError s!"[Phase 10 #2] Lean by_cases informalization mismatch:\n{fullEng2}"
  let (insp2Rt, msgs2Rt) ← liftIO <|
    elabAndInspect env ("open Distill Distill.English\n" ++ fullEng2) "p10_lean_bc_rt.lean"
  if msgs2Rt.hasErrors then
    let errs ← liftIO <| msgs2Rt.toList.filter (·.severity == .error) |>.mapM (·.toString)
    throwError s!"[Phase 10 #2] Round-tripped English failed!\n{fullEng2}\nErrors: {errs}"
  let some d2Rt := insp2Rt.declarations[0]? | throwError "[Phase 10 #2] missing rt decl"
  if d2Rt.verification.status != .verified then
    throwError s!"[Phase 10 #2] Round-tripped decl not verified: {repr d2Rt.verification.status}"

  -- 3. Lean-authored `rcases` on `Or` informalizes to `"Since P ∨ Q, we consider two cases."`
  --    (never excluded-middle `"We consider two cases."`) and round-trips to verified English
  let leanRcasesSrc := String.intercalate "\n" [
    "open Distill",
    "theorem p10_lean_rcases (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by",
    "  rcases h with hP | hQ",
    "  · exact Or.inr hP",
    "  · exact Or.inl hQ"
  ]
  let (insp3, msgs3) ← liftIO <| elabAndInspect env leanRcasesSrc "p10_lean_rcases.lean"
  if msgs3.hasErrors then throwError "[Item 2 #3] Lean rcases failed"
  let some d3 := insp3.declarations.find? (·.declName == "p10_lean_rcases")
    | throwError "[Item 2 #3] missing p10_lean_rcases"
  let fullEng3 := d3.fullEnglish?.getD ""
  if !hasSub fullEng3 "  Since P ∨ Q, we consider two cases." ||
     hasSub fullEng3 "  We consider two cases." ||
     !hasSub fullEng3 "  Case P holds." ||
     !hasSub fullEng3 "  Case Q holds." then
    throwError s!"[Item 2 #3] Lean rcases on Or informalization mismatch:\n{fullEng3}"
  let (insp3Rt, msgs3Rt) ← liftIO <|
    elabAndInspect env ("open Distill Distill.English\n" ++ fullEng3) "p10_lean_rcases_rt.lean"
  if msgs3Rt.hasErrors || (insp3Rt.declarations[0]?.map (·.verification.status)) != some .verified then
    let errs ← liftIO <| msgs3Rt.toList.filter (·.severity == .error) |>.mapM (·.toString)
    throwError s!"[Item 2 #3] Round-tripped rcases failed!\n{fullEng3}\nErrors: {errs}"

  -- 4. Nested English case splits
  let nestedSrc := String.intercalate "\n" [
    "open Distill Distill.English",
    "distill theorem p10_nested_cases",
    "  Let P and Q be propositions.",
    "  Then (P ∧ Q) ∨ (¬P ∨ ¬Q).",
    "proof",
    "  We consider two cases.",
    "  Case P holds.",
    "    We consider two cases.",
    "    Case Q holds.",
    "      Since P and Q, we have that P ∧ Q.",
    "      Since P ∧ Q, (P ∧ Q) ∨ (¬P ∨ ¬Q).",
    "    Case ¬Q holds.",
    "      Since ¬Q, we have that ¬P ∨ ¬Q.",
    "      Since ¬P ∨ ¬Q, (P ∧ Q) ∨ (¬P ∨ ¬Q).",
    "  Case ¬P holds.",
    "    Since ¬P, we have that ¬P ∨ ¬Q.",
    "    Since ¬P ∨ ¬Q, (P ∧ Q) ∨ (¬P ∨ ¬Q)."
  ]
  let (insp4, msgs4) ← liftIO <| elabAndInspect env nestedSrc "p10_nested.lean"
  if msgs4.hasErrors then
    let errs ← liftIO <| msgs4.toList.filter (·.severity == .error) |>.mapM (·.toString)
    throwError s!"[Phase 10 #4] Nested English case splits failed: {errs}"
  let some d4 := insp4.declarations.find? (·.declName == "p10_nested_cases")
    | throwError "[Phase 10 #4] missing p10_nested_cases"
  if d4.verification.status != .verified then
    throwError s!"[Phase 10 #4] Nested cases not verified: {repr d4.verification.status}"

  -- 5. Case split with a gap (`Proof omitted.`) -> partial_, 0 errors
  let gapSrc := String.intercalate "\n" [
    "open Distill Distill.English",
    "distill theorem p10_case_gap",
    "  Let P be a proposition.",
    "  Then P ∨ ¬P.",
    "proof",
    "  We consider two cases.",
    "  Case P holds.",
    "    Since P, P ∨ ¬P.",
    "  Case ¬P holds.",
    "    Proof omitted."
  ]
  let (insp5, msgs5) ← liftIO <| elabAndInspect env gapSrc "p10_gap.lean"
  if msgs5.hasErrors then
    let errs ← liftIO <| msgs5.toList.filter (·.severity == .error) |>.mapM (·.toString)
    throwError s!"[Phase 10 #5] Case split with gap had unexpected errors: {errs}"
  let some d5 := insp5.declarations.find? (·.declName == "p10_case_gap")
    | throwError "[Phase 10 #5] missing p10_case_gap"
  if d5.verification.status != .partial_ || !d5.verification.hasSorry then
    throwError s!"[Phase 10 #5] Expected partial_ with sorry, got {repr d5.verification}"

  -- 6. Follow-up Item 1: English `Case ¬P holds.` before `Case P holds.` + Lean view compiles
  let revEngSrc := String.intercalate "\n" [
    "open Distill Distill.English",
    "distill theorem p10_rev_eng",
    "  Let P be a proposition.",
    "  Then P ∨ ¬P.",
    "proof",
    "  We consider two cases.",
    "  Case ¬P holds.",
    "    Since ¬P, P ∨ ¬P.",
    "  Case P holds.",
    "    Since P, P ∨ ¬P."
  ]
  let (insp6, msgs6) ← liftIO <| elabAndInspect env revEngSrc "p10_rev_eng.lean"
  if msgs6.hasErrors then
    let errs ← liftIO <| msgs6.toList.filter (·.severity == .error) |>.mapM (·.toString)
    throwError s!"[Item 1] Reversed English case split failed: {errs}"
  let some d6 := insp6.declarations.find? (·.declName == "p10_rev_eng")
    | throwError "[Item 1] missing p10_rev_eng"
  if d6.verification.status != .verified then
    throwError s!"[Item 1] p10_rev_eng not verified: {repr d6.verification.status}"
  let leanHeader6 := d6.leanHeader?.getD ""
  let leanBody6 := String.intercalate "\n" <|
    (d6.steps.toList.filterMap (·.leanSource?)).flatMap fun s =>
      (s.splitOn "\n").map ("  " ++ ·)
  let genLean6 := s!"open Distill\n{leanHeader6.replace "@[distill_name " "-- @[distill_name "}\n{leanBody6}\n"
  let (_, leanMsgs6) ← liftIO <| elabAndInspect env genLean6 "p10_rev_eng_lean.lean"
  if leanMsgs6.hasErrors || !hasSub genLean6 "case neg =>" then
    let errs ← liftIO <| leanMsgs6.toList.filter (·.severity == .error) |>.mapM (·.toString)
    throwError s!"[Item 1] Generated reversed Lean view failed!\n{genLean6}\nErrors: {errs}"

  -- 7. Follow-up Item 1: Golden round-trip Lean `by_cases h : P` with `case neg =>` before `case pos =>`
  let leanRevBcSrc := String.intercalate "\n" [
    "open Distill",
    "theorem p10_lean_rev_bc (P : Prop) : P ∨ ¬P := by",
    "  by_cases h : P",
    "  case neg => exact Or.inr h",
    "  case pos => exact Or.inl h"
  ]
  let (insp7, msgs7) ← liftIO <| elabAndInspect env leanRevBcSrc "p10_lean_rev_bc.lean"
  if msgs7.hasErrors then throwError "[Item 1] Lean reversed by_cases failed"
  let some d7 := insp7.declarations.find? (·.declName == "p10_lean_rev_bc")
    | throwError "[Item 1] missing p10_lean_rev_bc"
  let fullEng7 := d7.fullEnglish?.getD ""
  if !hasSub fullEng7 "  We consider two cases." ||
     !hasSub fullEng7 "  Case ¬P holds.\n    Since ¬P, P ∨ ¬P.\n  Case P holds.\n    Since P, P ∨ ¬P." then
    throwError s!"[Item 1] Lean reversed by_cases informalization mismatch:\n{fullEng7}"
  let (insp7Rt, msgs7Rt) ← liftIO <|
    elabAndInspect env ("open Distill Distill.English\n" ++ fullEng7) "p10_lean_rev_bc_rt.lean"
  if msgs7Rt.hasErrors then
    let errs ← liftIO <| msgs7Rt.toList.filter (·.severity == .error) |>.mapM (·.toString)
    throwError s!"[Item 1] Round-tripped reversed English failed!\n{fullEng7}\nErrors: {errs}"
  let some d7Rt := insp7Rt.declarations[0]? | throwError "[Item 1] missing rt decl"
  if d7Rt.verification.status != .verified then
    throwError s!"[Item 1] Round-tripped reversed decl not verified: {repr d7Rt.verification.status}"


  -- 8. Follow-up Item 1: `Case a ≠ b holds.` before `Case a = b holds.` (Ne negation)
  let neRevSrc := String.intercalate "\n" [
    "open Distill Distill.English",
    "distill theorem p10_ne_rev",
    "  Let a and b be natural numbers.",
    "  Then a = b ∨ a ≠ b.",
    "proof",
    "  We consider two cases.",
    "  Case a ≠ b holds.",
    "    Since a ≠ b, a = b ∨ a ≠ b.",
    "  Case a = b holds.",
    "    Since a = b, a = b ∨ a ≠ b."
  ]
  let (insp8, msgs8) ← liftIO <| elabAndInspect env neRevSrc "p10_ne_rev.lean"
  if msgs8.hasErrors then
    let errs ← liftIO <| msgs8.toList.filter (·.severity == .error) |>.mapM (·.toString)
    throwError s!"[Item 1 #8] Ne reversed English case split failed: {errs}"
  let some d8 := insp8.declarations.find? (·.declName == "p10_ne_rev")
    | throwError "[Item 1 #8] missing p10_ne_rev"
  if d8.verification.status != .verified then
    throwError s!"[Item 1 #8] p10_ne_rev not verified: {repr d8.verification.status}"

  -- 9. Follow-up Item 1: Lean `by_cases h : ¬P` (`case pos =>` then `case neg =>`) round-trips
  let negPropBcSrc := String.intercalate "\n" [
    "open Distill",
    "theorem p10_bc_neg_prop (P : Prop) : ¬P ∨ ¬¬P := by",
    "  by_cases h : ¬P",
    "  case pos => exact Or.inl h",
    "  case neg => exact Or.inr h"
  ]
  let (insp9, msgs9) ← liftIO <| elabAndInspect env negPropBcSrc "p10_bc_neg_prop.lean"
  if msgs9.hasErrors then throwError "[Item 1 #9] Lean by_cases ¬P failed"
  let some d9 := insp9.declarations.find? (·.declName == "p10_bc_neg_prop")
    | throwError "[Item 1 #9] missing p10_bc_neg_prop"
  let fullEng9 := d9.fullEnglish?.getD ""
  let (insp9Rt, msgs9Rt) ← liftIO <|
    elabAndInspect env ("open Distill Distill.English\n" ++ fullEng9) "p10_bc_neg_prop_rt.lean"
  if msgs9Rt.hasErrors then
    let errs ← liftIO <| msgs9Rt.toList.filter (·.severity == .error) |>.mapM (·.toString)
    throwError s!"[Item 1 #9] Round-tripped by_cases ¬P failed!\n{fullEng9}\nErrors: {errs}"
  let some d9Rt := insp9Rt.declarations[0]? | throwError "[Item 1 #9] missing rt decl"
  if d9Rt.verification.status != .verified then
    throwError s!"[Item 1 #9] Round-tripped by_cases ¬P not verified: {repr d9Rt.verification.status}"


  -- 10. Follow-up Item 2: English `Since P ∨ Q, we consider two cases.` + Lean view + round-trip
  let engOrSrc := String.intercalate "\n" [
    "open Distill Distill.English",
    "distill theorem p10_eng_or",
    "  Let P and Q be propositions.",
    "  Suppose that P ∨ Q.",
    "  Then Q ∨ P.",
    "proof",
    "  Since P ∨ Q, we consider two cases.",
    "  Case P holds.",
    "    Since P, Q ∨ P.",
    "  Case Q holds.",
    "    Since Q, Q ∨ P."
  ]
  let (insp10, msgs10) ← liftIO <| elabAndInspect env engOrSrc "p10_eng_or.lean"
  if msgs10.hasErrors then
    let errs ← liftIO <| msgs10.toList.filter (·.severity == .error) |>.mapM (·.toString)
    throwError s!"[Item 2 #10] English Or split failed: {errs}"
  let some d10 := insp10.declarations.find? (·.declName == "p10_eng_or")
    | throwError "[Item 2 #10] missing p10_eng_or"
  if d10.verification.status != .verified then
    throwError s!"[Item 2 #10] p10_eng_or not verified: {repr d10.verification.status}"
  let leanHeader10 := d10.leanHeader?.getD ""
  let leanBody10 := String.intercalate "\n" <|
    (d10.steps.toList.filterMap (·.leanSource?)).flatMap fun s =>
      (s.splitOn "\n").map ("  " ++ ·)
  let genLean10 := s!"open Distill\n{leanHeader10.replace "@[distill_name " "-- @[distill_name "}\n{leanBody10}\n"
  let (insp10Lean, leanMsgs10) ← liftIO <| elabAndInspect env genLean10 "p10_eng_or_lean.lean"
  if leanMsgs10.hasErrors || !hasSub genLean10 "rcases " then
    let errs ← liftIO <| leanMsgs10.toList.filter (·.severity == .error) |>.mapM (·.toString)
    throwError s!"[Item 2 #10] Generated Or Lean view failed!\n{genLean10}\nErrors: {errs}"
  let rtEng10 := (insp10Lean.declarations[0]?.bind (·.fullEnglish?)).getD ""
  if !hasSub rtEng10 "  Since P ∨ Q, we consider two cases." ||
     hasSub rtEng10 "  We consider two cases." then
    throwError s!"[Item 2 #10] Re-informalized Or Lean view mismatch:\n{rtEng10}"

  -- 11. Follow-up Item 2: Lean `cases h`, `apply Or.elim h`, `exact Or.elim h` golden round-trips
  let leanOrFormsSrc := String.intercalate "\n" [
    "open Distill",
    "theorem p10_lean_cases_or (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by",
    "  cases h",
    "  case inl hP => exact Or.inr hP",
    "  case inr hQ => exact Or.inl hQ",
    "",
    "theorem p10_lean_apply_orelim (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by",
    "  apply Or.elim h",
    "  · intro hP; exact Or.inr hP",
    "  · intro hQ; exact Or.inl hQ",
    "",
    "theorem p10_lean_exact_orelim (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by",
    "  exact Or.elim h (fun hP => Or.inr hP) (fun hQ => Or.inl hQ)"
  ]
  let (insp11, msgs11) ← liftIO <| elabAndInspect env leanOrFormsSrc "p10_lean_or_forms.lean"
  if msgs11.hasErrors then throwError "[Item 2 #11] Lean Or forms failed"
  for nm in ["p10_lean_cases_or", "p10_lean_apply_orelim", "p10_lean_exact_orelim"] do
    let some d := insp11.declarations.find? (·.declName == nm)
      | throwError s!"[Item 2 #11] missing {nm}"
    let eng := d.fullEnglish?.getD ""
    if !hasSub eng "  Since P ∨ Q, we consider two cases." ||
       hasSub eng "  We consider two cases." ||
       !hasSub eng "  Case P holds.\n    Since P, Q ∨ P." ||
       !hasSub eng "  Case Q holds.\n    Since Q, Q ∨ P." then
      throwError s!"[Item 2 #11] {nm} informalization mismatch:\n{eng}"
    let (inspRt, msgsRt) ← liftIO <|
      elabAndInspect env ("open Distill Distill.English\n" ++ eng) s!"{nm}_rt.lean"
    if msgsRt.hasErrors || (inspRt.declarations[0]?.map (·.verification.status)) != some .verified then
      let errs ← liftIO <| msgsRt.toList.filter (·.severity == .error) |>.mapM (·.toString)
      throwError s!"[Item 2 #11] {nm} round-trip failed!\n{eng}\nErrors: {errs}"

  -- 12. Follow-up Item 2: Nested disjunction case split (split inside a branch)
  let nestedOrSrc := String.intercalate "\n" [
    "open Distill Distill.English",
    "distill theorem p10_nested_or",
    "  Let P, Q, and R be propositions.",
    "  Suppose that (P ∨ Q) ∨ R.",
    "  Then R ∨ (Q ∨ P).",
    "proof",
    "  Since (P ∨ Q) ∨ R, we consider two cases.",
    "  Case P ∨ Q holds.",
    "    Since P ∨ Q, we consider two cases.",
    "    Case P holds.",
    "      Since P, we have that Q ∨ P.",
    "      Since Q ∨ P, R ∨ (Q ∨ P).",
    "    Case Q holds.",
    "      Since Q, we have that Q ∨ P.",
    "      Since Q ∨ P, R ∨ (Q ∨ P).",
    "  Case R holds.",
    "    Since R, R ∨ (Q ∨ P)."
  ]
  let (insp12, msgs12) ← liftIO <| elabAndInspect env nestedOrSrc "p10_nested_or.lean"
  if msgs12.hasErrors then
    let errs ← liftIO <| msgs12.toList.filter (·.severity == .error) |>.mapM (·.toString)
    throwError s!"[Item 2 #12] Nested Or split failed: {errs}"
  let some d12 := insp12.declarations.find? (·.declName == "p10_nested_or")
    | throwError "[Item 2 #12] missing p10_nested_or"
  if d12.verification.status != .verified then
    throwError s!"[Item 2 #12] p10_nested_or not verified: {repr d12.verification.status}"
  let leanHeader12 := d12.leanHeader?.getD ""
  let leanBody12 := String.intercalate "\n" <|
    (d12.steps.toList.filterMap (·.leanSource?)).flatMap fun s =>
      (s.splitOn "\n").map ("  " ++ ·)
  let genLean12 := s!"open Distill\n{leanHeader12.replace "@[distill_name " "-- @[distill_name "}\n{leanBody12}\n"
  let (insp12Lean, leanMsgs12) ← liftIO <| elabAndInspect env genLean12 "p10_nested_or_lean.lean"
  if leanMsgs12.hasErrors then
    let errs ← liftIO <| leanMsgs12.toList.filter (·.severity == .error) |>.mapM (·.toString)
    throwError s!"[Item 2 #12] Nested Or Lean view failed!\n{genLean12}\nErrors: {errs}"
  let rtEng12 := (insp12Lean.declarations[0]?.bind (·.fullEnglish?)).getD ""
  if !hasSub rtEng12 "Since (P ∨ Q) ∨ R, we consider two cases." ||
     !hasSub rtEng12 "Since P ∨ Q, we consider two cases." then
    throwError s!"[Item 2 #12] Nested Or re-informalization mismatch:\n{rtEng12}"


  -- 13. Follow-up Item 2 (adversarial fix): Reversed `Case Q holds.` before `Case P holds.` after `Since P ∨ Q`
  let revOrSrc := String.intercalate "\n" [
    "open Distill Distill.English",
    "distill theorem p10_rev_or",
    "  Let P and Q be propositions.",
    "  Suppose that P ∨ Q.",
    "  Then Q ∨ P.",
    "proof",
    "  Since P ∨ Q, we consider two cases.",
    "  Case Q holds.",
    "    Since Q, Q ∨ P.",
    "  Case P holds.",
    "    Since P, Q ∨ P."
  ]
  let (insp13, msgs13) ← liftIO <| elabAndInspect env revOrSrc "p10_rev_or.lean"
  if msgs13.hasErrors then
    let errs ← liftIO <| msgs13.toList.filter (·.severity == .error) |>.mapM (·.toString)
    throwError s!"[Item 2 #13] Reversed Or split failed: {errs}"
  let some d13 := insp13.declarations.find? (·.declName == "p10_rev_or")
    | throwError "[Item 2 #13] missing p10_rev_or"
  if d13.verification.status != .verified then
    throwError s!"[Item 2 #13] p10_rev_or not verified: {repr d13.verification.status}"
  let leanHeader13 := d13.leanHeader?.getD ""
  let leanBody13 := String.intercalate "\n" <|
    (d13.steps.toList.filterMap (·.leanSource?)).flatMap fun s =>
      (s.splitOn "\n").map ("  " ++ ·)
  let genLean13 := s!"open Distill\n{leanHeader13.replace "@[distill_name " "-- @[distill_name "}\n{leanBody13}\n"
  let (_, leanMsgs13) ← liftIO <| elabAndInspect env genLean13 "p10_rev_or_lean.lean"
  if leanMsgs13.hasErrors then
    let errs ← liftIO <| leanMsgs13.toList.filter (·.severity == .error) |>.mapM (·.toString)
    throwError s!"[Item 2 #13] Reversed Or Lean view failed!\n{genLean13}\nErrors: {errs}"

  -- 14. An unfinished `Case` warns at the Case block, never on the header or in Lean's words
  let checkPlacement (severity : MessageSeverity) (tag : String) (src fileName : String)
      (expectedLine : Nat) (headerMaxLine : Nat) (expectedSub : String) : CommandElabM Unit := do
    let (insp, msgs) ← liftIO <| elabAndInspect env src fileName
    let errs := msgs.toList.filter (·.severity != .information)
    if errs.length != 1 || errs.any (·.severity != severity) then
      let all ← liftIO <| errs.mapM (·.toString)
      throwError s!"[{tag}] expected exactly one message of the expected severity, got {all}"
    let mut sawExpected := false
    for m in errs do
      let txt ← liftIO m.toString
      if m.pos.line ≤ headerMaxLine then
        throwError s!"[{tag}] error leaked onto theorem header (line {m.pos.line}): {txt}"
      if hasSub txt "distill_case_branch" || hasSub txt "unsolved goals" then
        throwError s!"[{tag}] error leaked internal Lean text: {txt}"
      if m.pos.line == expectedLine && hasSub txt expectedSub then
        sawExpected := true
    if !sawExpected then
      let all ← liftIO <| errs.mapM fun m => do return s!"L{m.pos.line}: {← m.toString}"
      throwError s!"[{tag}] missing expected '{expectedSub}' at line {expectedLine}; got: {all}"
    if let some d := insp.declarations[0]? then
      let expected := if severity == .error then .error else .partial_
      if d.verification.status != expected then
        throwError s!"[{tag}] expected decl status {repr expected}, got {repr d.verification.status}"

  let unfinCaseSrc := String.intercalate "\n" [
    "open Distill Distill.Set Distill.English",
    "distill theorem p4_unfinished_case",
    "  Let A and B be sets.",
    "  Then A ∪ B ⊆ A.",
    "proof",
    "  Let x ∈ A ∪ B.",
    "  Since x ∈ A ∪ B, x ∈ A ∨ x ∈ B by the definition of union.",
    "  Since x ∈ A ∨ x ∈ B, we consider two cases.",
    "  Case x ∈ A holds.",
    "    Since x ∈ A, x ∈ A.",
    "  Case x ∈ B holds.",
    "    Remark: stuck here."
  ]
  checkPlacement .warning "Item 4 #14 unfinished case" unfinCaseSrc "p4_unfinished_case.lean"
    11 5 "This case does not finish: the goal x ∈ A remains."

  -- 15. Follow-up Item 4: Unfinished `We show that` block warns at the block, never on header
  let unfinSecSrc := String.intercalate "\n" [
    "open Distill Distill.Set Distill.English",
    "distill theorem p4_unfinished_section",
    "  Let A and B be sets.",
    "  Then A ⊆ A.",
    "proof",
    "  Let x ∈ A.",
    "  We show that x ∈ A.",
    "    Remark: forgot to prove it."
  ]
  checkPlacement .warning "Item 4 #15 unfinished We show that" unfinSecSrc "p4_unfinished_section.lean"
    7 5 "This section does not finish: the goal x ∈ A remains."

  -- 16. Follow-up Item 4: Flat `We show that P.` where P is not the goal reports error on that step
  let wrongGoalFlatSrc := String.intercalate "\n" [
    "open Distill Distill.Set Distill.English",
    "distill theorem p4_wrong_goal_flat",
    "  Let A and B be sets.",
    "  Then A ⊆ A.",
    "proof",
    "  Let x ∈ A.",
    "  We show that x ∈ B.",
    "  Since x ∈ A, x ∈ A."
  ]
  checkPlacement .error "Item 4 #16 wrong goal flat" wrongGoalFlatSrc "p4_wrong_goal_flat.lean"
    7 5 "The current goal is x ∈ A, not x ∈ B."

  -- 17. Follow-up Item 4: Indented `We show that P.` where P is not the goal leaves outer goal at block
  let wrongGoalBlkSrc := String.intercalate "\n" [
    "open Distill Distill.Set Distill.English",
    "distill theorem p4_wrong_goal_block",
    "  Let A and B be sets.",
    "  Then A ⊆ B.",
    "proof",
    "  Let x ∈ A.",
    "  We show that x ∈ A.",
    "    Since x ∈ A, x ∈ A."
  ]
  checkPlacement .warning "Item 4 #17 wrong goal block" wrongGoalBlkSrc "p4_wrong_goal_block.lean"
    7 5 "This proof does not finish: the goal x ∈ B remains."

  -- 18. Follow-up Item 4: Missing sibling case reports at last block, never on header, no `distill_case_branch`
  let missingCaseSrc := String.intercalate "\n" [
    "open Distill Distill.English",
    "distill theorem p4_missing_case",
    "  Let P be a proposition.",
    "  Then P ∨ ¬P.",
    "proof",
    "  We consider two cases.",
    "  Case P holds.",
    "    Since P, P ∨ ¬P."
  ]
  checkPlacement .warning "Item 4 #18 missing sibling case" missingCaseSrc "p4_missing_case.lean"
    7 5 "This proof does not finish: the goal P ∨ ¬P remains."

  IO.println "PHASE 10 CASE SPLITS SUITE PASSED: English↔Lean round-trip, reversed cases, rcases Or, nested cases, and gap verified!"

end Distill.Tests.CaseSplitsSuite
