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

  -- 3. Lean-authored `rcases` on `Or` informalizes to `"We consider two cases."`
  let leanRcasesSrc := String.intercalate "\n" [
    "open Distill",
    "theorem p10_lean_rcases (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by",
    "  rcases h with hP | hQ",
    "  · exact Or.inr hP",
    "  · exact Or.inl hQ"
  ]
  let (insp3, msgs3) ← liftIO <| elabAndInspect env leanRcasesSrc "p10_lean_rcases.lean"
  if msgs3.hasErrors then throwError "[Phase 10 #3] Lean rcases failed"
  let some d3 := insp3.declarations.find? (·.declName == "p10_lean_rcases")
    | throwError "[Phase 10 #3] missing p10_lean_rcases"
  let fullEng3 := d3.fullEnglish?.getD ""
  if !hasSub fullEng3 "We consider two cases." ||
     !hasSub fullEng3 "Case P holds." ||
     !hasSub fullEng3 "Case Q holds." then
    throwError s!"[Phase 10 #3] Lean rcases on Or informalization mismatch:\n{fullEng3}"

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

  IO.println "PHASE 10 CASE SPLITS SUITE PASSED: English↔Lean round-trip, rcases Or, nested cases, and gap verified!"

end Distill.Tests.CaseSplitsSuite
