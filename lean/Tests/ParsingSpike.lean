import Distill.Core.Registry
import Distill.English.Syntax
import Distill.Definitions.Sets

open Lean Parser Distill Distill.Core Distill.English

/-!
# Phase 4 Parsing Spike

Verifies that:
1. The Lean theorem with `@[distill_name subset property of intersection]` parses & elaborates verbatim.
2. All 10 lines of the `distill theorem subset property of intersection` example from the
   Architecture Document parse verbatim with ZERO edits, and every term/connective/period
   boundary resolves cleanly (no `A and C` function application collision, `if x ∈ C, x ∈ A ∩ B`
   parsed as `dpIfComma`, sentence-final periods cleanly separated, `a` usable as a variable name).
-/

-- 1. Verbatim Lean block from the Architecture Document:
@[distill_name subset property of intersection]
theorem subset_inter {A B C : Set α} (hCA : C ⊆ A) (hCB : C ⊆ B) : C ⊆ A ∩ B := by
  intro x hx
  have ha : x ∈ A := hCA x hx
  have hb : x ∈ B := hCB x hx
  exact ⟨ha, hb⟩

-- 2. Verify variable `a` and `the` are still usable as ordinary variable names in Lean terms:
theorem var_a_usable {α : Type} (a : α) (A : Set α) (ha : a ∈ A) : a ∈ A := ha

-- 3. Parse ALL 10 lines of the Architecture Document's `distill theorem` block verbatim!
def verbatimExample : String :=
"distill theorem subset property of intersection
  Let A, B, and C be sets.
  Suppose that C ⊆ A and C ⊆ B.
  Then C ⊆ A ∩ B.
proof
  By the definition of subset, it suffices to show that if x ∈ C, x ∈ A ∩ B.
  Let x ∈ C.
  Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.
  Similarly, because C ⊆ B and x ∈ C, we have that x ∈ B by the definition of subset.
  Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection.
"

#eval show MetaM Unit from do
  let env ← getEnv
  match Parser.runParserCategory env `command verbatimExample "ParsingSpike.verbatim" with
  | .ok stx =>
    IO.println "PARSING SPIKE PASSED: all 10 lines parsed verbatim!"
    IO.println s!"Top-level syntax kind: {stx.getKind}"
    -- Verify `distill_title_word` didn't swallow `Let` and `dpIfComma` matched `if x ∈ C, x ∈ A ∩ B`
    let hasIfComma := stx.find? (fun s => s.getKind == ``Distill.English.dpIfComma) |>.isSome
    let hasBySuffices := stx.find? (fun s => s.getKind == ``Distill.English.dtBySuffices) |>.isSome
    let hasLetMem := stx.find? (fun s => s.getKind == ``Distill.English.dtLetMem) |>.isSome
    let hasBecauseHave := stx.find? (fun s => s.getKind == ``Distill.English.dtBecauseHave) |>.isSome
    let hasSinceDirect := stx.find? (fun s => s.getKind == ``Distill.English.dtSinceDirect) |>.isSome
    IO.println s!"  dpIfComma: {hasIfComma}, dtBySuffices: {hasBySuffices}, dtLetMem: {hasLetMem}, dtBecauseHave: {hasBecauseHave}, dtSinceDirect: {hasSinceDirect}"
    if !(hasIfComma && hasBySuffices && hasLetMem && hasBecauseHave && hasSinceDirect) then
      throwError "Parsing spike did not match expected syntax kinds!\n{stx}"
  | .error err =>
    throwError "PARSING SPIKE FAILED:\n{err}"
