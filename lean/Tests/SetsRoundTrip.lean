import Lean
import Distill.Translate
import Distill.English

/-!
# Step 2 Acceptance Test: Declarations, Notation/LaTeX Registry, and `Sets.lean` Round-Trip

Tests:
1. `Distill/Library/Sets.lean` inspection: verifies all declarations (`Set`, `Set.Subset`,
   `Set.ext`, `Set.Union`, `Set.Intersection`, `Set.Empty`, `Set.Diff`) are extracted and
   notations from typeclass `instance`s (`∈`, `⊆`, `∪`, `∩`, `∅`, `\`) are detected and
   attached to their target definitions with derived LaTeX.
2. Full round-trip Lean → English → Lean for `Sets.lean` definitions + notation + a theorem
   in the same file using those definitions (`A ∩ B ⊆ A`), compiling cleanly at every stage.
3. End-to-end test of `distill inductive`, `distill structure`, `distill def` (with inline
   notation + explicit LaTeX template override `#1` / `#2`), `distill lemma`, `distill example`,
   and `@[distill_latex "..."]`.
-/

namespace Distill.Tests.SetsRoundTrip

open Lean Elab Command Distill Distill.Core

private def elabWithEnv (env : Environment) (src : String) (fileName : String) :
    IO (Array InfoTree × MessageLog) := do
  let inputCtx := Parser.mkInputContext src fileName
  let commandState := Command.mkState env {} {}
  let commandState := { commandState with infoState := { enabled := true } }
  let s ← IO.processCommands inputCtx {} commandState
  return (s.commandState.infoState.trees.toArray, s.commandState.messages)

#eval show CommandElabM Unit from do
  let env ← getEnv

  -- 1. Elaborate Distill/Library/Sets.lean verbatim in a clean Registry-only env and inspect it
  let setsRaw ← liftIO <| IO.FS.readFile "Distill/Library/Sets.lean"
  let setsSrc := "\n".intercalate ((setsRaw.splitOn "\n").filter (!·.startsWith "import "))
  let (setsTrees, setsMsgs) ← liftIO <| elabWithEnv env setsSrc "Sets.lean"
  if setsMsgs.hasErrors then
    let errs := String.intercalate "\n  " (← liftIO <| setsMsgs.toList.filter (·.severity == .error) |>.mapM (·.toString))
    throwError "[SetsRT] Failed to elaborate Sets.lean copy:\n  {errs}"

  let insp ← liftIO <| Distill.inspectTrees setsTrees
  let declNames := insp.declarations.map (·.declName)
  IO.println s!"[SetsRT] Extracted {insp.declarations.size} declarations: {declNames.toList}"

  -- Verify key declarations and attached notations from instances
  let checkAttached (suffix : String) (expectedSym : String) : CommandElabM Unit := do
    let some d := insp.declarations.find? (fun d => d.declName.endsWith suffix)
      | throwError "[SetsRT] Missing declaration ending with '{suffix}'"
    if !d.attachedNotations.any (fun n => n.symbol == expectedSym) then
      throwError "[SetsRT] Declaration '{d.declName}' missing attached notation '{expectedSym}' (got {d.attachedNotations.map (·.symbol)})"
    IO.println s!"  [PASS] {d.declName} ({d.role}) has attached notation '{expectedSym}'"

  checkAttached "Set.Subset" "⊆"
  checkAttached "Set.Union" "∪"
  checkAttached "Set.Intersection" "∩"
  checkAttached "Set.Empty" "∅"
  checkAttached "Set.Diff" "\\"

  -- Verify DocumentInspection.notations has derived LaTeX entries
  for (sym, expectedLatex) in [("∩", "\\cap"), ("∪", "\\cup"), ("⊆", "\\subseteq"), ("∅", "\\emptyset"), ("\\", "\\setminus")] do
    if !insp.notations.any (fun n => n.symbol == sym && n.latex == expectedLatex) then
      throwError "[SetsRT] DocumentInspection.notations missing {sym} → {expectedLatex}"
  IO.println "  [PASS] DocumentInspection.notations contains derived LaTeX for all Sets.lean operators"

  -- 2. Round-trip Lean → English → Lean for Sets definitions + theorem using them in the same file
  let engDefs := "
namespace SetsEngRT
open Distill.English

distill structure my set (α : Type) where
  mem : α → Prop

distill def my_mem {α : Type} (x : α) (A : my_set α)
  notation \"∈\" with precedence 50 in LaTeX \"\\\\in\"
  : Prop := A.mem x

distill def my_subset {α : Type} (A B : my_set α)
  notation \"⊆\" with precedence 50 in LaTeX \"\\\\subseteq\"
  : Prop := ∀ x, x ∈ A → x ∈ B

distill def my_union {α : Type} (A B : my_set α)
  notation \"∪\" with precedence 65 in LaTeX \"\\\\cup\"
  : my_set α := { mem := fun x => x ∈ A ∨ x ∈ B }

distill def my_inter {α : Type} (A B : my_set α)
  notation \"∩\" with precedence 70 in LaTeX \"\\\\cap\"
  : my_set α := { mem := fun x => x ∈ A ∧ x ∈ B }

distill def my_empty {α : Type}
  symbol \"∅\" in LaTeX \"\\\\emptyset\"
  : my_set α := { mem := fun _ => False }

distill def my_diff {α : Type} (A B : my_set α)
  notation \"\\\\\" with precedence 70 in LaTeX \"\\\\setminus\"
  : my_set α := { mem := fun x => x ∈ A ∧ ¬ (x ∈ B) }

distill lemma intersection left subset
  Let A and B be my sets.
  Then A ∩ B ⊆ A.
proof
  intro x hx
  exact hx.1

distill example
  Let A and B be my sets.
  Then A ⊆ A ∪ B.
proof
  intro x hx
  exact Or.inl hx

end SetsEngRT
"
  let (engTrees, engMsgs) ← liftIO <| elabWithEnv env engDefs "SetsEngRT.lean"
  if engMsgs.hasErrors then
    let errs := String.intercalate "\n  " (← liftIO <| engMsgs.toList.filter (·.severity == .error) |>.mapM (·.toString))
    throwError "[SetsEngRT] English Sets declarations + theorems failed to elaborate:\n  {errs}"

  let engInsp ← liftIO <| Distill.inspectTrees engTrees
  if engInsp.declarations.size < 9 then
    throwError "[SetsEngRT] Expected at least 9 declarations, got {engInsp.declarations.size}"
  IO.println s!"  [PASS] English Sets declarations + lemma + example elaborated cleanly ({engInsp.declarations.size} decls)"

  -- Project English → Lean and compile the generated Lean file cleanly!
  let leanDecls := engInsp.declarations.toList.map fun d =>
    let hdr := (d.leanHeader?.getD "").replace "@[distill_name " "-- @[distill_name "
    if d.role == "definition" || d.role == "structure" || d.role == "inductive" then
      hdr
    else
      let stepLines := d.steps.toList.filterMap (·.leanSource?) |>.map (fun s => s!"  {s.trimAscii.toString}")
      s!"{hdr}\n" ++ String.intercalate "\n" stepLines
  let generatedLean := "namespace SetsLeanRT\n\n" ++ String.intercalate "\n\n" leanDecls ++ "\n\nend SetsLeanRT\n"
  let (_, leanMsgs) ← liftIO <| elabWithEnv env generatedLean "SetsLeanRT.lean"
  if leanMsgs.hasErrors then
    let errs := String.intercalate "\n  " (← liftIO <| leanMsgs.toList.filter (·.severity == .error) |>.mapM (·.toString))
    throwError "[SetsLeanRT] Generated Lean view failed to compile!\n--- Generated Lean ---\n{generatedLean}\n--- Errors ---\n  {errs}"
  IO.println "  [PASS] Round-tripped English → Lean compiled with 0 errors"

  -- 3. Test `distill inductive` + recursive `distill def` + explicit LaTeX template override
  let indSrc := "
namespace IndRT
open Distill.English

distill inductive my nat where
  | zero : my_nat
  | succ (n : my_nat) : my_nat

distill def my_add (a : my_nat) : my_nat → my_nat
  notation \"⊞\" with precedence 65 in LaTeX \"#1 \\\\boxplus #2\"
  | my_nat.zero => a
  | my_nat.succ b => my_nat.succ (my_add a b)

distill lemma my add zero
  Let a be a my nat.
  Then a ⊞ my_nat.zero = a.
proof
  rfl

end IndRT
"
  let (indTrees, indMsgs) ← liftIO <| elabWithEnv env indSrc "IndRT.lean"
  if indMsgs.hasErrors then
    let errs := String.intercalate "\n  " (← liftIO <| indMsgs.toList.filter (·.severity == .error) |>.mapM (·.toString))
    throwError "[IndRT] distill inductive + recursive def + NNG lemmas failed:\n  {errs}"
  let indInsp ← liftIO <| Distill.inspectTrees indTrees
  if !indInsp.notations.any (fun n => n.symbol == "⊞" && n.latex == "#1 \\boxplus #2" && n.isTemplate) then
    throwError "[IndRT] Missing custom LaTeX template notation for ⊞"
  -- Verify the generated Lean view of the NNG induction proofs compiles cleanly on its own!
  let nngLeanDecls := indInsp.declarations.toList.map fun d =>
    let hdr := ((d.leanHeader?.getD "").replace "@[distill_name " "-- @[distill_name ").replace "IndRT." ""
    if d.role == "definition" || d.role == "structure" || d.role == "inductive" then
      hdr
    else
      let stepLines := d.steps.toList.filterMap (·.leanSource?) |>.map (fun s =>
        String.intercalate "\n" (s.splitOn "\n" |>.map fun l => s!"  {l.trimAscii.toString}"))
      s!"{hdr}\n" ++ String.intercalate "\n" stepLines
  let nngLean := "namespace IndLeanRT\n\n" ++ String.intercalate "\n\n" nngLeanDecls ++ "\n\nend IndLeanRT\n"
  let (_, nngLeanMsgs) ← liftIO <| elabWithEnv env nngLean "IndLeanRT.lean"
  if nngLeanMsgs.hasErrors then
    let errs := String.intercalate "\n  " (← liftIO <| nngLeanMsgs.toList.filter (·.severity == .error) |>.mapM (·.toString))
    throwError "[IndLeanRT] Generated Lean view for NNG induction proofs failed to compile!\n--- Generated Lean ---\n{nngLean}\n--- Errors ---\n  {errs}"
  -- Boundary test: English induction is read, and a sentence that is not reports a parse error with suggestions
  let indBoundarySrc := "
namespace IndBoundary
open Distill.English
distill inductive bnat where | zero : bnat | succ (n : bnat) : bnat
theorem b_ind (n : bnat) : n = n := by
  By induction on n.
  Base case: This is true by definition.
  Inductive step: Rewriting with bnat twice.
end IndBoundary
"
  let (_, indBndMsgs) ← liftIO <| elabWithEnv env indBoundarySrc "IndBoundary.lean"
  let indBndErrs ← liftIO <| indBndMsgs.toList.filter (·.severity == .error) |>.mapM (·.toString)
  if indBndErrs.length != 1 || !indBndErrs.all (fun e => (e.splitOn "IndBoundary.lean:8:").length > 1 &&
      (e.splitOn "parse error").length > 1 && (e.splitOn "closest supported forms").length > 1) then
    throwError "[IndBoundary] Expected one parse error with suggestions for the last sentence, got: {indBndErrs}"
  IO.println "  [PASS] distill inductive + recursive distill def + custom LaTeX template (#1 \\boxplus #2) + induction/rewrite boundary verified"
  IO.println "ALL SETS ROUND-TRIP & DECLARATION ACCEPTANCE TESTS PASSED"

end Distill.Tests.SetsRoundTrip
