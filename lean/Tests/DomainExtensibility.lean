import Lean
import Distill

/-!
# New Domain Extensibility Test: Functions (`Injective`, `Surjective`, `Bijective`, `∘`)

Verifies that extending Distill to a brand-new mathematical domain requires **zero** edits
to `Distill/English/*`: only `@[distill_name]`, `@[distill_ext]`, and `@[distill_unfold]`.

Tests:
1. Domain definitions + attributes (`injective`, `surjective`, `bijective`, `composition`, `funext`)
2. 4 theorems proved in pure Distill English (`id_injective`, `comp_injective`,
   `bijective_injective`, `comp_id_left`) with 0 `sorry` and 0 spurious `must_use` warnings.
3. Adversarial soundness: an invalid Functions proof (`Surjective f → Injective f`) is rejected.
4. Expandable implicit details: `Distill.inspectTrees` + `Distill.expandStepInTrees` surface
   the implicit `funext`/unfold automation steps as expandable children.
-/

namespace Distill.Tests.Functions

open Lean Meta Elab Command Distill Distill.Core Distill.English

/-- A function `f : α → β` is injective if `f x = f y` implies `x = y`. -/
@[distill_name injective]
def FnInjective {α β : Type _} (f : α → β) : Prop :=
  ∀ x y, f x = f y → x = y

/-- A function `f : α → β` is surjective if every `y : β` has a preimage `x : α`. -/
@[distill_name surjective]
def FnSurjective {α β : Type _} (f : α → β) : Prop :=
  ∀ y, ∃ x, f x = y

/-- A function `f : α → β` is bijective if it is both injective and surjective. -/
@[distill_name bijective]
def FnBijective {α β : Type _} (f : α → β) : Prop :=
  FnInjective f ∧ FnSurjective f

/-- Function composition `(g ∘' f) x = g (f x)`. -/
@[distill_name composition]
def FnComp {α β γ : Type _} (g : β → γ) (f : α → β) : α → γ :=
  fun x => g (f x)

-- Register Lean's built-in `funext` as a domain extensionality lemma for functions.
attribute [distill_ext] funext

-- 1. Identity function is injective (pure English)
theorem id_injective_eng {α : Type _} : FnInjective (fun x : α => x) := by
  Let x.
  Let y.
  Suppose that x = y.
  Therefore x = y.

-- 2. Composition of injective functions is injective (pure English)
theorem comp_injective_eng {α β γ : Type _} (f : α → β) (g : β → γ)
    (hf : FnInjective f) (hg : FnInjective g) : FnInjective (FnComp g f) := by
  Let x.
  Let y.
  Suppose that g (f x) = g (f y).
  Because FnInjective g and g (f x) = g (f y), we have that f x = f y by the definition of injective.
  Because FnInjective f and f x = f y, we have that x = y by the definition of injective.
  Therefore x = y.

-- 3. Every bijective function is injective (pure English)
theorem bijective_injective_eng {α β : Type _} (f : α → β)
    (h : FnBijective f) : FnInjective f := by
  Since FnBijective f, FnInjective f by the definition of bijective.

-- 4. Left identity of composition using registered `@[distill_ext] funext` (pure English)
theorem comp_id_left_eng {α β : Type _} (f : α → β) :
    FnComp (fun y => y) f = f := by
  Let x.
  Therefore f x = f x by the definition of composition.

private def elabWithEnv (env : Environment) (src : String) (fileName : String) :
    IO (Array InfoTree × MessageLog) := do
  let inputCtx := Parser.mkInputContext src fileName
  let commandState := Command.mkState env {} {}
  let commandState := { commandState with infoState := { enabled := true } }
  let s ← IO.processCommands inputCtx {} commandState
  return (s.commandState.infoState.trees.toArray, s.commandState.messages)

#eval show MetaM Unit from do
  for nm in [``id_injective_eng, ``comp_injective_eng, ``bijective_injective_eng, ``comp_id_left_eng] do
    let axs ← Lean.collectAxioms nm
    if axs.contains ``sorryAx then
      throwError "{nm} depends on sorryAx!"

#eval show CommandElabM Unit from do
  let env ← getEnv

  -- 1. Verify invalid Functions proof (Surjective → Injective) is rejected
  let badCode :=
    "open Distill Distill.English Distill.Tests.Functions\n" ++
    "theorem bad_surj_inj {α β : Type _} (f : α → β) (h : FnSurjective f) : FnInjective f := by\n" ++
    "  Let x.\n" ++
    "  Let y.\n" ++
    "  Suppose that f x = f y.\n" ++
    "  Therefore x = y.\n"
  let (_, badMsgs) ← liftIO <| elabWithEnv env badCode "bad_fn.lean"
  if !badMsgs.hasErrors then
    throwError "SOUNDNESS FAILURE: invalid Functions proof (Surjective → Injective) was accepted!"

  -- 2. Verify expandable implicit details are surfaced via `inspectTrees` + `expandStepInTrees`
  let goodCode :=
    "open Distill Distill.English Distill.Tests.Functions\n" ++
    "theorem demo_ext {α β : Type _} (f : α → β) : FnComp (fun y => y) f = f := by\n" ++
    "  Let x.\n" ++
    "  Therefore f x = f x by the definition of composition.\n"
  let (gTrees, gMsgs) ← liftIO <| elabWithEnv env goodCode "good_fn.lean"
  if gMsgs.hasErrors then
    let errs := String.intercalate "; " (← liftIO <| gMsgs.toList.mapM (·.toString))
    throwError "unexpected error in good_fn.lean: {errs}"
  let doc ← liftIO <| Distill.inspectTrees gTrees
  let some decl := doc.declarations.find? (·.declName == "demo_ext")
    | throwError "demo_ext not found in inspectTrees output"
  let expandable := decl.steps.filter (·.hasExpansion)
  if expandable.isEmpty then
    throwError "expected at least one step with hasExpansion := true (implicit funext/unfold detail)"
  let expanded ← liftIO <| Distill.expandStepInTrees gTrees { decl := decl.declName, stepId := expandable[0]!.id }
  if expanded.isEmpty then
    throwError "expected Distill.expandStepInTrees to return non-empty implicit detail steps"

  -- 3. Verify every English step stores BOTH englishSource? and leanSource?, and convertStep(English -> Lean) works
  for st in decl.steps do
    if st.englishSource?.isNone || st.leanSource?.isNone then
      throwError "step {st.id} missing dual English/Lean source: eng={repr st.englishSource?}, lean={repr st.leanSource?}"
  let conv0 ← liftIO <| Distill.convertStepInTrees gTrees { decl := decl.declName, stepId := decl.steps[0]!.id, targetMode := "lean" }
  if !conv0.ok || conv0.replacement?.getD "" != "apply funext\nintro x" then
    throwError "expected English->Lean conversion 'apply funext; intro x', got {repr conv0}"
  -- 4. Verify user-review regressions on subset_property_of_intersection:
  --    (a) `By the definition of subset, it suffices...` emits NO `change` tactic (`leanSource? == none`)
  --    (b) `Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection.` converts to verified `exact ⟨...⟩` (not broken `grind`)
  --    (c) Omitting `By the definition of subset...` records an expandable implicit `unfold` detail on `Let x ∈ C.`
  let subWithSuff :=
    "open Distill Distill.English\n" ++
    "theorem sub_with_suff {α : Type} {A B C : Set α} (hCA : C ⊆ A) (hCB : C ⊆ B) : C ⊆ A ∩ B := by\n" ++
    "  By the definition of subset, it suffices to show that if x ∈ C, x ∈ A ∩ B.\n" ++
    "  Let x ∈ C.\n" ++
    "  Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.\n" ++
    "  Similarly, because C ⊆ B and x ∈ C, we have that x ∈ B by the definition of subset.\n" ++
    "  Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection.\n"
  let (sTrees, sMsgs) ← liftIO <| elabWithEnv env subWithSuff "sub_suff.lean"
  if sMsgs.hasErrors then
    throwError "unexpected error in sub_suff.lean"
  let sDoc ← liftIO <| Distill.inspectTrees sTrees
  let some sDecl := sDoc.declarations.find? (·.declName == "sub_with_suff")
    | throwError "sub_with_suff not found"
  if sDecl.steps[0]!.leanSource?.isSome then
    throwError "expected NO `change` tactic for definitional suffices step, got {repr sDecl.steps[0]!.leanSource?}"
  let closeLean := sDecl.steps.back!.leanSource?.getD ""
  if !closeLean.startsWith "exact ⟨" then
    throwError "expected verified `exact ⟨...⟩` for intersection close step, got: {closeLean}"

  let subNoSuff :=
    "open Distill Distill.English\n" ++
    "theorem sub_no_suff {α : Type} {A B C : Set α} (hCA : C ⊆ A) (hCB : C ⊆ B) : C ⊆ A ∩ B := by\n" ++
    "  Let x ∈ C.\n" ++
    "  Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.\n" ++
    "  Similarly, because C ⊆ B and x ∈ C, we have that x ∈ B by the definition of subset.\n" ++
    "  Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection.\n"
  let (nTrees, nMsgs) ← liftIO <| elabWithEnv env subNoSuff "sub_nosuff.lean"
  if nMsgs.hasErrors then
    throwError "unexpected error in sub_nosuff.lean"
  let nDoc ← liftIO <| Distill.inspectTrees nTrees
  let some nDecl := nDoc.declarations.find? (·.declName == "sub_no_suff")
    | throwError "sub_no_suff not found"
  if !nDecl.steps[0]!.hasExpansion || (nDecl.steps[0]!.children.filter (·.origin == "generated")).isEmpty then
    throwError "expected implicit unfold detail on `Let x ∈ C.` when suffices line is omitted"

  IO.println s!"DOMAIN EXTENSIBILITY (FUNCTIONS) & VERIFIED CONVERSIONS PASSED: close={closeLean}, ext={conv0.replacement?.getD ""}, implicitUnfold={nDecl.steps[0]!.children[0]!.englishSource?.getD ""}"

end Distill.Tests.Functions
