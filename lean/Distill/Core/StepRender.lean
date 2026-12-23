import Distill.Core.Moves

/-!
# Explaining more tactics

`@[distill_step_render myTactic]` marks a function that puts steps by `myTactic` into words. It sees
the goals as expressions, so it can look at what the step proved instead of how it was printed.
-/

namespace Distill.Core

open Lean Meta

/-- What a case of a split gives: some facts, and any objects that they are about. -/
structure CaseFacts where
  facts : Array Formula := #[]
  objects : Array Name := #[]
  deriving Inhabited

/-- A goal that a step leaves, and what is new in it if there are several. -/
structure Branch where
  goal : Formula
  gives : CaseFacts := {}
  /-- What an extensionality lemma has already introduced in the goal, and where it was applied. -/
  intro : Array (Intro Formula) := #[]
  introNames : Array Name := #[]
  introSpan : RpcSpan := default
  /-- What else leads from the claim of this part to the goal, after `intro`. -/
  moves : Array (Move Formula Reason) := #[]
  /-- There is no other case, so it needs no heading. -/
  isOnly : Bool := false
  /-- In a proof by induction, whether this is the step and not a base case. -/
  induction? : Option Bool := none
  /-- The object that the induction hypothesis is about. -/
  hypothesisFor? : Option Formula := none
  hypothesis? : Option Formula := none
  deriving Inhabited

/-- A step that Distill cannot explain by itself. -/
structure StepRenderInput where
  /-- The first word of a tactic, or `term` for a proof term. -/
  tactic : String
  /-- The Lean source of the step. -/
  source : String
  goal? : Option Formula
  /-- The goals it leaves. -/
  branches : Array Branch
  deriving Inhabited

structure StepRenderOutput where
  kind : StepKind
  phrase : Phrase
  deriving Inhabited

abbrev StepRenderFn := StepRenderInput → MetaM (Option StepRenderOutput)

unsafe def mkDistillStepRenderAttr : IO (KeyedDeclsAttribute StepRenderFn) :=
  KeyedDeclsAttribute.init {
    builtinName := .anonymous
    name := `distill_step_render
    descr := "Distill Lean→English step informalizer for custom constructs"
    valueTypeName := ``Distill.Core.StepRenderFn
    evalKey := fun _ stx => return (← Attribute.Builtin.getIdent stx).getId
  }

@[implemented_by mkDistillStepRenderAttr]
opaque mkDistillStepRenderAttrSafe : IO (KeyedDeclsAttribute StepRenderFn)

initialize distillStepRenderAttr : KeyedDeclsAttribute StepRenderFn ←
  mkDistillStepRenderAttrSafe

end Distill.Core
