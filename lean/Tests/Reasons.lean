import Distill

/-!
# Reasons are true

A reason names what a step really uses: theorems about the objects of the proof, and a definition
only if the step does not work without unfolding it.
-/

open Lean Elab Command Distill.Core

namespace Distill.Tests.Reasons

/-- What Distill finds in `src`, which has no errors, and what it says about it. -/
def inspectWithMessages (src : String) : CommandElabM (DocumentInspection × MessageLog) := do
  let input := Parser.mkInputContext src "reasons.lean"
  let state := { Command.mkState (← getEnv) {} (Elab.async.set {} true) with infoState := { enabled := true } }
  let s ← IO.processCommands input {} state
  let s := s.commandState
  if s.messages.hasErrors then
    throwError "{← s.messages.toList.mapM (·.toString)}\n{src}"
  return (← Distill.inspectTreesWithMessages s.infoState.trees.toArray s.messages, s.messages)

def inspect (src : String) : CommandElabM DocumentInspection := return (← inspectWithMessages src).1

/-- The English of the steps of each declaration in `src`, by name. -/
def stepsOf (src : String) : CommandElabM (String → List String) := do
  let doc ← inspect src
  return fun name => ((doc.declarations.find? (·.declName == name)).map fun d =>
    d.steps.toList.map (·.englishSource?.getD "")).getD ["no such declaration"]

def expect (steps : String → List String) (name : String) (expected : List String) :
    CommandElabM Unit := do
  if steps name != expected then throwError "{name}: {steps name}"

set_option Elab.async false in
#eval show CommandElabM Unit from do
  let steps ← stepsOf <| "\n".intercalate [
    "open Distill Distill.Set",
    -- A lemma whose variables have the same names as others in the proof.
    "theorem or_fact {a b : Prop} : a ∨ b ↔ b ∨ a := ⟨Or.symm, Or.symm⟩",
    "theorem clash (a b : Prop) (h : a ∨ b) : b ∨ a := or_fact.1 h",
    -- Nothing to cite.
    "theorem is_true : True := trivial",
    "theorem self_iff (p : Prop) : p ↔ p := Iff.rfl",
    "theorem unfolds {α : Type} (A B : Set α) (x : α) : x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B := Iff.rfl",
    -- Mentions intersections, and does not unfold them.
    "theorem mentions {α : Type} (A B : Set α) (p : Prop) (h : A ∩ B = A ∧ p) : A ∩ B = A := h.1",
    -- Lean finds the instance. It is not a step.
    "class Good (n : Nat) : Prop where pos : 0 < n",
    "instance good_succ (n : Nat) : Good (n + 1) := ⟨Nat.succ_pos n⟩",
    "theorem pos_of_good (n : Nat) [Good n] : 0 < n := Good.pos",
    "theorem uses_instance (n : Nat) : 0 < n + 1 := pos_of_good (n + 1)"]
  expect steps "clash" ["Since a or b, b or a by or fact."]
  expect steps "is_true" ["Therefore, True."]
  expect steps "self_iff" ["Therefore, p if and only if p."]
  expect steps "unfolds" ["By the definition of intersection, x ∈ A ∩ B if and only if x ∈ A and x ∈ B."]
  expect steps "mentions" ["In particular, A ∩ B = A."]
  expect steps "uses_instance" ["By pos of good, 0 < n + 1."]

end Distill.Tests.Reasons
