import Distill

/-!
# Models

Whether Lean says what the English says cannot be found out by reading the Lean again: a mistake that was made before the first expression
is in both. So this asks what a mathematician would ask. Which sets are there that satisfy the definition? The empty set, a set with one
element, and the field with two elements, where 2 = 0, tell a definition from most of the ones that look like it.

Each definition has a model that it must have, or one that it must not have, for what the English says.
-/

namespace Distill.Tests.Models

open Lean Elab Command Distill Distill.English

private def errorsOf (source : String) : CommandElabM (Array String) := do
  let source := "open Distill Distill.English\nset_option linter.unusedVariables false\n" ++ source
  let result ← IO.processCommands (Parser.mkInputContext source "models.lean") {} (Command.mkState (← getEnv) {} {})
  result.commandState.messages.toArray.filter (·.severity == .error) |>.mapM (·.data.toString)

private def report (wrong : Array String) : CommandElabM Unit :=
  unless wrong.isEmpty do throwError "{"\n\n".intercalate wrong.toList}"

/-! ## The field with two elements -/

private def field (law : String) := s!"distill def special field
  A special field is a set K with binary operations + and * and distinct elements 0 and 1 such that for all a, b, c ∈ K:
{law}  - (a + b) + c = a + (b + c).
  - a + b = b + a.
  - a + 0 = a.
  - There exists x ∈ K such that a + x = 0.
  - (a * b) * c = a * (b * c).
  - a * b = b * a.
  - a * 1 = a.
  - If a ≠ 0, then there exists x ∈ K such that a * x = 1.
  - a * (b + c) = a * b + a * c.
"

/-- `Fin 2` with `count` laws after the one that says that 0 and 1 are different -/
private def twoElements (count : Nat) : String :=
  let laws := (List.range count).map fun i => s!"  law{i + 1} := by decide\n"
  "@[instance_reducible] def two : SpecialField (Fin 2) where
  toAdd := ⟨fun a b => a + b⟩
  toMul := ⟨fun a b => a * b⟩
  toZero := ⟨0⟩
  toOne := ⟨1⟩
  distinct := by decide
" ++ String.join laws

run_cmd do
  let mut wrong := #[]
  -- It is a field.
  let errors ← errorsOf (field "" ++ twoElements 9)
  unless errors.isEmpty do wrong := wrong.push s!"the field with two elements is no field: {errors}"
  -- In it, 1 + 1 = 0.
  for law in ["  - 1 + 1 ≠ 0.\n", "  - (1 + 1) + (1 + 1) ≠ 1 + 1.\n", "  - 0 ≠ 1 + 1.\n", "  - a + a = 0 only if a = 0.\n"] do
    if (← errorsOf (field law ++ twoElements 10)).isEmpty then wrong := wrong.push s!"has a model with two elements: {law}"
  for law in ["  - 1 + 1 = 0.\n", "  - a + a = 0.\n"] do
    let errors ← errorsOf (field law ++ twoElements 10)
    unless errors.isEmpty do wrong := wrong.push s!"has no model with two elements: {law}{errors}"
  -- Nobody has said what 2 is.
  for law in ["  - 2 + 2 ≠ 2.\n", "  - 2 ≠ 0.\n", "  - 1 ≠ 2.\n", "  - 5 < 7.\n"] do
    if (← errorsOf (field law)).isEmpty then wrong := wrong.push s!"is read: {law}"
  -- And if somebody does say it
  let errors ← errorsOf (field "  - (2 : Nat) + 2 ≠ 2.\n" ++ twoElements 10)
  unless errors.isEmpty do wrong := wrong.push s!"a law about natural numbers: {errors}"
  report wrong

/-! ## The same in theorems and proofs -/

run_cmd do
  let ring := "distill def ring
  A ring is a set R with binary operations + and * and elements 0 and 1 such that for all a, b ∈ R:
  - a + b = b + a.
"
  let mut wrong := #[]
  for (statement, isRead) in [("Then 0 + 1 = 1 + 0.", true), ("Then 2 + 2 ≠ 2.", false), ("Suppose that 2 = 1.\n  Then 0 = 1.", false),
      ("Then 1 = 2 or 1 ≠ 2.", false), ("Then (2 : Nat) = 2.", true), ("Let n be a natural number.\n  Then n + 2 = 2 + n.", true)] do
    let errors ← errorsOf (ring ++ s!"distill theorem t\n  Let R be a ring.\n  {statement}\nproof\n  Proof omitted.\n")
    unless errors.isEmpty == isRead do wrong := wrong.push s!"{statement}: {errors}"
  -- What was read is about the ring.
  let errors ← errorsOf (ring ++ "distill theorem t
  Let R be a ring.
  Then 0 + 1 = 1 + 0.
proof
  By the definition of ring, 0 + 1 = 1 + 0.
example (R : Type) [Ring R] : (0 : R) + 1 = 1 + 0 := t R
")
  unless errors.isEmpty do wrong := wrong.push s!"not about the ring: {errors}"
  if (← errorsOf (ring ++ "example (R : Type) [Ring R] (a : R) : a = a := by\n  We have 2 + 2 ≠ 2.\n  Then a = a.\n")).isEmpty then
    wrong := wrong.push "read in a proof"
  report wrong

/-! ## The empty set -/

private def sample (law : String) := s!"distill def sample
  A sample is a set K with a relation ≤ such that for all a, b ∈ K:
  - {law}
"

private def empty := "@[instance_reducible] def nothing : Sample Empty where
  toLE := ⟨fun a _ => a.elim⟩
  law1 := by intro a; exact a.elim
"

run_cmd do
  let mut wrong := #[]
  for law in ["There exists b ∈ K such that b ≤ b.", "a ≤ a.", "There exists c ∈ K such that a ≤ c.", "There exist c, d ∈ K such that c ≤ d."] do
    let errors ← errorsOf (sample law ++ empty)
    unless errors.isEmpty do wrong := wrong.push s!"for all a, b ∈ K: {law}\nholds in the empty set: {errors}"
  -- With an element, "for all a" makes no difference.
  let errors ← errorsOf "distill def pointed
  A pointed is a set K with an element 0 and a relation ≤ such that for all a, b ∈ K:
  - 0 ≤ 0.
example [Pointed K] : (0 : K) ≤ 0 := Pointed.law1
"
  unless errors.isEmpty do wrong := wrong.push s!"quantified without need: {errors}"
  report wrong

/-! ## A law is a claim -/

run_cmd do
  let mut wrong := #[]
  for law in ["K.", "Nat.", "a.", "0.", "a + a.", "If K, then a = 0.", "a = 0 or K."] do
    let source := s!"distill def suspect\n  A suspect is a set K with a binary operation + and an element 0 such that for all a ∈ K:\n  - {law}\n"
    if (← errorsOf source).isEmpty then wrong := wrong.push s!"a law: {law}"
  for statement in ["Suppose that Nat.\n  Then P or not P.", "Suppose that n.\n  Then n = n.", "Then Nat.", "Then n."] do
    let source := s!"distill theorem t\n  Let P be a proposition.\n  Let n be a natural number.\n  {statement}\nproof\n  Proof omitted.\n"
    if (← errorsOf source).isEmpty then wrong := wrong.push s!"a statement: {statement}"
  for source in ["distill def thing\n  A thing consists of an integer n such that Nat.\n",
      "distill def thing\n  A thing consists of an integer n such that:\n  - n.\n"] do
    if (← errorsOf source).isEmpty then wrong := wrong.push s!"a member: {source}"
  report wrong

end Distill.Tests.Models
