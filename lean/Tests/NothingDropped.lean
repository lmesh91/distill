import Distill.Course

/-!
# Every part of a sentence in a proof is carried out

Lean checks that the theorem is true, and that says nothing about the English of its proof. "Base case: n = 5." once
passed in an induction that begins at 0, and so did whatever came after the first clause of a sentence with steps
indented under it.

- A sentence that says something else in the same place is refused, with or without steps under it.
- The usual ways to write it are read.
- A number has the kind that its author gave it, in every kind of sentence.
-/

namespace Distill.Tests.NothingDropped

open Lean Elab Command Distill Distill.English

/-- What Distill tells the author of a proof that is wrong or not finished. -/
def errorsOf (source : String) : CommandElabM (Array String) := do
  let source := "open Distill Distill.English\n" ++ source
  let state := Command.mkState (← getEnv) {} {}
  let result ← IO.processCommands (Parser.mkInputContext source "proof.lean") {} state
  result.commandState.messages.toArray.filter (·.severity != .information) |>.mapM (·.data.toString)

def accepts (source : String) : CommandElabM Unit := do
  let errors ← errorsOf source
  unless errors.isEmpty do throwError "This is right:\n{source}\nand it is refused: {errors}"

def refuses (source : String) : CommandElabM Unit := do
  if (← errorsOf source).isEmpty then throwError "This is wrong, and nobody says so:\n{source}"

/-! ## Parts that are announced -/

#eval show CommandElabM Unit from do
  let relation := fun (announcement : String) => "distill theorem t
  Let R be a relation on ℤ. Suppose R is reflexive. Suppose R is symmetric. Suppose R is transitive. Then R is an equivalence relation.
proof
  " ++ announcement ++ "
  Then R is reflexive.
  Then R is symmetric.
  Then R is transitive.
"
  accepts (relation "We prove all parts.")
  refuses (relation "We prove both parts.")
  let twice := fun (announcement : String) => "distill theorem t
  Let A, B, and C be sets. Suppose A ⊆ B. Suppose B ⊆ A. Then A ⊆ B and B ⊆ A ∪ C.
proof
  It suffices to show that A ⊆ B and B ⊆ A ∪ C.
" ++ announcement ++ "  Then A ⊆ B.
  Let x ∈ B. Then x ∈ A ∪ C.
"
  accepts (twice "  We prove both parts.\n")
  refuses (twice "  We prove both parts.\n  We prove both parts.\n")

/-! ## Induction -/

def induction (layout : String → String) (base step : String) : String :=
  s!"example (n : Nat) : n + 0 = n := by
  We use induction on n.
  {base}
{layout "We have 0 + 0 = 0."}
  Inductive step: {step}
{layout "We have (n + 1) + 0 = n + 1."}
"

run_cmd
  for layout in #[("    " ++ ·), ("  " ++ ·)] do
    for base in #["Base case: n = 0.", "Base case:"] do
      for step in #["Assume that n + 0 = n.", "Suppose n + 0 = n.", "Let n be a natural number such that n + 0 = n.",
          "Suppose that the claim holds for n."] do
        accepts (induction layout base step)
      for step in #["Assume that 3 = 4.", "Assume that n + 1 = n.", "Suppose that the claim holds for n, and that 3 = 4.",
          "Let n be a natural number such that n = 7."] do
        refuses (induction layout base step)
    for base in #["Base case: n = 5.", "Base case: 0 = 1.", "Base case: n = 0, so 2 = 3."] do
      refuses (induction layout base "Assume that n + 0 = n.")

/-! ## The rest of a sentence with steps under it -/

run_cmd
  for (statement, proofs) in #[
      ("(P Q : Prop) (h : P ∨ Q) (p : P → Q) : Q", #[
        ("We argue by cases on P ∨ Q", "\n    Case 1: P.\n      Then Q.\n    Case 2: Q.\n      Then Q.")]),
      (": ∃ x : Nat, x = 2", #[("Take x = 2", "\n    We have x = 2.")]),
      ("(P : Prop) (h : P) : P", #[("We show that P", "\n    Then P.")]),
      ("(P Q : Prop) (h : P) (p : P → Q) : Q", #[("Suppose for contradiction that ¬ Q", "\n    We have Q.\n    This is a contradiction.")])] do
    for (sentence, steps) in proofs do
      accepts s!"example {statement} := by\n  {sentence}.{steps}\n"
      for rest in #[", so (2 : Nat) = 3", ", and (2 : Nat) = 3", "; then (2 : Nat) = 3"] do
        -- After a supposition that is absurd, everything follows, and Distill says so.
        unless sentence.startsWith "Suppose for contradiction" do
          refuses s!"example {statement} := by\n  {sentence}{rest}.{steps}\n"

/-! ## What a counterexample is, and why -/

run_cmd
  let source (sentence : String) := s!"example : ¬ ∀ n : Int, n > 5 := by\n  {sentence}\n"
  for right in #["The integer 3 is a counterexample.", "The integer 3 is a counterexample, because ¬ (3 : Int) > 5.", "3 is a counterexample."] do
    accepts (source right)
  for wrong in #["The set 3 is a counterexample.", "The integer 3 is a counterexample, because ¬ (7 : Int) > 5.",
      "The integer 3 is a counterexample, and (2 : Nat) = 3."] do
    refuses (source wrong)

/-! ## What a calculation is based on -/

run_cmd
  let source (reason : String) :=
    s!"example (a b c d : Nat) (h : a = b) (k : b = c) (_ : a = d) : a = c := by\n  Since {reason}, a = b = c.\n"
  accepts (source "a = b and b = c")
  for wrong in #["a = d and b = c", "a = b and d = 5", "a = b and (2 : Nat) = 3"] do refuses (source wrong)

/-! ## Numbers keep their kind: 1 - 2 is 0 among the natural numbers, and is not 0 among the integers -/

run_cmd
  let integer := "(1 : Int) - 2 = 0"
  let natural := "(1 : Nat) - 2 = 0"
  for steps in #["We have NAT.\n  Thus, INT.", "It suffices to show that NAT.\n  We have NAT.", "Since NAT, INT."] do
    let source := s!"example (P : Prop) (h : P) : {integer} := by\n  {steps}\n"
    refuses ((source.replace "NAT" natural).replace "INT" integer)
  for (steps, isRight) in #[("Suppose that INT.\n  This is a contradiction.", true),
      ("Suppose for contradiction that INT.\n  This is a contradiction.", true),
      ("Suppose that NAT.\n  This is a contradiction.", false),
      ("Suppose for contradiction that NAT.\n  This is a contradiction.", false)] do
    let source := s!"example : ¬ ({integer}) := by\n  {steps}\n"
    (if isRight then accepts else refuses) ((source.replace "NAT" natural).replace "INT" integer)
  accepts s!"example (P : Prop) (h : {natural} → P) : P := by\n  Since {natural}, we have P.\n"
  refuses s!"example (P : Prop) (h : {integer} → P) : P := by\n  Since {natural}, we have P.\n"

end Distill.Tests.NothingDropped
