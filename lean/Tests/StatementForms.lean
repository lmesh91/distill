import Tests.CodeViewLib

/-!
# How a statement can be put

The first things that stop a text from a course (`docs/scaling/BENCHMARK.md`): the claim after "Prove that", an object that is defined where it is
introduced, and a second part in a sentence. Each has to be the theorem that the plain way to say it is.
-/

namespace Distill.Tests.StatementForms

open Lean Elab Command Distill

private def header := "open Distill Distill.Set Distill.English\nset_option linter.unusedVariables false\n"

private def theoremOf (lines : List String) : String :=
  "distill theorem t\n" ++ String.join (lines.map fun l => s!"  {l}\n") ++ "proof\n  Proof omitted."

/-- What the last theorem says, without names -/
private def meaningOf (lines : List String) : Proofs String := do
  let (trees, messages) ← (← read).check (theoremOf lines)
  let errors ← liftIO <| messages.toList.filter (·.severity == .error) |>.mapM (·.toString)
  unless errors.isEmpty do throwError "{lines}: {errors}"
  let doc ← liftIO <| Distill.inspectTreesWithMessages trees messages
  let some meaning := doc.declarations.back?.bind (·.meaning?) | throwError "{lines}: it is not known what this says"
  return meaning

run_cmd below header do
  for (said, plain) in [
      (["Let n be an integer.", "Prove that n + 0 = n."], ["Let n be an integer.", "Then n + 0 = n."]),
      (["Let n be an integer.", "Show that n + 0 = n."], ["Let n be an integer.", "Then n + 0 = n."]),
      (["Let n be an integer.", "We will prove that n + 0 = n."], ["Let n be an integer.", "Then n + 0 = n."]),
      (["Prove that if n is an integer, then n + 0 = n."], ["Then if n is an integer, then n + 0 = n."]),
      (["Let A and B be sets, and let x ∈ A.", "Then x ∈ A ∪ B."], ["Let A and B be sets.", "Let x ∈ A.", "Then x ∈ A ∪ B."]),
      (["Let X be a set and let U, V ⊆ X.", "Then U ∩ V ⊆ X."], ["Let X be a set.", "Let U, V ⊆ X.", "Then U ∩ V ⊆ X."]),
      (["Let n be an integer, and suppose that n > 0.", "Then n ≥ 0."], ["Let n be an integer.", "Suppose that n > 0.", "Then n ≥ 0."])] do
    let (a, b) := (← meaningOf said, ← meaningOf plain)
    unless a == b do throwError "{said} is not {plain}:\n{a}\n{b}"

-- An object that is defined where it is introduced
run_cmd below header do
  let ask (lines : List String) : Proofs (List String) := do
    let (_, messages) ← (← read).check (theoremOf lines)
    liftIO <| messages.toList.filter (·.severity == .error) |>.mapM (·.toString)
  for lines in [["Let A = {1, 2, 3}.", "Then 2 ∈ A."], ["Let A = {1, 2, 3} and let B = {2, 3}.", "Show that B ⊆ A."],
      ["Let n be an integer and let m = 2 * n.", "Then m = n + n."]] do
    let errors ← ask lines
    unless errors.isEmpty do throwError "{lines}: {errors}"
  let errors ← ask ["Let A = A ∪ A.", "Then A = A."]
  unless errors.any fun e => (e.splitOn "this uses A to say what A is").length > 1 do throwError "{errors}"

/-! ## Sets with functions

For Lean, a set that functions go from or to is a type, and its subsets are sets of that type. If something else is done with the set, it is not. -/

run_cmd do
  let isTrue (statement lean : String) : CommandElabM Unit := do
    let source := header ++ statement ++ "\nproof\n  Proof omitted.\n" ++ lean ++ "\n"
    let s ← liftIO <| IO.processCommands (Parser.mkInputContext source "functions.lean") {} (Command.mkState (← getEnv) {} {})
    let errors ← s.commandState.messages.toList.filter (·.severity == .error) |>.mapM (·.data.toString)
    unless errors.isEmpty do throwError "{statement}\n{errors}"
  isTrue "distill theorem t\n  Let X and Y be sets and let f be a function from X to Y.\n  Then f = f."
    "example : ∀ (X : Type 1) (Y : Type 3) (f : X → Y), f = f := @t"
  isTrue "distill theorem t\n  Let X, Y and Z be sets.\n  Let f : X → Y.\n  Let g : Y → Z.\n  Suppose that f and g are injective.\n  Then g ∘ f is injective."
    "example : ∀ (X Y Z : Type) (f : X → Y) (g : Y → Z), Function.Injective f → Function.Injective g → Function.Injective (g ∘ f) := @t"
  isTrue "distill theorem t\n  Let X and Y be sets.\n  Let f : X → Y.\n  Let A, B ⊆ X.\n  Let x ∈ A.\n  Then x ∈ A ∪ B."
    "example : ∀ (X Y : Type) (_ : X → Y) (A B : Set X) {x : X}, x ∈ A → x ∈ A ∪ B := @t"
  isTrue "distill theorem t\n  Let X be a set.\n  Let f be a function from X to X.\n  Then for all x ∈ X, there exists y ∈ X such that f(x) = y."
    "example : ∀ (X : Type) (f : X → X) (x : X), ∃ y, f x = y := @t"
  -- Nothing here goes from one set to another.
  isTrue "distill theorem t\n  Let A, B and C be sets.\n  Suppose that A ⊆ B and B ⊆ C.\n  Then A ⊆ C."
    "example : ∀ (A B C : Set Nat), A ⊆ B → B ⊆ C → A ⊆ C := @t Nat"

run_cmd below header do
  -- `X ∩ Y` is about things that both have, so `X` is more than a type. That is not read yet, and never read wrongly.
  for claim in ["X ∩ Y ⊆ X", "X = Y", "X ⊆ Y"] do
    let (_, messages) ← (← read).check (theoremOf ["Let X and Y be sets.", "Let f be a function from X to Y.", s!"Then {claim}."])
    unless messages.hasErrors do throwError "{claim} is read"

-- It is what it was said to be, and nobody has to believe it.
run_cmd do
  let source := header ++ "distill theorem t\n  Let n be an integer and let m = 2 * n.\n  Then m = n + n.\nproof\n  Then m = n + n.\n"
  let s ← liftIO <| IO.processCommands (Parser.mkInputContext source "forms.lean") {} (Command.mkState (← getEnv) {} {})
  if s.commandState.messages.hasErrors then throwError "{← s.commandState.messages.toList.mapM (·.toString)}"

end Distill.Tests.StatementForms
