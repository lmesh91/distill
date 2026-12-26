import Distill

/-!
What Distill says about sentences that it does not read, and the ones next to them that it does. The words of Lean's parser are
in none of these messages.
-/

namespace Distill.Tests.Unread

open Distill Distill.Set Distill.English
open Lean Elab Command

@[distill_name injective] def Injective (f : α → β) : Prop := ∀ x y, f x = f y → x = y
@[distill_name reflexive] def Reflexive (R : α → α → Prop) : Prop := ∀ x, R x x

/-- The errors for a theorem with this statement and proof. -/
def errorsOf (statement : String) (steps := "  We are done.") : CommandElabM (Array String) := do
  let source := s!"distill theorem some title\n{statement}\nproof\n{steps}\n"
  let context := Parser.mkInputContext source "<test>"
  let saved ← get
  let scope := (← get).scopes.head!
  let mut errors := #[]
  let (command, _, messages) := Parser.parseCommand context
    { env := ← getEnv, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls } {} {}
  for m in messages.toList do errors := errors.push (← m.data.toString)
  if errors.isEmpty then
    modify ({ · with messages := {} })
    withScope (fun scope => { scope with opts := Elab.async.set scope.opts false }) <|
      withReader ({ · with fileMap := context.fileMap, fileName := "<test>", snap? := none }) <| elabCommand command
    for m in (← get).messages.toList do if m.severity == .error then errors := errors.push (← m.data.toString)
  set saved
  return errors

/-- What nobody who writes a proof should have to read -/
def ofLean : List String := ["unexpected identifier", "unexpected token", "expected '.'", "expected 'proof'", "distill_", "?m.", "?α", "_fvar",
  "synthesize", "Failed to infer", "kernel", "maximum recursion"]

/-- Statements with what the message has to say -/
def cases : List (String × String) := [
  ("  Let a and b be integers with a < b. Then b > a", "A sentence ends with a full stop"),
  ("  Let n be an integer", "A sentence ends with a full stop"),
  ("  Prove or disprove: for every integer n, n = n.", "does not ask"),
  ("  Is n even?", "does not ask"),
  ("  Let $A$ be a set. Then $A ⊆ A$.", "not its LaTeX command"),
  ("  Let A be a set. Then A \\subseteq A.", "Write the sign that \\subseteq stands for"),
  ("  Consider integers a and b with a < b. Then a ≤ b.", "after '… integers a and b'"),
  ("  Let n be an integer, which is even. Then n = n.", "in a sentence of its own"),
  ("  Let n be an integer. Then n is.", "'is' cannot be read here, after 'Then n'"),
  ("  Let n be an integer. Then n = n for all n.", "'n' stands for something already"),
  ("  Then n = n for all n.", "nothing says what kind of object 'n' is"),
  ("  For all x and y, if x = y then y = x.", "nothing says what kind of object 'x' is"),
  ("  Sinse n is even, n = n.", "`Since P, Q.`"),
  ("", "a sentence is missing here"),
  ("  Let A be a set. Then A is a subset of a set X.", "'X' is introduced in the middle of this"),
  ("  Let A be a set. Suppose that A is not a subset of a set X. Then A = A.", "'X' is introduced in the middle of this"),
  ("  There is a subset A of a set X such that A = A.", "'X' is introduced in the middle of this"),
  ("  Let X be a set. Let A be a subset of a set X. Then A ⊆ X.", "'X' stands for two things")]

run_cmd
  let mut wrong := #[]
  for (statement, wanted) in cases do
    let errors ← errorsOf statement
    let all := "\n".intercalate errors.toList
    if (all.splitOn wanted).length < 2 then wrong := wrong.push s!"{statement}\n    should say: {wanted}\n    says: {all}"
    for words in ofLean do
      if (all.splitOn words).length > 1 then wrong := wrong.push s!"{statement}\n    has the words '{words}': {all}"
  unless wrong.isEmpty do throwError ("\n".intercalate wrong.toList)

-- The same in a proof, where the sentences after it are still read
run_cmd
  let errors ← errorsOf "  Let A be a set. Then A ⊆ A." "  Let x ∈ A.\n  Then x ∈ A by magic\n  Then x ∈ A."
  unless errors.size == 1 && (errors[0]!.splitOn "This sentence cannot be read. Did you mean this?").length > 1 do throwError "{errors}"

/-! ## A function with its sets, in the middle of a sentence -/

distill theorem composition of injective functions
  If f : A → B is injective and g : B → C is injective, then g ∘ f is injective.
proof
  Suppose that f : A → B is injective and g : B → C is injective.
  Let x and y be elements of A.
  Suppose that (g ∘ f)(x) = (g ∘ f)(y).
  Then g(f(x)) = g(f(y)).
  Since g is injective, f(x) = f(y).
  Since f is injective, x = y.

#check composition_of_injective_functions

distill theorem one of two is injective
  If f, g : A → A are injective or h : A → A is not injective, then f = f.
proof
  Suppose that f, g : A → A are injective or h : A → A is not injective. Then f = f.

#check one_of_two_is_injective

distill theorem supposed function
  Suppose f : A → B is injective. Then f : A → B is injective.
proof
  We are done.

#check supposed_function

/-! ## An object that a phrase introduces -/

distill theorem subsets of a set
  Let A and B be subsets of a set X. Then A ∩ B ⊆ X.
proof
  Let x ∈ A ∩ B.
  Then x ∈ A.
  Since A ⊆ X, x ∈ X.

#check subsets_of_a_set

distill theorem functions between sets
  Let f be a function from a set A to a set B. Then f = f.
proof
  We are done.

#check functions_between_sets

distill theorem subset if
  If A is a subset of a set X and B is a subset of X, then A ∪ B ⊆ X.
proof
  Suppose that A is a subset of a set X and B is a subset of X.
  Let x ∈ A ∪ B.
  Then x ∈ X.

#check subset_if

distill theorem known set
  Let X be a set. Then for every subset A of X, A ⊆ X.
proof
  Let A be a subset of X.
  Then A ⊆ X.

distill theorem set in a set
  For every element x of a set A, x ∈ A.
proof
  Let x be an element of a set A.
  Then x ∈ A.

#check set_in_a_set

distill theorem equal things
  If x = y, then y = x.
proof
  Suppose that x = y. Then y = x.

#check equal_things

end Distill.Tests.Unread
