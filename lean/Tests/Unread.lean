import Distill.Course
import Tests.CodeViewLib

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
  "synthesize", "Failed to infer", "kernel", "maximum recursion", "autoImplicit", "metavariable", "Function expected", "AppBuilder", "type expected, got", "Unknown identifier"]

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
  ("  Let X be a set. Let A be a subset of a set X. Then A ⊆ X.", "'X' stands for two things"),
  -- Only a claim is about every object that it introduces. "If for all subsets B of a set C, P, then Q": is `Q` about this `C`, or about all of them?
  ("  Let A and D be sets. If for all subsets B of a set C, B ⊆ A, then D ⊆ A.", "'C' is introduced in the middle of this"),
  ("  Let A be a set. If for every element x of a set B, x ∈ A, then A = A.", "'B' is introduced in the middle of this"),
  ("  Let A be a set. Then A = ∅ if and only if for every element x of a set B, x ∉ A.", "'B' is introduced in the middle of this"),
  ("  Suppose that for every element x of a set A, x ∈ B. Then C ⊆ B.", "'A' is introduced in the middle of this"),
  ("  Let A be a set. It is not the case that for every element x of a set B, x ∈ A.", "'B' is introduced in the middle of this"),
  ("  Prove or disprove: 1 = 1.", "does not ask"),
  ("  For every element x of A we have x ∈ A.", "nothing above says what kind of objects they are"),
  -- A letter alone is no claim beside others that say something.
  ("  If x, y ≤ 2 and z = 1, then z = 1.", "nothing above says what 'x' is"),
  ("  If A, B ⊆ C and D ⊆ C, then D ⊆ C.", "nothing above says what 'A' is"),
  ("  Let P be a proposition. If P and for every subset A of a set X, A ⊆ X, then P.", "'X' is introduced in the middle of this"),
  ("  Let P be a proposition. Then P or for every subset A of a set X, A ⊆ X.", "'X' is introduced in the middle of this"),
  ("  Let A and B be sets of integers. Suppose that there is x ∈ A such that x > 3. Suppose that if x ∈ A, then x ∈ B. Then A ⊆ B.",
    "'x' stands for two things"),
  ("  Suppose 2 * n = 3. Then n is an even integer.", "nothing before this says what kind of object 'n' is"),
  ("  If 2 * n = 3, then n is an odd integer or n = 7.", "nothing before this says what kind of object 'n' is"),
  ("  For every n, if 2 * n = 3, then n ∈ ℤ.", "nothing before this says what kind of object 'n' is"),
  ("  If neither a nor b and c are even, then a = b.", "nothing above says what 'a' is"),
  ("  If n < 1, then if n is an integer, then n = 0.", "something is said about 'n' before it is said what it is"),
  ("  Suppose x ∈ A and P. Then P.", "this does not fit together"),
  ("  Let X be a set. Suppose there is a set A such that A ⊆ X. Suppose X ⊆ A. Then X ⊆ A.", "'A' is only introduced inside of a claim"),
  ("  Let X be a set. Suppose there is x ∈ X. Then x ∈ X.", "'x' is only introduced inside of a claim"),
  ("  Let X be a set. Suppose for every set A, A ⊆ X. Then A ⊆ X.", "'A' is only introduced inside of a claim"),
  ("  If n is not even, so is n^2.", "so is n^2' cannot be read here"),
  ("  Let A and B be sets. If A ⊂ B, then A ⊆ B.", "Write 'A ⊊ B' for a proper subset, and 'A ⊆ B' for any subset"),
  ("  For example, 1 = 1.", "'example' is not a kind of object"),
  ("  For n, n = n.", "'n' is not a kind of object"),
  -- Nobody knows what some of this is about.
  ("  If f x = f y, then x = y.", "does not say what kind of objects these are"),
  ("  If for all x and y, x = y, then z = w.", "does not say what kind of objects these are"),
  ("  Let A be a subset of a finite set X. Then A ⊆ X.", "'subset of a finite set' is not a kind of object"),
  ("  Let A be a subset of a set A. Then A ⊆ A.", "it is not clear what kind of objects it is about"),
  ("  A ⊆ B if A is a subset of B.", "nothing above says what 'B' is"),
  ("  A ⊆ B if f is injective.", "nothing says from where to where 'f' goes"),
  ("  Let f : A → B be a function. If f : B → A is injective, then f = f.", "above, this is 'f : A → B', and not 'f : B → A'"),
  ("  If there is a set A such that f : A → A is injective, then f = f.", "it is not clear what kind of objects it is about"),
  ("  Let n be an integer. Then n = f(n).", "nothing above says what 'f' is")]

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
  let errors ← errorsOf "  Let A be a set. Then A ⊆ A." "  Let x ∈ A.\n  Then x is in in A\n  Then x ∈ A."
  unless errors.size == 1 && (errors[0]!.splitOn "is not a word that is known here").length > 1 do throwError "{errors}"

-- Without its full stop, it says the same as with it.
run_cmd
  let withStop ← errorsOf "  Let A be a set. Then A ⊆ A." "  Let x ∈ A.\n  Then x ∈ A by magic.\n  Then x ∈ A."
  let without ← errorsOf "  Let A be a set. Then A ⊆ A." "  Let x ∈ A.\n  Then x ∈ A by magic\n  Then x ∈ A."
  unless without.size == 1 && withStop.contains without[0]! do throwError "{withStop}\n{without}"

run_cmd
  let errors ← errorsOf "  For all sets A and X, A ∩ X ⊆ X." "  Let X be a set.\n  Let x ∈ A ∩ X.\n  Then x ∈ X."
  unless errors[0]? == some "nothing above says what 'A' is" do throwError "{errors}"

-- A definition speaks to its author in the same way.
run_cmd
  let log ← (do
    let saved ← get
    let source := "distill def full\n  Let f be a function from A to B.\n  We say that f is full if f : A → B is injective and g : A → B is injective.\n"
    let context := Parser.mkInputContext source "<test>"
    let scope := (← get).scopes.head!
    let (command, _, _) := Parser.parseCommand context
      { env := ← getEnv, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls } {} {}
    modify ({ · with messages := {} })
    withReader ({ · with fileMap := context.fileMap, fileName := "<test>", snap? := none }) <| elabCommand command
    let log := (← get).messages
    set saved
    return log : CommandElabM MessageLog)
  let said := "\n".intercalate (← log.toList.mapM (·.data.toString))
  if !log.hasErrors || ofLean.any (fun words => (said.splitOn words).length > 1) then throwError "{said}"

/-! ## What only the claim says about its objects

"Suppose 2 * n = 3. Then n is even" is false for n = 3/2, and true for integers. The author has to say which numbers are meant, or it is not verified. -/

run_cmd below "open Distill Distill.Set Distill.English" do
  let mut wrong := #[]
  for (statement, isAsked) in [("Suppose 2 * n = 3. Then n is even.", true), ("If 2 * n = 3, then n is odd or n = 7.", true), ("For every n > 1, n is even or n is odd.", true),
      ("Every n with 2 * n = 3 is even.", true), ("Suppose n ∈ {m | 2 * m = 3}. Then n is even.", true), ("Suppose 2 * n = 3. Then there is an integer k with n = k.", true),
      ("Let n > 1. Then n is even.", true), ("Let n be a number. Suppose 2 * n = 3. Then n is even.", true),
      ("Every x > 0 is even, and 1 = 1.", true), ("1 = 1 and for every x > 0, x is even.", true), ("2 * n = 3 if and only if there is an integer k with n = 2 * k.", true),
      ("2 * n ≠ 3 or n = k for some integer k.", true), ("There is no x > 0 such that x is even.", true), ("No x > 0 is even.", true),
      ("n is even or n is odd.", false), ("For every integer n, n > 0 if and only if n ≥ 1.", false),
      ("n^2 is even if and only if n = 2 * k for some integer k.", false), ("Let n be an integer. Then n > 2 or n ≤ 2.", false),
      ("Let n be an integer. Suppose 2 * n = 3. Then n is even.", false), ("If n^2 is even, then n is even.", false), ("n is even if and only if n + 2 is even.", false),
      ("For every integer n, if n > 2, then n is even.", false), ("If n > 2 and n is even, then n + 2 is even.", false),
      ("Let A be a set of integers. If x ∈ A and x > 1, then x is even.", false)] do
    let said ← (← read).messagesOf s!"distill theorem t\n  {statement}\nproof\n  Proof omitted.\n"
    unless said.any (fun m => (m.splitOn "Only the claim makes").length > 1) == isAsked && said.length == (if isAsked then 2 else 1) do wrong := wrong.push s!"{statement}: {said}"
  unless wrong.isEmpty do throwError ("\n".intercalate wrong.toList)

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

distill theorem set of the claim
  Let P be a proposition. If P, then for all subsets A and B of a set X, A ∩ B ⊆ X.
proof
  Suppose P. Let A and B be subsets of a set X. Let x ∈ A ∩ B. Then x ∈ A. Then x ∈ X.

example : ∀ P : Prop, P → ∀ X A B : Set α, A ⊆ X → B ⊆ X → A ∩ B ⊆ X := @set_of_the_claim α

distill theorem without all
  For integers m and n, if m = n, then n = m.
proof
  Let m and n be integers. Suppose that m = n. Then n = m.

example : ∀ m n : Int, m = n → n = m := without_all

distill theorem all at the end
  Prove: A ∩ B ⊆ A for all sets A and B.
proof
  Let x ∈ A ∩ B. Then x ∈ A.

example : ∀ A B : Set α, A ∩ B ⊆ A := all_at_the_end

distill theorem several functions
  If f, g : A → B and h : B → C are injective, then f is injective.
proof
  Suppose that f, g : A → B and h : B → C are injective. Then f is injective.

example : ∀ (f g : A → B), Function.Injective f ∧ Function.Injective g → ∀ h : B → C, Function.Injective h → Function.Injective f := several_functions

-- What the claim is does not change what `f` is.
distill theorem several functions again
  If f, g : A → B and h : B → C are injective, then h = h.
proof
  Suppose that f, g : A → B and h : B → C are injective. We are done.

example : ∀ (f g : A → B), Function.Injective f ∧ Function.Injective g → ∀ h : B → C, Function.Injective h → h = h := several_functions_again

distill theorem numbers in a list
  If x and y ∈ ℤ and n is an integer, then x + y + n = y + x + n.
proof
  Let x, y, and n be integers. Then x + y + n = y + x + n.

example : ∀ x y n : Int, x + y + n = y + x + n := numbers_in_a_list

-- What `n` is counts for all of the sentence, wherever it says it. For natural numbers, this would follow: n = 0.
distill theorem kind at the end
  If n < 1 and n is an integer, then n ≤ 0.
proof
  Suppose that n < 1 and n is an integer. Then n ≤ 0.

example : ∀ n : Int, n < 1 → n ≤ 0 := kind_at_the_end

distill theorem neither of two
  If neither m nor n is even, then m is not even.
proof
  Suppose that neither m nor n is even. Then m is not even.

example : ∀ m n : Int, ¬Even m ∧ ¬Even n → ¬Even m := neither_of_two

distill theorem neither of two elements
  Let A be a set. If neither x nor y ∈ A, then x ∉ A.
proof
  Suppose that neither x nor y ∈ A. Then x ∉ A.

example : ∀ (A : Set α) (x y : α), ¬x ∈ A ∧ ¬y ∈ A → ¬x ∈ A := @neither_of_two_elements α

distill theorem neither of two claims
  Let P and Q be propositions. Let x be an integer. If neither P nor Q ∧ x = 1, then not P.
proof
  Suppose neither P nor Q ∧ x = 1. Then not P.

example : ∀ (P Q : Prop) (x : Int), ¬P ∧ ¬(Q ∧ x = 1) → ¬P := neither_of_two_claims

distill theorem subset in the end
  If A ⊆ B, then A is a subset of B.
proof
  Suppose that A ⊆ B. Then A is a subset of B.

example : ∀ (A B : Set α), A ⊆ B → A ⊆ B := subset_in_the_end α

distill theorem two inclusions
  If A ⊆ X and B ⊆ A, then B ⊆ X.
proof
  Suppose that A ⊆ X and B ⊆ A. Let x ∈ B. Then x ∈ A. Then x ∈ X.

example : ∀ (A X B : Set α), A ⊆ X ∧ B ⊆ A → B ⊆ X := two_inclusions α

distill theorem so is the square
  If n is even, so is n^2.
proof
  Suppose that n is even. Then n = 2k for some integer k. Then n^2 = 2(2k^2). Hence n^2 is even.

example : ∀ n : Int, Even n → Even (n ^ 2) := so_is_the_square

distill theorem so is the sum
  If m and n are even, then so is m + n.
proof
  Suppose that m and n are even. Then m = 2a for some integer a, and n = 2b for some integer b. So m + n = 2(a + b). Hence m + n is even.

example : ∀ m n : Int, Even m ∧ Even n → Even (m + n) := so_is_the_sum

distill theorem letters in two sentences
  Suppose P or 1 = 2. Suppose not P. Then 1 = 2.
proof
  Then 1 = 2.

distill theorem another x
  Let A and B be sets. Suppose that for every x ∈ A, x ∈ B. If x ∉ B, then x ∉ A.
proof
  Suppose that x ∉ B. Then x ∉ A.

example : ∀ (A B : Set α), (∀ x, x ∈ A → x ∈ B) → ∀ x, x ∉ B → x ∉ A := @another_x α

-- Letters are propositions where the sentence uses them so.
distill theorem excluded middle
  P or not P.
proof
  Case 1: P. Then P or not P.
  Case 2: not P. Then P or not P.

example (P : Prop) : P ∨ ¬P := excluded_middle

distill theorem letters and a claim
  If P and n is even, then P.
proof
  Suppose that P and n is even. Then P.

distill theorem all letters
  If P, Q and R, then R.
proof
  Suppose P, Q and R. Then R.

example : ∀ P Q R : Prop, P ∧ Q ∧ R → R := all_letters

-- `α` is the author's here, so `x` and `y` are elements of something else.
distill theorem authors letter
  If x = y and α = β, then β = α.
proof
  Suppose that x = y and α = β. Then β = α.

example : ∀ (γ : Type) (x y α β : γ), x = y ∧ α = β → β = α := authors_letter

end Distill.Tests.Unread
