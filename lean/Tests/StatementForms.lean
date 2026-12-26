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
      (["Let n be an integer.", "Then:", "  n + 0 = n."], ["Let n be an integer.", "Then n + 0 = n."]),
      (["For all integers n: n + 0 = n."], ["For all integers n, n + 0 = n."]),
      (["Let n be an integer.", "If n > 0, then: n ≥ 0."], ["Let n be an integer.", "If n > 0, then n ≥ 0."]),
      (["For all n: n ≥ 0 ∨ n < 0."], ["For all n, n ≥ 0 ∨ n < 0."]),
      (["For any two integers m and n and any set A, m + n = n + m."], ["For any integers m and n and any set A, m + n = n + m."]),
      -- `P` is a claim, and not the type of something.
      (["Let P and Q be propositions.", "Then if for all integers h, P, then Q."], ["Let P and Q be propositions.", "Then if for all integers h, P holds, then Q."]),
      (["Let A and B be two sets.", "Then A ⊆ A ∪ B."], ["Let A and B be sets.", "Then A ⊆ A ∪ B."]),
      (["Let A be a set and let B and C be two sets.", "Then A ⊆ A ∪ B."], ["Let A be a set and let B and C be sets.", "Then A ⊆ A ∪ B."]),
      (["For any two integers m and n: (m) + n = n + m."], ["For all integers m and n, (m) + n = n + m."]),
      (["Let X be a set.", "Let f be a mapping from X to X.", "Then f = f."], ["Let X be a set.", "Let f be a function from X to X.", "Then f = f."]),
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
  let errors ← ask ["Let A and B be three sets.", "Then A ⊆ A ∪ B."]
  unless errors.any fun e => (e.splitOn "this says 'three', and the number of names is 2").length > 1 do throwError "{errors}"
  for lines in [["Let A be a set and let B and C be three sets.", "Then A ⊆ A ∪ B."], ["For any three integers m and n, m + n = n + m."],
      ["Let n = 2 and let B and C be three sets.", "Then B ⊆ B ∪ C."]] do
    let errors ← ask lines
    unless errors.any fun e => (e.splitOn "this says 'three', and the number of names is 2").length > 1 do throwError "{lines}: {errors}"
  for lines in [["Then if for all h: P, then Q."], ["Let P and Q be propositions.", "Then if for all sets h, P, then Q."]] do
    let errors ← ask lines
    if errors.any fun e => (e.splitOn "recursion").length > 1 then throwError "{errors}"
  -- With an empty type, there is only one set of its elements.
  for lines in [["Then there are sets A, B and C such that A ∩ B = A ∩ C and B ≠ C."], ["Let Q be a proposition.", "Then if for all sets A, A = A, then Q."],
      ["Then it is not the case that for all sets A, A = ∅."],
      ["Then there is a set A such that A = A, and for every set B, B = B."], ["Then (for all sets A, A = ∅) or (for all sets B, B = ∅)."],
      ["Let P be a proposition.", "Then P or there is a set A such that A = A."],
      ["Let P be a proposition.", "Then if P, then there is a set A such that A = A."]] do
    let errors ← ask lines
    unless errors.any fun e => (e.splitOn "what the sets in it are sets of").length > 1 do throwError "{lines}: {errors}"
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
  -- What a sentence is the first to mention is a set of the same things as the ones before.
  isTrue "distill theorem t\n  Let X be a set.\n  Suppose that A ⊆ X.\n  Then A ∩ X = A."
    "example : ∀ (X A : Set Nat), A ⊆ X → A ∩ X = A := @t Nat"
  isTrue "distill theorem t\n  Let X be a set.\n  Then A ∩ X ⊆ X."
    "example : ∀ (X A : Set Nat), A ∩ X ⊆ X := @t Nat"
  isTrue "distill theorem t\n  Let X be a set.\n  Suppose that A is not a subset of X.\n  Then A ≠ X."
    "example : ∀ (X A : Set Nat), ¬ A ⊆ X → A ≠ X := @t Nat"
  -- Nothing here goes from one set to another.
  isTrue "distill theorem t\n  Let A, B and C be sets.\n  Suppose that A ⊆ B and B ⊆ C.\n  Then A ⊆ C."
    "example : ∀ (A B C : Set Nat), A ⊆ B → B ⊆ C → A ⊆ C := @t Nat"

run_cmd below header do
  -- `X ∩ Y` is about things that both have, so `X` is more than a type. That is not read yet, and never read wrongly.
  for claim in ["X ∩ Y ⊆ X", "X = Y", "X ⊆ Y"] do
    let (_, messages) ← (← read).check (theoremOf ["Let X and Y be sets.", "Let f be a function from X to Y.", s!"Then {claim}."])
    unless messages.hasErrors do throwError "{claim} is read"

-- Two types with as many elements can be the same type, so nothing that asks this about sets is read, however it is put.
run_cmd below header do
  let sets := ["Let X and Y be sets.", "Let f be a function from X to Y."]
  for lines in [["Then X ≠ Y."], ["Then X and Y are equal."], ["Then X is equal to Y."], ["Suppose that X = Y.", "Then f = f."], ["Then X = Y or f = f."],
      ["Then if X = Y, then f = f."], ["Suppose that Y ∈ {X}.", "Then X ∈ {Y}."], ["Then {X} ≠ {Y}."], ["Then {X} ⊆ {Y}."], ["Then {X, Y} = {Y, X}."]] do
    let (_, messages) ← (← read).check (theoremOf (sets ++ lines))
    unless messages.hasErrors do throwError "{lines} is read"
  let (_, messages) ← (← read).check "distill def same\n  Let X and Y be sets.\n  Let f be a function from X to Y.\n  We say that f is same if X = Y.\n"
  unless messages.hasErrors do throwError "a definition asks whether two types are the same"

run_cmd do
  let isTrue (statement lean : String) : CommandElabM Unit := do
    let source := header ++ "distill theorem t\n" ++ statement ++ "\nproof\n  Proof omitted.\n" ++ lean ++ "\n"
    let s ← liftIO <| IO.processCommands (Parser.mkInputContext source "sets.lean") {} (Command.mkState (← getEnv) {} {})
    let errors ← s.commandState.messages.toList.filter (·.severity == .error) |>.mapM (·.data.toString)
    unless errors.isEmpty do throwError "{statement}\n{errors}"
  -- An arrow between two statements says nothing about the sets in them.
  isTrue "  Let A and B be sets.\n  Suppose that ∀ x, x ∈ A → x ∈ B.\n  Suppose that a ∈ A.\n  Then a ∈ B."
    "example : ∀ (A B : Set Nat), (∀ x, x ∈ A → x ∈ B) → ∀ {a : Nat}, a ∈ A → a ∈ B := @t Nat"
  isTrue "  Let A be a set of integers and let B be a set of integers.\n  Suppose that ∀ x, x ∈ A → x ∈ B.\n  Then A ⊆ B."
    "example : ∀ (A B : Set Int), (∀ x, x ∈ A → x ∈ B) → A ⊆ B := @t"
  -- Nobody says that `x` is given, and everybody understands it. It is an element of what `A` has elements of.
  isTrue "  Let A be a set.\n  Suppose that x ∈ A.\n  Then x ∈ A."
    "example : ∀ (A : Set Nat) {x : Nat}, x ∈ A → x ∈ A := @t Nat"
  isTrue "  Let A and B be sets.\n  Suppose that x ∈ A or x ∈ B.\n  Then x ∈ A ∪ B."
    "example : ∀ (A B : Set Nat) {x : Nat}, x ∈ A ∨ x ∈ B → x ∈ A ∪ B := @t Nat"
  isTrue "  Suppose that A ⊆ B.\n  Suppose that x_1 ∈ A.\n  Then x_1 ∈ B."
    "example : ∀ (A B : Set Nat) (x : Nat), A ⊆ B → x ∈ A → x ∈ B := fun A B x h k => t h k"
  -- What a set is a set of can be said after it.
  isTrue "  Then for every integer n, there is a set A such that n ∈ A." "example : ∀ n : Int, ∃ A : Set Int, n ∈ A := t"
  isTrue "  Let A be a set of integers.\n  Then there is a set B such that A ⊆ B." "example : ∀ A : Set Int, ∃ B : Set Int, A ⊆ B := @t"
  isTrue "  Let A be a set of integers.\n  Then if for all sets B, A ⊆ B, then A = ∅." "example : ∀ A : Set Int, (∀ B : Set Int, A ⊆ B) → A = ∅ := @t"
  -- Sets of elements of any type, if that is what the sentence says
  isTrue "  Let P be a proposition.\n  Then if P, then for every set A, A ⊆ A." "example : ∀ P : Prop, P → ∀ A : Set Nat, A ⊆ A := @t Nat"
  isTrue "  Let P be a proposition.\n  Then if P, then for all sets A and B, if for all x ∈ A, x ∈ B, then A ⊆ B."
    "example : ∀ P : Prop, P → ∀ A B : Set Nat, (∀ x ∈ A, x ∈ B) → A ⊆ B := @t Nat"
  isTrue "  Let P be a proposition.\n  Then if P, then for every set A, there is a set B such that A ⊆ B."
    "example : ∀ P : Prop, P → ∀ A : Set Nat, ∃ B : Set Nat, A ⊆ B := @t Nat"
  isTrue "  Then for every set A, A ⊆ A, and for every set B, B ∪ B = B." "example : (∀ A : Set Nat, A ⊆ A) ∧ ∀ B : Set Nat, B ∪ B = B := @t Nat"
  isTrue "  Let P be a proposition.\n  Then P or for all sets A and B, A ∪ B = B ∪ A." "example : ∀ P : Prop, P ∨ ∀ A B : Set Nat, A ∪ B = B ∪ A := @t Nat"
  -- Relations on a set
  isTrue "  Let X be a set.\n  Let R be a relation on X.\n  Suppose that for all x, y ∈ X, if x R y, then y R x.\n  Then for all x, y ∈ X, if x R y, then y R x."
    "example : ∀ (X : Type) (R : X → X → Prop), (∀ x y, R x y → R y x) → ∀ x y, R x y → R y x := @t"

-- A definition can hide sets.
run_cmd below (header ++ "distill def full\n  Let A be a set.\n  We say that A is full if for all sets C, C ⊆ A.\n") do
  for claim in ["if ∅ is full, then for every set A, A ⊆ ∅", "if there exist x and y such that x ≠ y, then for every set A, A = A"] do
    let (_, messages) ← (← read).check (theoremOf [s!"Then {claim}."])
    unless messages.hasErrors do throwError "for the sets of one type only: {claim}"

/-! ## ℕ, ℤ and ℚ

Everybody writes them, and for Lean alone they are letters that nobody has introduced. -/

run_cmd below header do
  for (said, plain) in [(["Let n ∈ ℤ.", "Then n + 0 = n."], ["Let n be an integer.", "Then n + 0 = n."]),
      (["For all q ∈ ℚ, q + 0 = q."], ["For all rational numbers q, q + 0 = q."]),
      (["There exists n ∈ ℕ such that n > 5."], ["There exists a natural number n such that n > 5."]),
      (["Let f : ℤ → ℕ be a function.", "Then f = f."], ["Let f be a function from Int to Nat.", "Then f = f."]),
      (["Let A ⊆ ℤ.", "Let x ∈ A.", "Then x + 0 = x."], ["Let A be a set of integers.", "Let x ∈ A.", "Then x + 0 = x."])] do
    let (a, b) := (← meaningOf said, ← meaningOf plain)
    unless a == b do throwError "{said} is not {plain}:\n{a}\n{b}"
  let (_, messages) ← (← read).check (theoremOf ["Let x ∈ ℝ.", "Then x = x."])
  let errors ← liftIO <| messages.toList.filter (·.severity == .error) |>.mapM (·.toString)
  unless errors.length == 1 && errors.all fun e => (e.splitOn "need a library").length > 1 do throwError "{errors}"

-- "The set of all x in A with this property"
run_cmd below header do
  for (said, plain) in [(["Let S = {n ∈ ℤ | n > 0}.", "Then 1 ∈ S."], ["Let S = {n : Int | n > 0}.", "Then 1 ∈ S."]),
      (["Let A be a set of integers.", "Let S = {x ∈ A | x > 0}.", "Then S ⊆ A."], ["Let A be a set of integers.", "Let S = {x | x ∈ A ∧ x > 0}.", "Then S ⊆ A."]),
      (["Let A and B be sets.", "Then {x ∈ A | x ∈ B} = A ∩ B."], ["Let A and B be sets.", "Then {x | x ∈ A ∧ x ∈ B} = A ∩ B."])] do
    let (a, b) := (← meaningOf said, ← meaningOf plain)
    unless a == b do throwError "{said} is not {plain}:\n{a}\n{b}"

-- A file can give them another meaning, and a letter that is introduced is that letter.
run_cmd below (header ++ "notation \"ℤ\" => Nat\n") do
  let (a, b) := (← meaningOf ["Let n ∈ ℤ.", "Then n + 0 = n."], ← meaningOf ["Let n be a natural number.", "Then n + 0 = n."])
  unless a == b do throwError "{a}\n{b}"

/-! ## "Let x ∈ A."

A theorem in Lean has `x : α` and `x ∈ A`. In English that is one sentence, if `A` says what its elements are. What is written has to be the theorem. -/

run_cmd below header do
  for (lean, says, isShort) in [
      ("theorem t {α : Type} (A B : Set α) (x : α) (h : x ∈ A) (k : x ∈ B) : x ∈ A ∩ B := ⟨h, k⟩", "Let x ∈ A.", true),
      ("theorem t {α : Type} (f : α → Set α) (y x : α) (h : x ∈ f y) : x ∈ f y := h", "Let x ∈ f y.", true),
      ("theorem t {α β : Type} (A : Set α) (x : β) (h : x ∈ (∅ : Set β)) : x ≠ x := h.elim", "Let x ∈ ∅.", false),
      ("theorem t {α β : Type} (A : Set α) (p : Prop) (x : β) (h : x ∈ {_y : β | p}) : p := h", "Let x ∈ {", false),
      ("theorem t {α β : Type} (A : Set α) (b x : β) (h : x ∈ {_y : β | b = b}) : x = x := rfl", "Let x ∈ {", false),
      ("theorem t {α β : Type} (A : Set α) (B : Set β) (x : β) (h : x ∈ {_y : β | ∃ z, z ∈ B}) : x = x := rfl", "Let x ∈ {", false),
      ("theorem t {α : Type} (x : α) (A : Set α) (h : x ∈ A) : ∃ y, y ∈ A := ⟨x, h⟩", "Let x ∈ A.", false),
      ("theorem t {α : Type} (A : Set α) (x : α) (h : x ∈ A) : (⟨x, h⟩ : {y // y ∈ A}).1 = x := rfl", "Let x ∈ A.", false)] do
    let (trees, messages) ← (← read).check lean
    if messages.hasErrors then throwError "{lean}: {← liftIO <| messages.toList.mapM (·.toString)}"
    let doc ← liftIO <| Distill.inspectTreesWithMessages trees messages
    let some d := doc.declarations.back? | throwError "{lean}: no declaration"
    let english := d.fullEnglish?.getD d.englishText
    unless ((english.splitOn says).length > 1) == isShort do throwError "{lean}\n{english}"
    unless d.englishHeader? matches some (.exact ..) do throwError "{lean}\nis not what this says:\n{english}"

/-! ## Half a sentence, and mistakes in a statement -/

run_cmd below header do
  let ask (source : String) : Proofs (List String) := do
    let (_, messages) ← (← read).check source
    liftIO <| messages.toList.filter (·.severity == .error) |>.mapM (·.toString)
  -- Only the parser says something about a missing full stop, and there is no declaration that the page could show instead of the text.
  let half := "distill theorem t\n  Let n be an integer.\n  Then n + 0 = n\nproof\n  Hence n + 0 = n.\n"
  let errors ← ask half
  unless errors.length == 1 do throwError "{errors}"
  let (trees, messages) ← (← read).check half
  let doc ← liftIO <| Distill.inspectTreesWithMessages trees messages
  unless doc.declarations.isEmpty do throwError "half a theorem is shown as {doc.declarations.map (·.englishText)}"
  -- A mistake in the proof is still reported below a mistake in the statement, and the mistake in the statement once.
  let errors ← ask "distill theorem t\n  Let n be an integer.\n  Suppose that the empty set is unique.\n  Then n + 0 = n.\nproof\n  We have n = n + 1.\n  Hence n + 0 = n.\n"
  unless errors.length == 2 && errors.any (fun e => (e.splitOn "'unique'").length > 1) do throwError "{errors}"

-- What stands in braces is a sentence in a sentence. In a file of Lean it is Lean's, also in a notation.
notation "Z(" n ")" => {k : Nat | k = n}
example : (Z(3) : Set Nat) = Set.mk fun k => k = 3 := rfl
example : ({n | n > 0 ∧ n = 2 ∨ n = 3} : Set Nat) = Set.mk fun n => (n > 0 ∧ n = 2) ∨ n = 3 := rfl
run_cmd if Parser.runParserCategory (← getEnv) `term "{x : Int | 0 < x < 5}" matches .ok _ then throwError "a chain is no Lean"

-- What is true only because all sets in a theorem have one kind of elements is said to the reader.
run_cmd below header do
  for (claim, isNoted) in [("for every set A, there is a set B such that for all sets C, C ⊆ B", true), ("there is a set B of integers such that for all sets C of integers, C ⊆ B", false),
      ("for all sets A and B, A ∩ B ⊆ A", false), ("for every set A, there is a set B such that A ⊆ B", false)] do
    let (_, messages) ← (← read).check s!"distill theorem t\n  Then {claim}.\nproof\n  This proof is omitted.\n"
    let notes ← liftIO <| messages.toList.filter (·.severity == .information) |>.mapM (·.data.toString)
    unless notes.any (fun m => (m.splitOn "same kind of elements").length > 1) == isNoted do throwError "{claim}: {notes}"

-- An index belongs to the letter before it.
#guard Core.lettersOf "a_nk" == some #["a_n", "k"]
#guard Core.lettersOf "a_12b'c₁" == some #["a_12", "b'", "c₁"]
#guard Core.lettersOf "ka_n" == some #["k", "a_n"]
#guard Core.lettersOf "a_n'x_kε" == some #["a_n'", "x_k", "ε"]
#guard Core.lettersOf "a_n_k" == some #["a_n_k"]
#guard ["x", "x₁", "aₙ", "a_n", "a_12", "a'", "ε", "a_n'"].all Core.isOneLetter
#guard !["nk", "a_nk", "a_", "_", "x_max", "2", "1a", "a.b", ""].any Core.isOneLetter

-- Numerals are about a kind of numbers that the author has defined only if the sentence is.
run_cmd below header do
  let own := "def F2 := Fin 2\ninstance (n : Nat) : OfNat F2 n := inferInstanceAs (OfNat (Fin 2) n)\ninstance : Add F2 := inferInstanceAs (Add (Fin 2))\n"
  for (lines, claim, message) in [("", "4 = 2", "so this is about F2"), ("Let n ∈ ℤ. ", "1 + 1 = 0", "it is left to show")] do
    let (_, messages) ← (← read).check s!"{own}distill theorem t\n  {lines}Then {claim}.\nproof\n  Then {claim}.\n"
    let said ← liftIO <| messages.toList.mapM (·.toString)
    unless messages.hasErrors || said.any (fun m => (m.splitOn message).length > 1) do throwError "{lines}{claim}: {said}"

-- A notation of the author with bars comes before the bar that says "divides", and both can be in one formula.
run_cmd below header do
  let bars := "def absv (a : Int) : Int := if a < 0 then -a else a\nnotation \"|\" a \"|\" => absv a\n"
  let pairs := "def size (n m : Int) : Int := n + m\nnotation \"P(\" a \" | \" b \")\" => size a b\n"
  for (before, claim, lean) in [(bars, "|n| = |n|", "absv n = absv n"), (bars, "|n| > 1 or 2 | n", "absv n > 1 ∨ 2 ∣ n"),
      (pairs, "P(n | m) = P(n | m)", "size n m = size n m"), (pairs, "P(n | m) > 1 or 2 | n", "size n m > 1 ∨ 2 ∣ n")] do
    let source := s!"{before}distill theorem t\n  Let n, m ∈ ℤ. Suppose {claim}.\n  Then {claim}.\nproof\n  Then {claim}.\nexample : ∀ n m : Int, {lean} → {lean} := t\n"
    let (_, messages) ← (← read).check source
    if messages.hasErrors then throwError "{claim}: {← liftIO <| messages.toList.mapM (·.toString)}"

-- `ℤ` and `ℝ` are what the file says they are, if it says something.
run_cmd below header do
  for letter in ["ℤ", "ℝ"] do
    for (before, lines) in [(s!"variable ({letter} : Type) [Add {letter}]\n", s!"Let x ∈ {letter}.\n  Then x + x = x + x."),
        ("", s!"Let {letter} be a set of integers.\n  Then {letter} ⊆ {letter}."), ("", s!"For every set {letter} of integers, {letter} ⊆ {letter}.")] do
      let (trees, messages) ← (← read).check s!"{before}distill theorem t\n  {lines}\nproof\n  This is clear.\n"
      let errors ← liftIO <| messages.toList.filter (·.severity == .error) |>.mapM (·.toString)
      if errors.any fun e => (e.splitOn "has no meaning").length > 1 then throwError "{lines}: {errors}"
      let doc ← liftIO <| Distill.inspectTreesWithMessages trees messages
      let some d := doc.declarations[0]? | throwError "{lines}: nothing was read. {errors}"
      if (d.englishText.splitOn "Let x be an integer").length > 1 then throwError "{lines}: the letter was taken for the integers"

-- The same in a proof
run_cmd below header do
  for (proof, isRight) in [("Let m and n be two integers.\n  Then: m + n = n + m.", true), ("Let m and n be any integers.\n  Hence: m + n = n + m.", true),
      ("Let m and n be integers.\n  Then:\n    m + n = n + m.", true), ("Let m and n be three integers.\n  Then m + n = n + m.", false),
      ("Let m and n be integers.\n  So: m + n = n + m.", true), ("Let m and n be integers.\n  Thus: m + n = n + m.", true), ("Let m and n be integers.\n  Therefore: m + n = n + m.", true),
      ("Let m and n be integers.\n  Consequently: m + n = n + m.", true)] do
    let (_, messages) ← (← read).check s!"distill theorem t\n  For all integers m and n, m + n = n + m.\nproof\n  {proof}\n"
    unless messages.hasErrors != isRight do throwError "{proof}: {← liftIO <| messages.toList.mapM (·.toString)}"

-- What the author says about the number of an induction
run_cmd below header do
  let induction (step : String) := s!"distill theorem t\n  For every natural number n, n + 0 = n.\nproof\n  We use induction on n.\n  Base case: When n = 0, 0 + 0 = 0.\n  Inductive step: {step}\n    Then k + 1 + 0 = k + 1.\n"
  for (step, isRight) in [("Let k be a natural number and suppose k + 0 = k.", true), ("Let k be an integer and suppose k + 0 = k.", false),
      ("Assume that k + 0 = k for some natural number k.", true), ("Assume that k + 0 = k for some integer k.", false)] do
    let (_, messages) ← (← read).check (induction step)
    unless messages.hasErrors != isRight do throwError "{step}: {← liftIO <| messages.toList.mapM (·.toString)}"

-- It is what it was said to be, and nobody has to believe it.
run_cmd do
  let source := header ++ "distill theorem t\n  Let n be an integer and let m = 2 * n.\n  Then m = n + n.\nproof\n  Then m = n + n.\n"
  let s ← liftIO <| IO.processCommands (Parser.mkInputContext source "forms.lean") {} (Command.mkState (← getEnv) {} {})
  if s.commandState.messages.hasErrors then throwError "{← s.commandState.messages.toList.mapM (·.toString)}"

-- `x_n` in "for all n, x_n > n" is another number for each `n`, and one object is not. For a function it is its value.
run_cmd below header do
  for lines in [["Suppose that for all n ∈ ℕ, x_n > n.", "Then for all n ∈ ℕ, x_n > 5."], ["Suppose that for all n ∈ ℕ, xₙ > n.", "Then for all n ∈ ℕ, xₙ > 5."],
      ["Let a_n ∈ ℕ with a_n > 0.", "Then for all n ∈ ℕ, a_n > 0."], ["Let x_1 ∈ ℕ.", "Suppose for all n ∈ ℕ, x_n = 2n.", "Then for all n ∈ ℕ, x_n = 0."],
      ["Let S = {x_n + n | n ∈ ℕ}.", "Then S = S."], ["Let a_k ∈ ℤ.", "Let S = {a_kk | k ∈ ℤ}.", "Then S = S."],
      ["Then there exists a_n ∈ ℕ such that for all n ∈ ℕ, a_n ≥ 0."], ["Let f be a function from ℤ to ℤ.", "Suppose f_n(x) > n for all n, x ∈ ℤ.", "Then f_n(3) > 2."],
      ["Let a_ij, k ∈ ℕ.", "Suppose for all i, j ∈ ℕ, a_ij = i.", "Then 1 = 1."], ["Let a_nk ∈ ℕ.", "Suppose for all n ∈ ℕ, a_nk > n.", "Then 1 = 1."],
      ["Let a be a function from ℕ to ℤ.", "Suppose for all k ∈ ℕ, a_m_k > k.", "Then for all k ∈ ℕ, a_m_k > 5."],
      ["Let n ∈ ℕ.", "Then 2^2n = 4n."], ["Let n, k ∈ ℕ.", "Then n^2k = k."],
      ["Let x_n_1 ∈ ℕ.", "Suppose for all n_1 ∈ ℕ, x_n_1 > n_1.", "Then x_n_1 > 7."], ["Let x_n1 ∈ ℕ.", "Suppose for all n1 ∈ ℕ, x_n1 > n1.", "Then x_n1 > 7."],
      ["Let x_n' ∈ ℕ.", "Suppose for all n' ∈ ℕ, x_n' > n'.", "Then x_n' > 7."],
      ["Let a be a function from ℕ to ℤ.", "Let A be a set of integers with 3 ∈ A.", "Then 3 ∈ {a_n | a_n ∈ A}."],
      ["Let a be a function from ℕ to ℤ.", "Then 5 ∈ {a_n ∈ ℤ | a_n > 0}."], ["Let a be a function from ℕ to ℤ.", "Then for all a_n ∈ ℤ, a_n = a_n."],
      ["Let a be a function from ℕ to ℕ.", "Suppose for all n ∈ ℕ, a_2n = n + 1.", "Then 1 = 2."],
      ["Let a be a function from ℕ to ℕ → ℤ.", "Let i, j ∈ ℕ.", "Then a_{ij} = a_{ji}."], ["Let a be a function from ℕ to ℤ.", "Let i, j ∈ ℕ.", "Then a_{ij} = a_{ji}."],
      ["Let x_n' ∈ ℕ.", "Suppose for all n ∈ ℕ, x_n' > n.", "Then x_n' > 7."], ["Let a_ijkl ∈ ℕ.", "Suppose for all i, j, k, l ∈ ℕ, a_ijkl > i.", "Then a_ijkl > 7."],
      ["Let a be a function from ℕ to ℕ.", "Let n' ∈ ℕ.", "Then a_2n' = 1."],
      ["Let a_ijk ∈ ℕ.", "Suppose for all i ∈ ℕ, a_ijk ≥ i.", "Then 1 = 1."],
      ["Let f be a function from ℤ to ℤ.", "Then f_2(3) = 3 * f(2)."], ["Let k, l, n, x ∈ ℤ.", "Then kln(x) = 1."],
      -- This is about the product, and not about something new with that name.
      ["Let a_n, k ∈ ℚ.", "Suppose a_nk ∈ ℤ.", "Then a_nk ∈ ℤ."],
      -- Words
      ["Let s, i, n, x ∈ ℤ.", "Suppose x = 0.", "Then sin(x) = 0."], ["Let d, e, t, a ∈ ℤ.", "Then deta = adet."],
      ["Let l, n, x, y ∈ ℤ.", "Then ln(x + y) = ln(x) + ln(y)."]] do
    let (_, messages) ← (← read).check (theoremOf lines)
    unless messages.hasErrors do throwError "{lines} was read"
  for (said, plain) in [
      (["Let a be a function from ℕ to ℤ.", "Suppose that for all n ∈ ℕ, a_n > n.", "Then for all n ∈ ℕ, a_n > 0."],
        ["Let a be a function from ℕ to ℤ.", "Suppose that for all n ∈ ℕ, a(n) > n.", "Then for all n ∈ ℕ, a(n) > 0."]),
      (["Let a be a function from ℕ to ℤ.", "Let n ∈ ℕ and k ∈ ℤ.", "Then a_nk = ka_n and a₁ = aₙ."],
        ["Let a be a function from ℕ to ℤ.", "Let n ∈ ℕ and k ∈ ℤ.", "Then a(n) * k = k * a(n) and a(1) = a(n)."]),
      (["Let a be a function from ℕ to ℤ and let n be a function from ℕ to ℕ.", "Suppose for all k ∈ ℕ, a_n_k > k.", "Then a_n_3 > 3."],
        ["Let a be a function from ℕ to ℤ and let n be a function from ℕ to ℕ.", "Suppose for all k ∈ ℕ, a(n(k)) > k.", "Then a(n(3)) > 3."]),
      (["Let a be a function from ℕ to ℤ.", "Let n ∈ ℕ and k ∈ ℤ.", "Then a_n(k + 1) ∈ {a_m | m ∈ ℕ}."],
        ["Let a be a function from ℕ to ℤ.", "Let n ∈ ℕ and k ∈ ℤ.", "Then a(n) * (k + 1) ∈ {a(m) | m ∈ ℕ}."]),
      (["Let a be a function from ℕ to ℤ.", "Suppose for all n ∈ ℕ, a_{n + 1} = 2a_n + a_{2n}.", "Then a_{12} = 3a_{0}."],
        ["Let a be a function from ℕ to ℤ.", "Suppose for all n ∈ ℕ, a(n + 1) = 2 * a(n) + a(2 * n).", "Then a(12) = 3 * a(0)."]),
      (["Let a be a function from ℕ to ℤ.", "Let k ∈ ℤ.", "Then a₁k = 1 and a_1a_2 = 2."], ["Let a be a function from ℕ to ℤ.", "Let k ∈ ℤ.", "Then a(1) * k = 1 and a(1) * a(2) = 2."]),
      (["Let f be a function from ℤ to ℤ.", "Let x, y ∈ ℤ.", "Then x^2(y + 1) = 1 and x^2f(x) = 2."],
        ["Let f be a function from ℤ to ℤ.", "Let x, y ∈ ℤ.", "Then x^2 * (y + 1) = 1 and x^2 * f(x) = 2."]),
      (["Let x_new ∈ ℕ.", "Then for all n ∈ ℕ, n + x_new = 3."], ["Let x ∈ ℕ.", "Then for all n ∈ ℕ, n + x = 3."]),
      (["Let x_max ∈ ℕ.", "Then for all m, a ∈ ℕ, m + a + x_max = 3."], ["Let x ∈ ℕ.", "Then for all m, a ∈ ℕ, m + a + x = 3."]),
      (["Let l, n, x, y ∈ ℤ.", "Then ln = 1 and nx(l + y) = 2."], ["Let l, n, x, y ∈ ℤ.", "Then l * n = 1 and n * x * (l + y) = 2."]),
      (["Let n, k ∈ ℕ.", "Then 2^nk = 1."], ["Let n, k ∈ ℕ.", "Then 2^(n * k) = 1."]),
      -- With one `n`, there is one `a_n`.
      (["Let a_n, n ∈ ℕ.", "Then a_n + n = n + a_n."], ["Let a, b ∈ ℕ.", "Then a + b = b + a."]),
      (["Then for all n ∈ ℕ, for all x_n ∈ ℕ, x_n = x_n."], ["Then for all n ∈ ℕ, for all x ∈ ℕ, x = x."]),
      (["Let f be a function from ℤ to ℤ.", "Let k, x, a_n ∈ ℤ.", "Then kf(x) = 2 and a_nf(x) = 3."],
        ["Let f be a function from ℤ to ℤ.", "Let k, x, a_n ∈ ℤ.", "Then k * f(x) = 2 and a_n * f(x) = 3."])] do
    let (a, b) := (← meaningOf said, ← meaningOf plain)
    unless a == b do throwError "{said} says\n{a}\nand not\n{b}"
  -- In Lean, `f_` is a name, and what comes after it is its argument.
  let (_, messages) ← (← read).check "def f_ (s : Set Nat) : Set Nat := s\nexample (f : Nat → Set Nat) : f_ {3} = {3} := rfl\nexample (g : Nat → Set Nat → Nat) (a_ : Set Nat → Nat) : g (a_ {3}) {3} = g (a_ {3}) {3} := rfl"
  if messages.hasErrors then throwError "{← liftIO <| messages.toList.mapM (·.toString)}"
  -- In a proof, too. What was there before the sentence is known, and a step about it has its Lean.
  for (statement, proof, isRight) in [("Let n, x_n ∈ ℕ with x_n = 1 and n = 1. Then n = 1.", "Then for all n ∈ ℕ, x_n = 1.\n  Then n = 1.", false),
      ("Let x_n ∈ ℕ with x_n = 0. Then for all n ∈ ℕ, n + 0 = n.", "Let n ∈ ℕ.\n  Then x_n + x_n = 0.\n  Then n + 0 = n.", true)] do
    let (trees, messages) ← (← read).check s!"distill theorem t\n  {statement}\nproof\n  {proof}\n"
    unless messages.hasErrors != isRight do throwError "{proof}: {← liftIO <| messages.toList.mapM (·.toString)}"
    let doc ← liftIO <| Distill.inspectTreesWithMessages trees messages
    if isRight && doc.declarations.any (·.steps.any fun s => ((s.leanSource?.getD "").splitOn "cannot say").length > 1) then throwError "{proof}: a step has no Lean"

-- The author's `h1` in Lean does not hide what we would call `h1`.
run_cmd below header do
  let source := "distill theorem t\n  Let A and B be sets.\n  Then A ∩ B ⊆ B ∩ A.\nproof\n  Let x ∈ A ∩ B.\n  We have that x ∈ A and x ∈ B (by the definition of intersection).\n  have h1 : 1 + 1 = 2 := by omega\n  obtain ⟨h2, h3⟩ : 1 = 1 ∧ 2 = 2 := ⟨rfl, rfl⟩\n  We have that 2 + 1 = 3.\n  Therefore, x ∈ B ∩ A (by the definition of intersection)."
  if let some problem ← codeViewProblem? (← read) source then throwError problem
  -- A step that takes one of ours and gives the name to something else means ours.
  for step in ["obtain ⟨h1, h2⟩ := h1\n  exact h1", "have h1 := h1.1\n  exact h1", "exact h1.1"] do
    let (_, messages) ← (← read).check s!"distill theorem t\n  Let n ∈ ℕ. Suppose n > 3.\n  Then n > 2.\nproof\n  Then n > 2 and n + 1 > 4.\n  {step}\n"
    if messages.hasErrors then throwError "{step}: {← liftIO <| messages.toList.mapM (·.toString)}"

end Distill.Tests.StatementForms
