import Tests.CodeViewLib
import Tests.HowMany

/-!
Proper subsets, signs that somebody mistakes for each other, and functions of which nobody has said where they go. In each of these, Distill once
suggested or took something that is not what its author means.
-/

namespace Distill.Tests.ProperSubsets

open Distill Distill.Set Distill.English
open HowMany (understood)
open Lean Elab Command

def Within (A B : Set α) : Prop := A ⊆ B
distill noun "part of {B}" (A B : Set α) := Within A B
def SameAs (m n : Int) : Prop := m = n
distill noun "copy of {n}" (m n : Int) := SameAs m n

run_cmd
  for (said, wanted) in [
      ("Let A and B be sets. Then A is a proper subset of B.", "∀ {α : Type u_1} {A B : Set α}, A ⊊ B"),
      ("Let A and B be sets. Then A is a strict subset of B.", "∀ {α : Type u_1} {A B : Set α}, A ⊊ B"),
      ("Let A and B be sets. If A is properly contained in B, then A ≠ B.", "∀ {α : Type u_1} {A B : Set α}, A ⊊ B → A ≠ B"),
      ("Let A be a set. Then A is not a proper subset of itself.", "∀ {α : Type u_1} {A : Set α}, ¬A ⊊ A"),
      ("Let A and B be sets. Then A is a proper subset of B if and only if A ⊆ B and A ≠ B.",
        "∀ {α : Type u_1} {A B : Set α}, A ⊊ B ↔ A ⊆ B ∧ A ≠ B"),
      -- "itself", in the words of somebody else, too
      ("Let A be a set. Then A is a part of itself.", "∀ {α : Type u_1} {A : Set α}, Within A A"),
      ("Let n be an integer. Then n is a copy of itself.", "∀ (n : Int), SameAs n n"),
      ("Let n be an integer. Then n is a divisor of itself.", "∀ (n : Int), n ∣ n"),
      -- Books differ about this sign, and neither of the two is a correction of the other.
      ("Let A and B be sets. If A ⊂ B, then A ⊆ B.",
        "error: '⊂' does not say whether 'A' and 'B' can be equal, and books differ. Write 'A ⊊ B' for a proper subset, and 'A ⊆ B' for any subset"),
      ("Let A and B be sets. Then A - B ⊆ A.",
        "error: 'A' is a set and 'B' is a set, so 'A - B' does not make sense. Did you mean 'A \\ B'?"),
      -- In some books, this is the symmetric difference.
      ("Let A and B be sets. Then A + B = B.",
        "error: 'A' is a set and 'B' is a set, so 'A + B' does not make sense"),
      ("Let A and B be sets. Then A * B ⊆ A.",
        "error: 'A' is a set and 'B' is a set, so 'A * B' does not make sense"),
      -- Where `g` goes is no detail: with `g : B → A`, this is about fewer functions.
      ("Let f : A → B. If g ∘ f is injective, then f is injective.",
        "error: nothing says from where to where 'g' goes. Say it in a sentence before, as in 'Let g : B → C be a function.'"),
      ("Let f : A → B. If g ∘ f is surjective, then g is surjective.",
        "error: nothing says from where to where 'g' goes. Say it in a sentence before, as in 'Let g : B → C be a function.'"),
      ("If f is injective, then f is injective.",
        "error: nothing says from where to where 'f' goes. Say it in a sentence before, as in 'Let f : B → C be a function.'"),
      -- The same for a letter that "for some" and "for all" bring in. With `g : B → A`, the first is false for an empty `A`, and was accepted.
      ("Let f : A → B be a function and let b ∈ B. If g ∘ f is injective for some g, then there is x ∈ A such that x = x.",
        "error: nothing says from where to where 'g' goes. Say it there, as in 'g : B → C'"),
      ("Let f : A → B be a function. If g ∘ f = h ∘ f implies g = h for all g and h, then f is surjective.",
        "error: nothing says from where to where 'g' goes. Say it there, as in 'g : B → C'"),
      ("Let R be a relation on A. If S is not reflexive for every S, then R = R.",
        "error: nothing says what 'S' is a relation on. Say it there, as in 'relation S on A'"),
      ("Let R be a relation. If S is symmetric, then S is symmetric.",
        "error: nothing says what 'S' is a relation on. Say it in a sentence before, as in 'Let S be a relation on A.'"),
      ("Let f : A → B be a function and let C be a set. If g ∘ f = h ∘ f implies g = h for all functions g, h : B → C, then f = f.",
        "∀ {A : Sort u_1} {B : Sort u_2} (f : A → B) (C : Type u_3), (∀ (g h : B → C), g ∘ f = h ∘ f → g = h) → f = f"),
      ("Let R be a relation on A. If S is reflexive for some relation S on A, then R = R.",
        "∀ {A : Sort u_1} (R : A → A → Prop), (∃ S, Reflexive S) → R = R"),
      ("Let f : ℤ → ℤ be a function. If f = g for some g, then f = f.", "∀ (f : Int → Int), (∃ g, f = g) → f = f"),
      -- Words that leave their sets open do not take those that are there either. With `A → A`, this one was accepted, and it is false.
      ("Let f : A → B be a function. Suppose that for all x, y ∈ A, x = y. Then every function is injective.",
        "error: this does not say from where to where the function goes. Say it, as in 'function from A to B'"),
      ("Let f : A → B be a function and let g and h be functions. Suppose that for all x, y ∈ A, x = y. Then g = h.",
        "error: this does not say from where to where the function goes. Say it, as in 'function from A to B'"),
      ("Let f : A → B be a function. If there is a nonempty set, then there is a ∈ A such that a = a.",
        "error: this does not say what the sets in it are sets of. Say it, as in 'a set A of integers'"),
      ("Let f : A → B be a function. If x = x for some x, then f = f.",
        "error: this does not say what kind of objects these are. Introduce them, as in \"Let x be an integer.\""),
      ("Let f : A → B be a function and let X be a set. Then X = X.",
        "∀ {A : Sort u_1} {B : Sort u_2} {α : Type u_3} (f : A → B) {X : Set α}, X = X"),
      ("Let f : α → β be a function and let X be a set. Then X = X.",
        "∀ {α : Sort u_1} {β : Sort u_2} {γ : Type u_3} (f : α → β) {X : Set γ}, X = X"),
      ("Let α be a type and let X be a set. Then X = X.", "∀ {β : Type u_1} (α : Type) {X : Set β}, X = X"),
      ("Let f : A → B be a function. Let R be a relation. Then R = R.",
        "∀ {A : Sort u_1} {B : Sort u_2} {α : Type u_3} (f : A → B) {R : α → α → Prop}, R = R"),
      ("Let A be a set. If R is a reflexive relation, then R is reflexive.",
        "error: this does not say what 'relation' is about, and there is more than one thing here that it could be. Say it, as in 'relation on A'"),
      -- The same in the other order, and with another relation. With one set for all of them, both were accepted, and are false.
      ("Let R be a relation and let X be a set. Suppose that x ∈ X for every x. Suppose that x = y for all x, y ∈ X. Then R is symmetric.",
        "error: this does not say what 'set' is about, and there is more than one thing here that it could be. Say it, as in 'set of integers'"),
      -- What has nothing to do with it does not matter.
      ("Let R be a relation. Let n be an integer. Then n = n.", "∀ {α : Type u_1} {R : α → α → Prop} (n : Int), n = n"),
      ("Let R and S be relations and let n be an integer. Then n = n.", "∀ {α : Type u_1} {R S : α → α → Prop} (n : Int), n = n"),
      ("Let R be a relation and let S be a relation on A. Then S = S.",
        "∀ {A : Sort u_1} {α : Type u_2} {R : α → α → Prop} (S : A → A → Prop), S = S"),
      -- A set of relations is no set of its things either.
      ("Let F be a set of relations. If X is nonempty for some X, then F = F.",
        "error: this does not say what the sets in it are sets of. Say it, as in 'a set A of integers'"),
      ("Let F be a set of relations. If a = b, then b = a.",
        "∀ {α : Type u_1} (F : Set (α → α → Prop)) (β : Type u_2) (a b : β), a = b → b = a"),
      ("Let f : A → B be a function and let X be a set. If X ⊆ A, then f(X) = f(X).",
        "error: nothing says that 'X' is a part of 'A', so 'f(X)' does not make sense. Write 'Let X be a subset of A.'"),
      ("Let R be a relation. Suppose that x = y for all x and y such that x R y. Then every relation is symmetric.",
        "error: this does not say what 'relation' is about, and there is more than one thing here that it could be. Say it, as in 'relation on A'"),
      -- The type of a relation is its own, whatever word or letter comes after it. The first one was accepted, and is false for one on the empty set.
      ("Let R be a relation. Suppose that x R x for all x. If X is nonempty for some X, then there is x such that x R x.",
        "error: this does not say what the sets in it are sets of. Say it, as in 'a set A of integers'"),
      ("Let R be a relation. If A ⊆ B, then A = B.",
        "∀ {α : Type u_1} {R : α → α → Prop} (β : Type u_2) (A B : Set β), A ⊆ B → A = B"),
      ("Let R be a relation. If a = b, then b = a.",
        "∀ {α : Type u_1} {R : α → α → Prop} (β : Type u_2) (a b : β), a = b → b = a"),
      ("Let R be a relation. If x R y, then y R x.", "∀ {α : Type u_1} {R : α → α → Prop} (x y : α), R x y → R y x"),
      ("Let R, S and T be relations. Then R = S.", "∀ {α : Type u_1} {R S : α → α → Prop} {T : α → α → Prop}, R = S"),
      ("Let R and S be relations. Then R = S.", "∀ {α : Type u_1} {R S : α → α → Prop}, R = S"),
      ("Let F be a set of sets and let A ∈ F. Then A = A.", "∀ {α : Type u_1} (F : Set (Set α)) {A : Set α}, A ∈ F → A = A"),
      ("Let A and B be sets and let x be an element of α. If x ∈ A ∩ B, then x ∈ A.",
        "∀ {α : Type u_1} {A B : Set α} (x : α), x ∈ A ∩ B → x ∈ A"),
      ("Let f : A → B. Suppose that g ∘ f is injective. Then f is injective.",
        "∀ {A : Sort u_1} {B : Sort u_2} {β : Sort u_3} {g : B → β} (f : A → B),   Function.Injective (g ∘ f) → Function.Injective f"),
      ("Let f : A → B be a function. Then f : A → C is injective.",
        "error: above, this is 'f : A → B', and not 'f : A → C'"),
      ("Let f : A → B be a function. If f : A → B is injective, then f = f.",
        "∀ {A : Sort u_1} {B : Sort u_2} (f : A → B), Function.Injective f → f = f")] do
    let is ← understood said
    unless is == wanted do logError m!"{said}\nis read as{indentD is}\nand not as{indentD wanted}"

-- What comes from `variable` has been named by the author, so Distill does not take it for its own.
section
variable {α : Type} [Subsingleton α]
distill theorem of any sets
  Let X and Y be sets. Then X ∩ Y ⊆ X.
proof
  Let x ∈ X ∩ Y. Then x ∈ X.
/-- info: Distill.Tests.ProperSubsets.of_any_sets.{u_1} {β : Type u_1} {X Y : Set β} : X ∩ Y ⊆ X -/
#guard_msgs in #check of_any_sets
end

distill theorem a proper subset leaves something out
  Let A and B be sets. If A is a proper subset of B, then there is x ∈ B such that x ∉ A.
proof
  Suppose that A ⊊ B. Then A ⊆ B and A ≠ B. Suppose for contradiction that there is no x ∈ B such that x ∉ A.
  Then B ⊆ A. Since A ⊆ B and B ⊆ A, A = B. This is a contradiction.

distill theorem one of two
  Then {1} ⊊ {1, 2}.
proof
  We show that {1} ⊆ {1, 2}. Let x ∈ {1}. Then x = 1. So x ∈ {1, 2}.
  We show that {1} ≠ {1, 2}. Then 2 ∈ {1, 2} and 2 ∉ {1}.

distill theorem no set is a proper subset of itself
  Let A be a set. Then A is not a proper subset of itself.
proof
  Suppose that A ⊊ A. Then A ≠ A, which is a contradiction.

/-- The first error in this proof -/
private def errorOf (statement argument : String) : CommandElabM String := do
  let .ok stx := Parser.runParserCategory (← getEnv) `command s!"distill theorem tried\n  {statement}\nproof\n  {argument}\n" | return "it cannot be read"
  let saved ← get
  modify ({ · with messages := {} })
  withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) <| elabCommand stx
  let messages := (← get).messages
  set saved
  let some first := messages.toList.find? (·.severity == .error) | return "none"
  first.data.toString

/-! False things stay false, and what is refused says how it can be shown. -/

run_cmd
  for (statement, argument, wanted) in [
      ("Let A and B be sets. If A ⊆ B, then A ⊊ B.", "Suppose that A ⊆ B. Then A ⊊ B.", "Distill cannot see that this follows"),
      ("Let A be a set. Then ∅ ⊊ A.", "Clearly.", ""),
      ("Let A and B be sets. If A ⊊ B, then B ⊆ A.", "Suppose that A ⊊ B. Then B ⊆ A.", "Distill cannot see that this follows"),
      ("Let A, B and C be sets. If A ⊊ B and B ⊆ C, then A ⊊ C.", "Suppose that A ⊊ B and B ⊆ C. Let x ∈ A. Then x ∈ C.",
        "'A ⊊ C' has two parts. Say which one you show, as in 'We show that A ⊆ C.'"),
      ("Let A and B be sets. Then A ⊆ B if and only if A ∩ B = A.",
        "Suppose A ⊆ B. Then A ∩ B = A. Conversely, suppose A ∩ B = A. Then A ⊆ B.",
        "Two sets are equal if each has the elements of the other: 'We show that A ∩ B = A. Let x ∈ A ∩ B. …', and then 'Conversely, let x ∈ A. …'"),
      ("Let A and B be sets. If A ⊆ B, then A ⊊ B.", "Suppose that A ⊆ B. Then A ⊊ B.",
        "'We show that A ⊆ B. …', and then 'We show that A ≠ B. …'"),
      -- Nobody has written `Image f A`, and `x` is taken here.
      ("Let f : A → A be a function and let X be a subset of A. Then f(X) = X.", "Then f(X) = X.", "Take any element of the one"),
      ("Let A be a set, let B be a set and let x ∈ A. Then A ⊆ B.", "Then A ⊆ B.", "'We show that A ⊆ B. Let y ∈ A. …', up to 'y ∈ B'")] do
    let is ← errorOf statement argument
    if is == "none" || (is.splitOn wanted).length < 2 && wanted != "" then logError m!"{statement}\nsays{indentD is}\nand not{indentD wanted}"

/-! A definition that is not finished is not there, so nothing that shows it can panic. -/

run_cmd
  for says in ["Let f : A → B be a function. We say that f is tiny if every relation is reflexive.",
      "Let f : A → B be a function. We say that f is tiny if every set is empty.",
      "Let f : A → B be a function. We say that f is tiny if every function is injective.",
      "Let R be a relation. We say that R is tiny if every set is empty.",
      "Let R be a relation. We say that R is tiny if every relation is equal to R.",
      "A tiny is a set A with a relation R such that for all x ∈ A, x R x."] do
    -- What cannot be read to its end has an error, and the part before it is elaborated, as in a document.
    let scope := (← get).scopes.head!
    let (stx, _, unread) := Parser.parseCommand (Parser.mkInputContext s!"distill def tiny\n  {says}\n" "<test>")
      { env := ← getEnv, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls } {} {}
    let saved ← get
    modify ({ · with messages := {} })
    withScope (fun sc => { sc with opts := Elab.async.set sc.opts true }) <| elabCommand stx
    let (env, messages) := (← getEnv, (← get).messages)
    set saved
    unless messages.hasErrors || unread.hasErrors do logError m!"'{says}' says nothing about its sets, and is accepted"
    for m in messages.toList do
      if (← m.data.toString).startsWith "(kernel)" then logError m!"'{says}' shows its author {m.data}"
    if let some c := env.find? `Distill.Tests.ProperSubsets.tiny then
      if c.value?.any (·.hasExprMVar) || c.type.hasExprMVar then logError m!"'{says}' leaves a definition with a hole"

end Distill.Tests.ProperSubsets
