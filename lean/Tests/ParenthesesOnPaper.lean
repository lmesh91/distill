import Distill.Course

/-!
Parentheses on the page. Without them, `(A ∪ B)ᶜ` was typeset as `A ∪ Bᶜ`, which is another set, and nothing that Lean checks could see it.
-/

namespace Distill.Tests.ParenthesesOnPaper

open Distill Distill.Set Distill.English Lean Elab Command Meta

-- Notation that Distill knows nothing about, as from another library
def Foo (A : Set α) : Set α := A
notation:max A:max "°" => Foo A
def fac : Nat → Nat | 0 => 1 | n+1 => (n+1) * fac n
notation:80 n:80 "!!" => fac n
def Bar (A B : Set α) : Set α := A ∪ B
infixl:60 " ⊛ " => Bar
def Boundary (A : Set α) : Set α := A
prefix:30 "∂" => Boundary
def plus (m n : Nat) : Nat := m + n
infixl:65 " ⊞ " => plus
def size : Nat → Nat := id
notation "‖" m "‖" => size m
def tri (m n : Nat) : Nat := m - n
infixr:73 " ▷ " => tri
def join (n : Nat) (f : Nat → Nat) : Nat := f n
notation:67 "∐ " n ", " f:67 => join n f

run_cmd
  for (formula, wanted) in [
      (← `(fun (A B : Set Nat) => (A ∪ B)ᶜ),
        "(A \\cup B)^{c}"),
      (← `(fun (A B : Set Nat) => Aᶜ ∩ Bᶜᶜ),
        "A^{c} \\cap (B^{c})^{c}"),
      (← `(fun (A B : Set Nat) => (A ∪ B)°),
        "(A ∪ B) °"),
      (← `(fun (n : Nat) => (n + 1)!! * 2),
        "((n + 1) !!) \\cdot 2"),
      -- Inside of what Distill knows, too
      (← `(fun (A B : Set Nat) => (A ⊛ B)ᶜ),
        "(A ⊛ B)^{c}"),
      (← `(fun (A B C : Set Nat) => (A ⊛ B) ∩ C),
        "(A ⊛ B) \\cap C"),
      (← `(fun (A B C : Set Nat) => (A ∩ B) ⊛ C),
        "A ∩ B ⊛ C"),
      (← `(fun (A B : Set Nat) => Product (A ⊛ B) A),
        "(A ⊛ B) \\times A"),
      (← `(fun (A B : Set Nat) => (∂A) ∪ B),
        "(∂ A) \\cup B"),
      (← `(fun (A B : Set Nat) => A ⊛ B = B ⊛ A),
        "A ⊛ B = B ⊛ A"),
      (← `(fun (m n k : Nat) => (m ⊞ n) * k),
        "(m ⊞ n) k"),
      (← `(fun (m n : Nat) => (m ⊞ n)^2),
        "(m ⊞ n)^{2}"),
      (← `(fun (m n : Nat) => m ⊞ n < 2),
        "m ⊞ n < 2"),
      -- What goes on to the end, with something after it
      (← `(fun (c a : Nat) => (∐ a, fun n => n) + c),
        "(∐ a , \\operatorname{fun} n => n) + c"),
      (← `(fun (c a : Nat) => c + ∐ a, id),
        "c + (∐ a , \\mathrm{id})"),
      -- A product has no sign that could say how much belongs to it.
      (← `(fun (a b c : Nat) => c * (a ▷ b)),
        "c (a ▷ b)"),
      (← `(fun (a b c : Nat) => (a ▷ b) * c),
        "(a ▷ b) c"),
      (← `(fun (m n : Nat) => ‖m ⊞ n‖^2),
        "‖ m ⊞ n ‖^{2}"),
      (← `(fun (f : Nat → Nat) (B : Set Nat) => Preimage f (Image f B ∪ B)),
        "f^{-1}(f(B) \\cup B)"),
      (← `(fun (f g : Nat → Nat) (B : Set Nat) => Preimage (g ∘ f) B),
        "(g \\circ f)^{-1}(B)"),
      (← `(fun (f g : Nat → Nat) (B : Set Nat) => Image (g ∘ f) B),
        "(g \\circ f)(B)"),
      (← `(fun (A B : Set Nat) => PowerSet (A ∪ B)),
        "\\mathcal{P}(A \\cup B)"),
      (← `(fun (A B : Set Nat) => Product (A ∪ B) A ∩ Product A B),
        "((A \\cup B) \\times A) \\cap (A \\times B)"),
      (← `(fun (A B C : Set Nat) => A ∩ B ⊊ B ∪ C),
        "A \\cap B \\subsetneq B \\cup C"),
      (← `(fun (f g : Nat → Nat) (n : Nat) => (g ∘ f) n),
        "(g \\circ f)(n)"),
      (← `(fun (f g h : Nat → Nat) => (h ∘ (g ∘ f)) = (h ∘ g) ∘ f),
        "h \\circ (g \\circ f) = (h \\circ g) \\circ f"),
      (← `(fun (A B C : Set Nat) => Product A (B ∩ C) = Product A B ∩ Product A C),
        "A \\times (B \\cap C) = (A \\times B) \\cap (A \\times C)")] do
    let latex ← liftTermElabM do
      let e ← Term.elabTerm formula none
      Term.synthesizeSyntheticMVarsNoPostponing
      lambdaTelescope (← instantiateMVars e) fun _ body => Core.exprToLatex body
    unless latex == wanted do logError m!"{formula} is typeset as{indentD latex}\nand not as{indentD wanted}"

end Distill.Tests.ParenthesesOnPaper
