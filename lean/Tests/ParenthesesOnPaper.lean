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

run_cmd
  for (formula, wanted) in [
      (← `(fun (A B : Set Nat) => (A ∪ B)ᶜ),
        "(A \\cup B)^{c}"),
      (← `(fun (A B : Set Nat) => Aᶜ ∩ Bᶜᶜ),
        "A^{c} \\cap (B^{c})^{c}"),
      (← `(fun (A B : Set Nat) => (A ∪ B)°),
        "( A ∪ B ) °"),
      (← `(fun (n : Nat) => (n + 1)!! * 2),
        "( n + 1 ) !! \\cdot 2"),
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
