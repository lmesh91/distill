import Distill

/-!
# Notation that depends on what it is about

Products are written as in a book, and `distill latex` changes how anything is written.
-/

open Lean Meta Elab Command Distill Distill.Core

namespace Distill.Tests.Typesetting

variable (a b c : Rat) (k n : Nat)

private def fact (n : Nat) : Nat := n

private def shows (term : TSyntax `term) (expected : String) : CommandElabM Unit :=
  runTermElabM fun _ => do
    let e ← Term.elabTermAndSynthesize term none
    let latex ← exprToLatex (← instantiateMVars e)
    if latex != expected then throwErrorAt term "{latex}"

run_cmd do
  shows (← `(2 * k)) "2 k"
  shows (← `(k * 2)) "k \\cdot 2"
  shows (← `((2 * 3 : Nat))) "2 \\cdot 3"
  shows (← `(n * n)) "n \\cdot n"
  shows (← `(n * (n + 1))) "n (n + 1)"
  shows (← `(2 * k * n)) "2 k n"
  shows (← `(2 * (k * n))) "2 (k n)"
  shows (← `(a * -b)) "a (-b)"
  shows (← `(a / b * c)) "a / b \\cdot c"
  shows (← `(a / (b * c))) "a / (b c)"
  shows (← `(k * 2 ^ n)) "k \\cdot 2^{n}"
  shows (← `((n + 1) * fact n)) "(n + 1) \\, \\mathrm{fact}(n)"
  shows (← `(fact n * k)) "\\mathrm{fact}(n) k"
  -- Parentheses that the equation is about, and only there
  shows (← `((n + k) + 1 = n + (k + 1))) "(n + k) + 1 = n + (k + 1)"
  shows (← `((n + k) + 1 = n + (k + 1) ∧ n + k = k + n)) "(n + k) + 1 = n + (k + 1) \\land n + k = k + n"
  shows (← `(n + k + 1 = 1)) "n + k + 1 = 1"

section
-- The last rule that fits is used, so a file can write it differently.
distill latex HMul.hMul "#1 \\times #2" when both sides are the same
distill latex HDiv.hDiv "\\frac{#1}{#2}"
distill latex fact "#1!" when the left side ends with a word
end

run_cmd do
  shows (← `(n * n)) "n \\times n"
  shows (← `(2 * k)) "2 k"
  shows (← `((a + b) / c * a)) "\\frac{a + b}{c} \\cdot a"
  -- No rule fits, so nothing changes.
  shows (← `(fact n)) "\\mathrm{fact}(n)"

end Distill.Tests.Typesetting
