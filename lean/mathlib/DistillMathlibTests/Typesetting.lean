import DistillMathlib

/-!
# Mathlib as a book would print it
-/

open Lean Meta Elab Command Distill Distill.Core Filter Topology

namespace DistillMathlibTests.Typesetting

private def shows (term : TSyntax `term) (expected : String) : CommandElabM Unit :=
  runTermElabM fun _ => do
    let e ← Term.elabTermAndSynthesize term none
    let latex ← exprToLatex (← instantiateMVars e)
    if latex != expected then logErrorAt term m!"{latex}   not   {expected}"

variable (x y ε : ℝ) (n k : ℕ) (a : ℕ → ℝ) (L : ℝ) (f g : ℝ → ℝ) (A B : Set ℝ) (s : Finset ℕ)
  {G H : Type} [Group G] [Group H] (φ : G →* H) (K : Subgroup G) (u : G)

run_cmd do
  shows (← `(|x - y| / 2)) "\\frac{|x - y|}{2}"
  shows (← `(√2 ^ 2)) "\\sqrt{2}^{2}"
  shows (← `((x + y) / 2 * x)) "\\frac{x + y}{2} \\cdot x"
  shows (← `(max n k)) "\\max(n, k)"
  shows (← `(∑ i ∈ Finset.range (n + 1), i)) "\\sum_{i = 0}^{n} i"
  shows (← `(∑ i ∈ Finset.range n, (a i + 1))) "\\sum_{i = 0}^{n - 1} (a(i) + 1)"
  shows (← `(2 * ∑ i ∈ Finset.range n, a i)) "2 \\sum_{i = 0}^{n - 1} a(i)"
  shows (← `((∑ i ∈ s, a i) * x)) "(\\sum_{i \\in s} a(i)) x"
  shows (← `(∏ i ∈ Finset.Icc 1 n, i)) "\\prod_{i = 1}^{n} i"
  shows (← `(∑ i : Fin 3, x)) "\\sum_{i} x"

run_cmd do
  shows (← `(f ⁻¹' (f '' A))) "f^{-1}(f(A))"
  shows (← `((g ∘ f) ⁻¹' A)) "(g \\circ f)^{-1}(A)"
  shows (← `(f '' (A ∪ B))) "f(A \\cup B)"
  shows (← `((A ∩ B)ᶜ)) "(A \\cap B)^{c}"
  shows (← `(Aᶜ ∪ Bᶜ)) "A^{c} \\cup B^{c}"
  shows (← `((A ∪ B) ∩ Aᶜ)) "(A \\cup B) \\cap A^{c}"
  shows (← `(A ∪ B ∩ Aᶜ)) "A \\cup B \\cap A^{c}"
  shows (← `(A ∩ B ⊆ A ∪ B)) "A \\cap B \\subseteq A \\cup B"
  shows (← `(Set.Icc x y)) "[x, y]"
  shows (← `(ℕ → Set ℝ)) "\\mathbb{N} \\to \\mathcal{P}(\\mathbb{R})"

run_cmd do
  shows (← `(Tendsto a atTop (𝓝 L))) "\\lim_{n \\to \\infty} a(n) = L"
  shows (← `(Tendsto (fun m => a m + 1) atTop (𝓝 (L + 1)))) "\\lim_{m \\to \\infty} (a(m) + 1) = L + 1"
  shows (← `(Tendsto f (𝓝 x) (𝓝 (f x)))) "\\lim_{y \\to x} f(y) = f(x)"
  shows (← `(Tendsto f atTop atTop)) "\\lim_{x \\to \\infty} f(x) = \\infty"
  shows (← `(∫ t in x..y, f t)) "\\int_{x}^{y} f(t) \\, dt"
  shows (← `(deriv f x)) "f'(x)"
  shows (← `(closure A)) "\\overline{A}"

run_cmd do
  shows (← `(φ.ker = ⊥)) "\\ker φ = \\{1\\}"
  shows (← `(φ u)) "φ(u)"
  shows (← `(Function.Injective φ)) "\\mathrm{Injective}(φ)"
  shows (← `(u⁻¹ ∈ K)) "u^{-1} \\in K"
  shows (← `(n.choose k)) "\\binom{n}{k}"
  shows (← `((n + 1).factorial)) "(n + 1)!"
  shows (← `(n ≡ k [MOD 3])) "n \\equiv k \\pmod{3}"
  shows (← `(s.card)) "|s|"

end DistillMathlibTests.Typesetting
