import Distill.Library.Base
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.RingTheory.Ideal.Maps

/-!
# How Mathlib is typeset

`Distill.Core.LatexRules` explains the patterns. An exception comes after the rule.
-/

open Finset Filter Topology MeasureTheory

/-! ## Numbers -/

distill latex (Real) "\\mathbb{R}"
distill latex (Complex) "\\mathbb{C}"
distill latex (Rat) "\\mathbb{Q}"
distill latex (ENNReal) "[0, \\infty]"
distill latex (NNReal) "[0, \\infty)"
distill latex (ZMod n) "\\mathbb{Z}/#n"
distill latex (Fin n) "\\{0, \\dots, #n-1\\}"
distill latex (abs a) "|#a|"
distill latex (norm a) "\\|#a\\|"
distill latex (nnnorm a) "\\|#a\\|"
distill latex (dist a b) "d(#a, #b)"
distill latex (inner 𝕜 a b) "\\langle #a, #b \\rangle"
distill latex (Real.sqrt a) "\\sqrt{#a}"
distill latex (NNReal.sqrt a) "\\sqrt{#a}"
distill latex (Real.exp a) "e^{#a}"
distill latex (Real.log a) "\\log #a"
distill latex (Real.sin a) "\\sin #a"
distill latex (Real.cos a) "\\cos #a"
distill latex (Real.pi) "\\pi"
distill latex (Complex.I) "i"
distill latex (star a) "\\overline{#a}"
distill latex (max a b) "\\max(#a, #b)"
distill latex (min a b) "\\min(#a, #b)"
distill latex (Nat.factorial n) "#n!"
distill latex (Nat.choose n k) "\\binom{#n}{#k}"
distill latex (Nat.gcd a b) "\\gcd(#a, #b)"
distill latex (Int.gcd a b) "\\gcd(#a, #b)"
distill latex (Nat.lcm a b) "\\operatorname{lcm}(#a, #b)"
distill latex (Nat.totient n) "\\varphi(#n)"
distill latex (Int.floor a) "\\lfloor #a \\rfloor"
distill latex (Int.ceil a) "\\lceil #a \\rceil"
distill latex (Nat.floor a) "\\lfloor #a \\rfloor"
distill latex (Nat.ceil a) "\\lceil #a \\rceil"
distill latex (Nat.ModEq n a b) "#a \\equiv #b \\pmod{#n}"
distill latex (Int.ModEq n a b) "#a \\equiv #b \\pmod{#n}"
section
variable {K : Type*} [DivisionRing K]
distill latex ((a : K) / b) "\\frac{#a}{#b}"
end

/-! ## Sets and functions -/

distill latex (Set α) "\\mathcal{P}(#α)"
distill latex (Set.image f A) "#f(#A)"
distill latex (Set.preimage f A) "#f^{-1}(#A)"
distill latex (Set.range (f : α → β)) "#f(#α)"
distill latex (Set.range (Rat.cast : ℚ → ℝ)) "\\mathbb{Q}"
distill latex (Set.univ (α := α)) "#α"
distill latex (compl A) "#A^{c}"
section
-- Mathlib writes `max` and `≤` of sets like this.
variable [DecidableEq α] {A B : Set α} {S T : Finset α}
distill latex (A ∪ B) "#A \\cup #B"
distill latex (A ∩ B) "#A \\cap #B"
distill latex (A ⊆ B) "#A \\subseteq #B"
distill latex (A ⊂ B) "#A \\subset #B"
distill latex (S ∪ T) "#S \\cup #T"
distill latex (S ∩ T) "#S \\cap #T"
distill latex (S ⊆ T) "#S \\subseteq #T"
distill latex (S ⊂ T) "#S \\subset #T"
end
distill latex (A ×ˢ B) "#A \\times #B"
distill latex (Set.powerset A) "\\mathcal{P}(#A)"
distill latex (Set.iUnion A) "\\bigcup_{#x} #A"
distill latex (Set.iInter A) "\\bigcap_{#x} #A"
distill latex (Set.Icc a b) "[#a, #b]"
distill latex (Set.Ioo a b) "(#a, #b)"
distill latex (Set.Ico a b) "[#a, #b)"
distill latex (Set.Ioc a b) "(#a, #b]"
distill latex (Set.Ici a) "[#a, \\infty)"
distill latex (Set.Ioi a) "(#a, \\infty)"
distill latex (Set.Iic a) "(-\\infty, #a]"
distill latex (Set.Iio a) "(-\\infty, #a)"
distill latex (Set.ncard A) "|#A|"
distill latex (Set.encard A) "|#A|"
distill latex (sSup A) "\\sup #A"
distill latex (sInf A) "\\inf #A"
distill latex (iSup f) "\\sup_{#x} #f"
distill latex (iInf f) "\\inf_{#x} #f"

/-! ## Finite sets, sums and products -/

distill latex (Finset.card s) "|#s|"
section
variable {α : Type*} [Fintype α]
distill latex (Fintype.card α) "|#α|"
end
distill latex (Nat.card α) "|#α|"
distill latex (Finset.range n) "\\{0, \\dots, #n-1\\}"
distill latex (Finset.range 0) "\\emptyset"
distill latex (Finset.sum s f) "\\sum_{#x \\in #s} #f"
distill latex (Finset.prod s f) "\\prod_{#x \\in #s} #f"
distill latex (Finset.sum Finset.univ f) "\\sum_{#x} #f"
distill latex (Finset.prod Finset.univ f) "\\prod_{#x} #f"
distill latex (Finset.sum (Finset.range n) f) "\\sum_{#x = 0}^{#n-1} #f"
distill latex (Finset.prod (Finset.range n) f) "\\prod_{#x = 0}^{#n-1} #f"
distill latex (Finset.sum (Finset.Icc a b) f) "\\sum_{#x = #a}^{#b} #f"
distill latex (Finset.prod (Finset.Icc a b) f) "\\prod_{#x = #a}^{#b} #f"

/-! ## Analysis and topology -/

distill latex (closure A) "\\overline{#A}"
distill latex (interior A) "#A^{\\circ}"
distill latex (frontier A) "\\partial #A"
distill latex (Metric.ball a r) "B(#a, #r)"
distill latex (Metric.closedBall a r) "\\overline{B}(#a, #r)"
distill latex (deriv f a) "#f'(#a)"
distill latex (deriv f) "#f'"
distill latex (tsum f) "\\sum_{#x} #f"
section
variable {f : ℕ → ℝ}
distill latex (tsum f) "\\sum_{#x = 0}^{\\infty} #f"
end
distill latex (MeasureTheory.integral μ f) "\\int #f \\, d#μ"
distill latex (intervalIntegral f a b MeasureTheory.volume) "\\int_{#a}^{#b} #f \\, d#x"
distill latex (Filter.Tendsto f (𝓝 a) (𝓝 L)) "\\lim_{#x \\to #a} #f = #L"
distill latex (Filter.Tendsto f (𝓝[≠] a) (𝓝 L)) "\\lim_{#x \\to #a} #f = #L"
distill latex (Filter.Tendsto f Filter.atTop (𝓝 L)) "\\lim_{#x \\to \\infty} #f = #L"
distill latex (Filter.Tendsto f Filter.atBot (𝓝 L)) "\\lim_{#x \\to -\\infty} #f = #L"
distill latex (Filter.Tendsto f Filter.atTop Filter.atTop) "\\lim_{#x \\to \\infty} #f = \\infty"
distill latex (Filter.Tendsto f (𝓝 a) Filter.atTop) "\\lim_{#x \\to #a} #f = \\infty"

/-! ## Algebra -/

distill latex (DFunLike.coe f a) "#f(#a)"
distill latex (DFunLike.coe f) "#f"
distill latex (MonoidHom.comp g f) "#g \\circ #f"
distill latex (RingHom.comp g f) "#g \\circ #f"
distill latex (LinearMap.comp g f) "#g \\circ #f"
distill latex (MonoidHom.ker f) "\\ker #f"
distill latex (RingHom.ker f) "\\ker #f"
distill latex (LinearMap.ker f) "\\ker #f"
distill latex (MonoidHom.range f) "\\operatorname{im} #f"
distill latex (LinearMap.range f) "\\operatorname{im} #f"
section
variable {G : Type*} [Group G] {R : Type*} [Semiring R] {M : Type*} [AddCommMonoid M] [Module R M]
  {A : Type*} [AddGroup A]
distill latex ((⊥ : Subgroup G)) "\\{1\\}"
distill latex ((⊤ : Subgroup G)) "#G"
distill latex ((⊥ : AddSubgroup A)) "\\{0\\}"
distill latex ((⊤ : AddSubgroup A)) "#A"
distill latex ((⊥ : Submodule R M)) "\\{0\\}"
distill latex ((⊤ : Submodule R M)) "#M"
distill latex ((⊥ : Set α)) "\\emptyset"
distill latex ((⊤ : Set α)) "#α"
distill latex (min (H : Subgroup G) K) "#H \\cap #K"
distill latex (min (U : Submodule R M) W) "#U \\cap #W"
distill latex (Subgroup.center G) "Z(#G)"
distill latex (Submodule.span R B) "\\operatorname{span}(#B)"
end
distill latex (orderOf a) "|#a|"
distill latex (ExistsUnique P) "\\exists! \\, #x, #P"
-- The least prime factor.
distill latex (Nat.minFac n) "\\operatorname{lpf}(#n)"
distill latex (Nat.Coprime a b) "\\gcd(#a, #b) = 1"
distill latex (nhds a) "\\mathcal{N}(#a)"
-- Among symbols, as in a chain of equivalences.
section
variable {X : Type*} [TopologicalSpace X] {A : Set X}
distill latex (IsOpen A) "#A \\text{ is open}"
distill latex (IsClosed A) "#A \\text{ is closed}"
distill latex (IsCompact A) "#A \\text{ is compact}"
end
distill latex (Subgroup.closure A) "\\langle #A \\rangle"
distill latex (Subgroup.zpowers a) "\\langle #a \\rangle"
section
variable {G : Type*} [Group G] {H : Subgroup G}
distill latex (Subgroup.index H) "[#G : #H]"
end
distill latex (Ideal.span A) "(#A)"
distill latex (Matrix.det A) "\\det #A"
distill latex (Matrix.trace A) "\\operatorname{tr} #A"
distill latex (Matrix.transpose A) "#A^{T}"
section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
distill latex (Module.finrank K V) "\\dim #V"
end
distill latex (HSMul.hSMul a b) "#a #b"
distill latex (Polynomial.natDegree p) "\\deg #p"
distill latex (Polynomial.eval a p) "#p(#a)"
