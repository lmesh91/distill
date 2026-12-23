import DistillMathlib.Names.Calculus
import DistillMathlib.Names.Functions
import DistillMathlib.Names.Groups
import DistillMathlib.Names.NumberTheory
import DistillMathlib.Names.Orders
import DistillMathlib.Names.Sequences
import DistillMathlib.Names.Sets
import DistillMathlib.Names.Topology
import DistillMathlib.Names.LinearAlgebra
import DistillMathlib.Names.Rings
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.VertexColoring
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.Divisors

/-!
# Adjectives and verbs of undergraduate mathematics

`DistillMathlib/Names` says what definitions are called. This says how they are used in a sentence:
"n is even", "f is continuous on [0, 1]", "A and B are disjoint". See `Distill.Core.Concepts`.
-/

namespace DistillMathlib

/-! ## Numbers -/

distill adjective Even "even"
distill adjective Odd "odd"
distill adjective Nat.Prime "prime"
distill adjective Prime "prime"
distill adjective Irrational "irrational"
distill adjective "rational" (x : ℝ) := ¬ Irrational x
distill adjective "rational" (x : ℝ) := x ∈ Set.range (Rat.cast : ℚ → ℝ)
distill adjective Squarefree "squarefree"
distill noun IsSquare "perfect square"
distill phrase IsCoprime "{1} and {2} are coprime"
distill phrase "{a} is congruent to {b} modulo {n}" (n a b : ℤ) := a ≡ b [ZMOD n]
distill phrase "{a} is congruent to {b} modulo {n}" (n a b : ℕ) := a ≡ b [MOD n]
distill adjective "composite" (n : ℕ) := 2 ≤ n ∧ ¬ n.Prime
distill noun Nat.Perfect "perfect number"
distill noun IsLeast "least element of {1}"
distill noun IsGreatest "greatest element of {1}"
distill adjective Transcendental "transcendental over {1}"
distill adjective IsAlgebraic "algebraic over {1}"
distill adjective IsIntegral "integral over {1}"
distill operation "factorial of {n}" (n : ℕ) := n.factorial
distill operation "absolute value of {x}" (x : ℝ) := |x|
distill operation "square root of {x}" (x : ℝ) := √x

/-! ## Sets and functions -/

distill adjective Set.Nonempty "nonempty"
distill adjective Set.Finite "finite"
distill adjective Set.Infinite "infinite"
distill adjective Set.Countable "countable"
distill phrase Disjoint "{1} and {2} are disjoint"
distill adjective Function.Bijective "bijective"
distill adjective Set.Subsingleton "a set with at most one element"
distill adjective Set.Nontrivial "a set with more than one element"
distill adjective Set.InjOn "injective on {2}"
distill phrase Set.MapsTo "{1} maps {2} to {3}"
distill phrase Set.SurjOn "{1} maps {2} onto {3}"
distill phrase Set.BijOn "{1} is a bijection from {2} to {3}"
distill phrase Set.EqOn "{1} and {2} agree on {3}"
distill noun Function.LeftInverse "left inverse of {2}"
distill noun Function.RightInverse "right inverse of {2}"
distill adjective Function.Involutive "its own inverse"
distill noun Function.IsFixedPt "function with the fixed point {2}"
distill noun Function.Periodic "function with the period {2}"
distill adjective Function.Even "even"
distill adjective Function.Odd "odd"
distill noun Equiv "bijection from {1} to {2}"
distill noun Function.Embedding "injection from {1} to {2}"
distill noun Finset "finite set of {1}"
distill noun Multiset "multiset of {1}"
distill noun Fintype "finite type"
distill noun Finite "finite type"
distill noun Infinite "infinite type"
distill noun Countable "countable type"
distill noun Finset.Nonempty "nonempty finite set"
distill operation "number of elements of {A}" (A : Finset α) := A.card
distill operation "complement of {A}" (A : Set α) := Aᶜ
distill operation "power set of {A}" (A : Set α) := 𝒫 A

/-! ## Orders -/

distill adjective Monotone "monotone"
distill adjective Antitone "antitone"
distill adjective StrictMono "strictly increasing"
distill adjective StrictAnti "strictly decreasing"
-- A function is bounded if its values are.
distill adjective "bounded above" [LE β] (f : α → β) := BddAbove (Set.range f)
distill adjective "bounded below" [LE β] (f : α → β) := BddBelow (Set.range f)
distill adjective BddAbove "bounded above"
distill adjective BddBelow "bounded below"
distill phrase "{a} is at most every upper bound of {A}" [LE α] (a : α) (A : Set α) := a ∈ lowerBounds (upperBounds A)
distill phrase "{a} is at least every lower bound of {A}" [LE α] (a : α) (A : Set α) := a ∈ upperBounds (lowerBounds A)
distill noun "upper bound of {A}" [LE α] (A : Set α) (b : α) := b ∈ upperBounds A
distill noun "lower bound of {A}" [LE α] (A : Set α) (b : α) := b ∈ lowerBounds A
distill phrase IsLUB "{2} is the least upper bound of {1}"
distill phrase IsGLB "{2} is the greatest lower bound of {1}"
distill adjective Bornology.IsBounded "bounded"
distill adjective MonotoneOn "monotone on {2}"
distill adjective AntitoneOn "antitone on {2}"
distill adjective StrictMonoOn "strictly increasing on {2}"
distill adjective StrictAntiOn "strictly decreasing on {2}"
distill adjective Maximal "maximal with the property {1}"
distill adjective Minimal "minimal with the property {1}"
distill noun IsMax "maximal element"
distill noun IsMin "minimal element"
distill noun IsChain "chain for {1}"
distill noun OrderIso "order isomorphism from {1} to {2}"
distill noun OrderHom "monotone function from {1} to {2}"
distill adjective "convex" (s : Set ℝ) := Convex ℝ s
distill adjective "convex on {s}" (s : Set ℝ) (f : ℝ → ℝ) := ConvexOn ℝ s f
distill adjective "concave on {s}" (s : Set ℝ) (f : ℝ → ℝ) := ConcaveOn ℝ s f
distill adjective "strictly convex on {s}" (s : Set ℝ) (f : ℝ → ℝ) := StrictConvexOn ℝ s f

/-! ## Topology -/

distill adjective IsOpen "open"
distill adjective IsClosed "closed"
distill adjective IsCompact "compact"
distill adjective IsConnected "connected"
distill adjective Dense "dense"
distill adjective Continuous "continuous"
distill adjective ContinuousAt "continuous at {2}"
distill adjective ContinuousOn "continuous on {2}"
distill noun "neighborhood of {x}" [TopologicalSpace X] (x : X) (U : Set X) := U ∈ nhds x
distill adjective IsPreconnected "preconnected"
distill adjective IsPathConnected "path connected"
distill adjective IsClopen "open and closed"
distill adjective IsSeqCompact "sequentially compact"
distill adjective IsComplete "complete"
distill adjective TotallyBounded "totally bounded"
distill adjective IsOpenMap "an open map"
distill adjective IsClosedMap "a closed map"
distill noun Topology.IsEmbedding "embedding"
distill noun Topology.IsQuotientMap "quotient map"
distill noun IsHomeomorph "homeomorphism"
distill adjective UniformContinuous "uniformly continuous"
distill adjective UniformContinuousOn "uniformly continuous on {2}"
distill adjective LipschitzWith "Lipschitz with constant {1}"
distill noun ContractingWith "contraction with factor {1}"
distill noun Isometry "isometry"
distill noun T2Space "Hausdorff space"
distill noun CompactSpace "compact space"
distill noun ConnectedSpace "connected space"
distill noun ContinuousMap "continuous function from {1} to {2}"
distill noun ClusterPt "cluster point of {2}"

/-! ## Analysis -/

distill adjective "differentiable" (f : ℝ → ℝ) := Differentiable ℝ f
distill adjective Differentiable "differentiable over {1}"
distill noun CauchySeq "Cauchy sequence"
distill adjective "summable" [AddCommMonoid α] [TopologicalSpace α] (f : β → α) := Summable f
distill phrase "{a} converges to {L}" (a : ℕ → ℝ) (L : ℝ) := Filter.Tendsto a Filter.atTop (nhds L)
distill phrase "{a} tends to infinity" (a : ℕ → ℝ) := Filter.Tendsto a Filter.atTop Filter.atTop
distill adjective "differentiable at {x}" (x : ℝ) (f : ℝ → ℝ) := DifferentiableAt ℝ f x
distill adjective "differentiable on {s}" (s : Set ℝ) (f : ℝ → ℝ) := DifferentiableOn ℝ f s
distill phrase "{f} has the derivative {d} at {x}" (f : ℝ → ℝ) (d x : ℝ) := HasDerivAt f d x
distill phrase "{f} has a local maximum at {x}" (f : ℝ → ℝ) (x : ℝ) := IsLocalMax f x
distill phrase "{f} has a local minimum at {x}" (f : ℝ → ℝ) (x : ℝ) := IsLocalMin f x
distill phrase IsMaxOn "{1} has its maximum on {2} at {3}"
distill phrase IsMinOn "{1} has its minimum on {2} at {3}"
distill phrase "{f} is integrable from {a} to {b}" (f : ℝ → ℝ) (a b : ℝ) := IntervalIntegrable f MeasureTheory.volume a b
distill adjective Measurable "measurable"
distill adjective MeasurableSet "measurable"
distill operation "derivative of {f} at {x}" (f : ℝ → ℝ) (x : ℝ) := deriv f x
distill operation "closure of {A}" [TopologicalSpace X] (A : Set X) := closure A
distill operation "interior of {A}" [TopologicalSpace X] (A : Set X) := interior A

/-! ## Algebra -/

distill adjective Subgroup.Normal "normal"
distill noun IsUnit "unit"
distill adjective IsNilpotent "nilpotent"
distill phrase Commute "{1} and {2} commute"
distill phrase IsConj "{1} and {2} are conjugate"
distill adjective IsIdempotentElem "idempotent"
distill adjective "of finite order" [Monoid G] (g : G) := IsOfFinOrder g
distill noun IsCyclic "cyclic group"
distill noun IsSimpleGroup "simple group"
distill noun IsDomain "integral domain"
distill noun IsPrincipalIdealRing "principal ideal ring"
distill adjective Ideal.IsPrime "prime"
distill adjective Ideal.IsMaximal "maximal"
distill adjective Irreducible "irreducible"
distill phrase Associated "{1} and {2} are associated"
distill adjective IsRegular "not a zero divisor"
distill noun Polynomial "polynomial over {1}"
distill adjective Polynomial.Monic "monic"
distill noun "root of {p}" [CommRing R] (p : Polynomial R) (a : R) := p.IsRoot a
distill noun MulAut "automorphism of {1}"
distill noun Subring "subring of {1}"
distill noun Subfield "subfield of {1}"
distill noun AddSubgroup "additive subgroup of {1}"
distill noun AddMonoidHom "additive homomorphism from {1} to {2}"
distill noun Equiv.Perm "permutation of {1}"
distill operation "order of {g}" [Monoid G] (g : G) := orderOf g
distill operation "center of {G}" (G : Type u) [Group G] := Subgroup.center G
distill operation "kernel of {f}" [Group G] [Group H] (f : G →* H) := f.ker
distill operation "subgroup generated by {S}" [Group G] (S : Set G) := Subgroup.closure S

/-! ## Linear algebra -/

distill noun Submodule "submodule of {2}"
distill noun Module.Basis "basis of {3} over {2}"
distill noun Module.Finite "finitely generated module over {1}"
distill phrase "{x} is an eigenvector of {f} for {a}" [Field K] [AddCommGroup V] [Module K V] (f : Module.End K V) (a : K) (x : V) := f.HasEigenvector a x
distill adjective "linearly independent over {K}" (K : Type u) [Field K] [AddCommGroup V] [Module K V] (v : ι → V) := LinearIndependent K v
distill noun "eigenvalue of {f}" [Field K] [AddCommGroup V] [Module K V] (f : Module.End K V) (a : K) := f.HasEigenvalue a
distill adjective Matrix.IsSymm "symmetric"
distill adjective Matrix.IsDiag "diagonal"
distill noun "square matrix of size {n} over {R}" (n : ℕ) (R : Type u) := Matrix (Fin n) (Fin n) R
distill operation "determinant of {A}" [CommRing R] (A : Matrix (Fin n) (Fin n) R) := A.det
distill operation "rank of {f}" [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) := Module.finrank K (LinearMap.range f)
distill operation "span of {S} over {K}" (K : Type u) [Field K] [AddCommGroup V] [Module K V] (S : Set V) := Submodule.span K S
distill operation "dimension of {V} over {K}" (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V] := Module.finrank K V

/-! ## Combinatorics -/

distill noun SimpleGraph "graph on {1}"
distill phrase SimpleGraph.Adj "{2} and {3} are adjacent in {1}"
distill adjective SimpleGraph.Connected "connected"
distill adjective SimpleGraph.IsAcyclic "acyclic"
distill noun SimpleGraph.IsTree "tree"
distill adjective SimpleGraph.Colorable "colorable with {2} colors"
distill noun SimpleGraph.IsClique "clique of {1}"

end DistillMathlib
