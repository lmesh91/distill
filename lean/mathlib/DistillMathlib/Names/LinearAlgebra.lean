import Distill.Engine
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Names for linear algebra

The terms of a first course, as in Axler, *Linear Algebra Done Right*. Mathlib's notions are for
modules over a ring, and a vector space is a module over a field.
-/

/-! ## Spaces and subspaces -/

-- The first that fits is said, so what is about a field comes first.
distill noun "vector space over {K}" (K : Type u) [Field K] (V : Type v) [AddCommGroup V] := Module K V
distill noun Module "module over {1}"
distill noun "subspace of {V}" (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V] := Submodule K V
attribute [distill_name subspace, distill_name submodule] Submodule
attribute [distill_name span] Submodule.span
attribute [distill_name linearly independent, distill_name linear independence] LinearIndependent
attribute [distill_name basis] Module.Basis
attribute [distill_name dimension, distill_latex "\\dim #1"] Module.finrank
attribute [distill_name finite-dimensional] FiniteDimensional
attribute [distill_name complementary] IsCompl

/-! ## Linear maps -/

distill noun LinearMap "linear map from {2} to {3}"
attribute [distill_name linear map] LinearMap
attribute [distill_name linear isomorphism] LinearEquiv
attribute [distill_name kernel, distill_name null space, distill_unfold Membership.mem]
  LinearMap.ker
attribute [distill_name image, distill_unfold Membership.mem] LinearMap.range
attribute [distill_name eigenvalue] Module.End.HasEigenvalue
attribute [distill_name eigenvector] Module.End.HasEigenvector
attribute [distill_name eigenspace] Module.End.eigenspace

/-! ## Matrices -/

attribute [distill_name matrix] Matrix
attribute [distill_name transpose, distill_latex "#1^{T}"] Matrix.transpose
attribute [distill_name determinant, distill_latex "\\det #1"] Matrix.det
attribute [distill_name trace, distill_latex "\\operatorname{tr} #1"] Matrix.trace
attribute [distill_name characteristic polynomial] Matrix.charpoly
attribute [distill_name symmetric matrix] Matrix.IsSymm
attribute [distill_name rank] Matrix.rank

/-! ## Inner products -/

attribute [distill_name inner product] Inner.inner
attribute [distill_name norm] Norm.norm
attribute [distill_name orthonormal] Orthonormal

/-! ## Theorems -/

attribute [distill_name additivity] map_add
attribute [distill_name rank-nullity theorem] LinearMap.finrank_range_add_finrank_ker
attribute [distill_name dimension formula] Submodule.finrank_sup_add_finrank_inf_eq
attribute [distill_name multiplicativity of the determinant] Matrix.det_mul
attribute [distill_name Cayley-Hamilton theorem] Matrix.aeval_self_charpoly
attribute [distill_name linear independence of eigenvectors] Module.End.eigenvectors_linearIndependent
attribute [distill_name Cauchy-Schwarz inequality] norm_inner_le_norm
attribute [distill_name triangle inequality] norm_add_le
