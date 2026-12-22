import Distill.Engine
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Names for calculus

`HasDerivAt f L x` says that `L` is the derivative of `f` at `x`, and `deriv f` is the function `f'`,
which is 0 where `f` has no derivative.
-/

/-! ## Definitions -/

attribute [distill_name derivative at a point] HasDerivAt
attribute [distill_name derivative] deriv
attribute [distill_name differentiability at a point, distill_name differentiable at a point]
  DifferentiableAt
attribute [distill_name differentiability on a set, distill_name differentiable on a set]
  DifferentiableOn
attribute [distill_name differentiable] Differentiable
attribute [distill_name convex set] Convex
attribute [distill_name convex function] ConvexOn
attribute [distill_name concave function] ConcaveOn
attribute [distill_name strictly convex function] StrictConvexOn
attribute [distill_name local maximum] IsLocalMax
attribute [distill_name local minimum] IsLocalMin
attribute [distill_name integral] intervalIntegral
attribute [distill_name integrable] IntervalIntegrable

/-! ## Rules for derivatives

Mathlib has them for `HasDerivAt` and for `deriv`. Two theorems in a file cannot share a name, so
the ones for `HasDerivAt`, which say more, have it. -/

attribute [distill_name chain rule] HasDerivAt.comp
attribute [distill_name sum rule] HasDerivAt.add
attribute [distill_name difference rule] HasDerivAt.sub
attribute [distill_name product rule] HasDerivAt.mul
attribute [distill_name quotient rule] HasDerivAt.div
attribute [distill_name power rule] hasDerivAt_pow

/-! ## Theorems -/

attribute [distill_name Fermat's theorem] IsLocalExtr.deriv_eq_zero
attribute [distill_name Rolle's theorem] exists_deriv_eq_zero
attribute [distill_name mean value theorem] exists_deriv_eq_slope
attribute [distill_name Cauchy's mean value theorem] exists_ratio_deriv_eq_ratio_slope
attribute [distill_name Darboux's theorem] exists_hasDerivWithinAt_eq_of_gt_of_lt
attribute [distill_name L'Hôpital's rule] deriv.lhopital_zero_nhds
attribute [distill_name Taylor's theorem] taylor_mean_remainder_lagrange
attribute [distill_name Jensen's inequality] ConvexOn.map_sum_le

/-! ## Integrals -/

-- The two parts of the theorem. Books do not agree on which is the first.
attribute [distill_name fundamental theorem of calculus]
  intervalIntegral.integral_eq_sub_of_hasDerivAt
attribute [distill_name fundamental theorem of calculus for the derivative of an integral]
  intervalIntegral.integral_hasDerivAt_right
attribute [distill_name integration by parts] intervalIntegral.integral_mul_deriv_eq_deriv_mul
attribute [distill_name integration by substitution] intervalIntegral.integral_comp_mul_deriv
