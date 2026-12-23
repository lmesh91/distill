import Distill.Engine
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Names for sequences, series and limits

Hammack, *Book of Proof*, chapter 13.

"`a` converges to `L`" is `Filter.Tendsto a Filter.atTop (nhds L)` in Mathlib, and the limit of a
function at a point is the same with `nhds c` instead of `atTop`. A name is for one constant, so it
can say "by the definition of limit", but it cannot turn all three into "`a` converges to `L`".
The definition of `Filter.Tendsto` is about filters. The ones with epsilon are theorems.
-/

/-! ## Definitions -/

attribute [distill_name real number] Real
attribute [distill_name absolute value, distill_latex "|#1|"] abs
attribute [distill_name limit] Filter.Tendsto
attribute [distill_name summable] Summable
attribute [distill_name sum of a series] HasSum
attribute [distill_name infinite sum] tsum

/-! ## Limits -/

attribute [distill_name epsilon-N definition of convergence] Metric.tendsto_atTop
attribute [distill_name epsilon-delta definition of a limit] Metric.tendsto_nhds_nhds
attribute [distill_name epsilon-N definition of a Cauchy sequence] Metric.cauchySeq_iff
attribute [distill_name uniqueness of limits] tendsto_nhds_unique
attribute [distill_name sum rule for limits] Filter.Tendsto.add
attribute [distill_name difference rule for limits] Filter.Tendsto.sub
attribute [distill_name product rule for limits] Filter.Tendsto.mul
attribute [distill_name constant multiple rule for limits] Filter.Tendsto.const_mul
attribute [distill_name quotient rule for limits] Filter.Tendsto.div
attribute [distill_name squeeze theorem] tendsto_of_tendsto_of_tendsto_of_le_of_le
attribute [distill_name monotone convergence theorem] tendsto_atTop_ciSup
attribute [distill_name completeness] cauchySeq_tendsto_of_complete

/-! ## Real numbers -/

attribute [distill_name triangle inequality] abs_add_le abs_sub_le
attribute [distill_name reverse triangle inequality] abs_abs_sub_abs_le_abs_sub
attribute [distill_name Archimedean property] exists_nat_gt

/-! ## Series -/

attribute [distill_name geometric series] hasSum_geometric_of_lt_one
attribute [distill_name divergence test] Summable.tendsto_atTop_zero
attribute [distill_name comparison test] Summable.of_nonneg_of_le
attribute [distill_name ratio test] summable_of_ratio_test_tendsto_lt_one
attribute [distill_name alternating series test] Antitone.tendsto_alternating_series_of_tendsto_zero
attribute [distill_name divergence of the harmonic series] Real.not_summable_one_div_natCast
