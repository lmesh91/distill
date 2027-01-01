import Distill.Engine
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.UrysohnsLemma

/-!
# Names for topology and metric spaces
-/

/-! ## Topological spaces -/

attribute [distill_name topological space, distill_name topology] TopologicalSpace
attribute [distill_name open, distill_name open set] IsOpen
attribute [distill_name closed, distill_name closed set] IsClosed
attribute [distill_name neighborhood filter] nhds
attribute [distill_name interior] interior
attribute [distill_name closure] closure
attribute [distill_name boundary] frontier
attribute [distill_name dense] Dense
attribute [distill_name continuous, distill_name continuity] Continuous
attribute [distill_name continuity at a point, distill_name continuous at a point] ContinuousAt
attribute [distill_name continuity on a set, distill_name continuous on a set] ContinuousOn
distill noun Homeomorph "homeomorphism from {1} to {2}"
attribute [distill_name Hausdorff, distill_name Hausdorff space] T2Space
attribute [distill_name compact] IsCompact
attribute [distill_name compact space] CompactSpace
attribute [distill_name connected] IsConnected
attribute [distill_name connected space] ConnectedSpace
attribute [distill_name path connected] IsPathConnected
attribute [distill_name path connected space] PathConnectedSpace

/-! ## Metric spaces -/

attribute [distill_name metric space] MetricSpace
attribute [distill_name distance, distill_latex "d(#1, #2)"] dist
attribute [distill_name open ball, distill_name ball, distill_latex "B(#1, #2)"] Metric.ball
attribute [distill_name closed ball, distill_latex "\\overline{B}(#1, #2)"] Metric.closedBall
attribute [distill_name sphere, distill_latex "S(#1, #2)"] Metric.sphere
attribute [distill_name bounded] Bornology.IsBounded
attribute [distill_name Cauchy sequence, distill_name Cauchy] CauchySeq
attribute [distill_name complete] IsComplete
attribute [distill_name complete space] CompleteSpace
attribute [distill_name uniformly continuous, distill_name uniform continuity] UniformContinuous
attribute [distill_name uniform continuity on a set] UniformContinuousOn
attribute [distill_name Lipschitz, distill_name Lipschitz continuous] LipschitzWith
attribute [distill_name contraction] ContractingWith
attribute [distill_name isometry] Isometry

/-! ## Theorems -/

attribute [distill_name triangle inequality] dist_triangle
attribute [distill_name symmetry of the distance] dist_comm
attribute [distill_name epsilon-delta definition of continuity] Metric.continuous_iff
attribute [distill_name Heine-Borel theorem] Metric.isCompact_iff_isClosed_bounded
attribute [distill_name Heine-Cantor theorem] CompactSpace.uniformContinuous_of_continuous
attribute [distill_name Heine-Cantor theorem on a compact set]
  IsCompact.uniformContinuousOn_of_continuous
-- Mathlib has the two halves of this theorem separately.
attribute [distill_name extreme value theorem] IsCompact.exists_isMaxOn
attribute [distill_name extreme value theorem for minima] IsCompact.exists_isMinOn
attribute [distill_name intermediate value theorem] intermediate_value_Icc intermediate_value_Icc' intermediate_value_uIcc
attribute [distill_name Bolzano-Weierstrass theorem] tendsto_subseq_of_bounded
attribute [distill_name Banach fixed point theorem, distill_name contraction mapping theorem]
  ContractingWith.exists_fixedPoint
attribute [distill_name Baire category theorem] dense_iInter_of_isOpen
attribute [distill_name Urysohn's lemma] exists_continuous_zero_one_of_isClosed
