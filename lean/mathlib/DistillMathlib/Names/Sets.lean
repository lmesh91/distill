import Distill.Engine
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Card

/-!
# Names for sets

Hammack, *Book of Proof*, chapters 1 and 8.
-/

attribute [distill_name set] Set
distill noun Set "set of {1}"

/-! ## Definitions -/

attribute [distill_name subset, distill_unfold HasSubset.Subset LE.le] Set.Subset
attribute [distill_name union, distill_unfold Union.union Max.max Membership.mem] Set.union
attribute [distill_name intersection, distill_unfold Inter.inter Min.min Membership.mem] Set.inter
attribute [distill_name set difference, distill_name difference,
  distill_unfold SDiff.sdiff Membership.mem] Set.diff
attribute [distill_name complement, distill_unfold Compl.compl Membership.mem] Set.compl
attribute [distill_latex "#1^{c}"] Compl.compl
attribute [distill_name power set, distill_unfold Membership.mem,
  distill_latex "\\mathcal{P}(#1)"] Set.powerset
attribute [distill_name singleton, distill_unfold Singleton.singleton Membership.mem] Set.singleton
attribute [distill_name universal set, distill_unfold Membership.mem] Set.univ
attribute [distill_name nonempty] Set.Nonempty
attribute [distill_name disjoint] Disjoint
attribute [distill_name indexed union, distill_latex "\\bigcup #1"] Set.iUnion
attribute [distill_name indexed intersection, distill_latex "\\bigcap #1"] Set.iInter
attribute [distill_name product, distill_unfold SProd.sprod Membership.mem] Set.prod
attribute [distill_name finite] Set.Finite
attribute [distill_name infinite] Set.Infinite
attribute [distill_name countable] Set.Countable

/-! ## Theorems -/

-- Both inclusions, which is how the equality of sets is proved on paper.
attribute [distill_name extensionality, distill_name set extensionality, distill_ext]
  Set.Subset.antisymm
attribute [distill_name transitivity of inclusion] Set.Subset.trans
attribute [distill_name reflexivity of inclusion] Set.Subset.refl
attribute [distill_name commutativity of union] Set.union_comm
attribute [distill_name commutativity of intersection] Set.inter_comm
attribute [distill_name associativity of union] Set.union_assoc
attribute [distill_name associativity of intersection] Set.inter_assoc
-- One law can have several names in Mathlib. The first is the one to cite.
attribute [distill_name distributivity of intersection over union] Set.inter_union_distrib_left
attribute [distill_name distributivity of union over intersection] Set.union_inter_distrib_left
attribute [distill_name De Morgan's law for unions] Set.compl_union
attribute [distill_name De Morgan's law for intersections] Set.compl_inter
