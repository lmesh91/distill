import Distill.Engine
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Setoid.Partition
import Mathlib.Order.WellFounded
import Mathlib.Order.Zorn

/-!
# Names for relations and orders

Hammack, *Book of Proof*, chapter 11, and a first course on ordered sets.
-/

/-! ## Relations -/

attribute [distill_name reflexive] Std.Refl
attribute [distill_name symmetric] Std.Symm
attribute [distill_name transitive] IsTrans
attribute [distill_name antisymmetric] Std.Antisymm
attribute [distill_name irreflexive] Std.Irrefl
attribute [distill_name equivalence relation] Equivalence
attribute [distill_name equivalence class] Quotient.mk
attribute [distill_name partition] Setoid.IsPartition

/-! ## Kinds of orders. Mathlib has the order of a type, and the property of being such a relation. -/

attribute [distill_name preordered set, distill_name preorder] Preorder
attribute [distill_name partially ordered set, distill_name partial order] PartialOrder
attribute [distill_name linearly ordered set, distill_name linear order, distill_name total order] LinearOrder
attribute [distill_name preorder relation] IsPreorder
attribute [distill_name partial order relation] IsPartialOrder
attribute [distill_name linear order relation, distill_name total order relation] IsLinearOrder
attribute [distill_name well-founded] WellFounded
attribute [distill_name well-order] IsWellOrder
attribute [distill_name chain] IsChain
attribute [distill_name antichain] IsAntichain

/-! ## Bounds -/

attribute [distill_name upper bound, distill_unfold Membership.mem] upperBounds
attribute [distill_name lower bound, distill_unfold Membership.mem] lowerBounds
attribute [distill_name bounded above] BddAbove
attribute [distill_name bounded below] BddBelow
attribute [distill_name greatest element, distill_name maximum] IsGreatest
attribute [distill_name least element, distill_name minimum] IsLeast
attribute [distill_name least upper bound, distill_name supremum] IsLUB
attribute [distill_name greatest lower bound, distill_name infimum] IsGLB
attribute [distill_name maximal element] IsMax Maximal
attribute [distill_name minimal element] IsMin Minimal
attribute [distill_name supremum, distill_latex "\\sup #1"] SupSet.sSup
attribute [distill_name infimum, distill_latex "\\inf #1"] InfSet.sInf

/-! ## Lattices -/

attribute [distill_name lattice] Lattice
attribute [distill_name complete lattice] CompleteLattice
attribute [distill_name join, distill_unfold Max.max] SemilatticeSup.sup
attribute [distill_name meet, distill_unfold Min.min] SemilatticeInf.inf

/-! ## Maps between ordered sets -/

attribute [distill_name monotone, distill_name order-preserving] Monotone
attribute [distill_name antitone, distill_name order-reversing] Antitone
attribute [distill_name strictly increasing] StrictMono
attribute [distill_name strictly decreasing] StrictAnti

/-! ## Theorems -/

attribute [distill_name reflexivity] Equivalence.refl
attribute [distill_name symmetry] Equivalence.symm
attribute [distill_name transitivity] Equivalence.trans
attribute [distill_name reflexivity of the order] le_refl
attribute [distill_name transitivity of the order] le_trans
attribute [distill_name antisymmetry] le_antisymm
attribute [distill_name uniqueness of the least element] IsLeast.unique
attribute [distill_name uniqueness of the greatest element] IsGreatest.unique
attribute [distill_name uniqueness of the supremum] IsLUB.unique
attribute [distill_name uniqueness of the infimum] IsGLB.unique
attribute [distill_name well-founded induction] WellFounded.induction
attribute [distill_name Zorn's lemma] zorn_le
