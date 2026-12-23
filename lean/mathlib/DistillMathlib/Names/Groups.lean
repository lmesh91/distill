import Distill.Engine
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.ClassEquation
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Sylow

/-!
# Names for groups

Hammack, *Book of Proof*, has no groups. These are the terms of a first course, as in Dummit and
Foote, *Abstract Algebra*, chapters 1 to 5.

Membership in the kernel, the centre and so on unfolds as a definition, so a proof needs no lemma such
as `MonoidHom.mem_ker`.
-/

/-! ## Groups and their elements -/

attribute [distill_name monoid] Monoid
attribute [distill_name commutative monoid] CommMonoid
attribute [distill_name group] Group
attribute [distill_name abelian group, distill_name commutative group] CommGroup
attribute [distill_name inverse] Inv.inv
attribute [distill_name commute] Commute
attribute [distill_name order] orderOf
attribute [distill_name finite order] IsOfFinOrder
attribute [distill_name exponent] Monoid.exponent
attribute [distill_name cyclic, distill_name cyclic group] IsCyclic
attribute [distill_name simple group] IsSimpleGroup
attribute [distill_name solvable, distill_name solvable group] IsSolvable
attribute [distill_name p-group] IsPGroup

/-! ## Subgroups and quotients -/

attribute [distill_name subgroup] Subgroup
attribute [distill_name normal, distill_name normal subgroup] Subgroup.Normal
attribute [distill_name index] Subgroup.index
attribute [distill_name relative index] Subgroup.relIndex
attribute [distill_name center, distill_name centre, distill_unfold Membership.mem] Subgroup.center
attribute [distill_name centralizer, distill_unfold Membership.mem] Subgroup.centralizer
attribute [distill_name normalizer, distill_unfold Membership.mem] Subgroup.normalizer
attribute [distill_name cyclic subgroup, distill_unfold Membership.mem] Subgroup.zpowers
attribute [distill_name generated subgroup] Subgroup.closure
attribute [distill_name commutator subgroup, distill_name derived subgroup] commutator
attribute [distill_name abelianization] Abelianization
attribute [distill_name Sylow subgroup] Sylow

/-! ## Homomorphisms -/

attribute [distill_name homomorphism, distill_name group homomorphism] MonoidHom
attribute [distill_name isomorphism, distill_name group isomorphism] MulEquiv
attribute [distill_name kernel, distill_unfold Membership.mem] MonoidHom.ker
attribute [distill_name image, distill_unfold Membership.mem] MonoidHom.range
attribute [distill_name image of a subgroup, distill_unfold Membership.mem] Subgroup.map
attribute [distill_name preimage, distill_name preimage of a subgroup,
  distill_unfold Membership.mem] Subgroup.comap

/-! ## Actions -/

attribute [distill_name action, distill_name group action] MulAction
attribute [distill_name orbit, distill_unfold Membership.mem] MulAction.orbit
attribute [distill_name stabilizer, distill_unfold Membership.mem] MulAction.stabilizer
attribute [distill_name fixed points, distill_unfold Membership.mem] MulAction.fixedPoints
attribute [distill_name transitive, distill_name transitive action] MulAction.IsPretransitive
attribute [distill_name faithful, distill_name faithful action] FaithfulSMul
attribute [distill_name conjugate] IsConj
attribute [distill_name conjugacy class] conjugatesOf
attribute [distill_name conjugation] MulAut.conj

/-! ## Permutations -/

attribute [distill_name permutation] Equiv.Perm
attribute [distill_name transposition] Equiv.swap
attribute [distill_name cycle] Equiv.Perm.IsCycle
attribute [distill_name sign] Equiv.Perm.sign
attribute [distill_name disjoint permutations] Equiv.Perm.Disjoint
attribute [distill_name alternating group] alternatingGroup

/-! ## Theorems -/

attribute [distill_name associativity] mul_assoc
attribute [distill_name commutativity] mul_comm
attribute [distill_name left cancellation] mul_left_cancel
attribute [distill_name right cancellation] mul_right_cancel
attribute [distill_name Lagrange's theorem] Subgroup.card_subgroup_dvd_card
attribute [distill_name Cauchy's theorem] exists_prime_orderOf_dvd_card'
attribute [distill_name Sylow's first theorem, distill_name first Sylow theorem]
  Sylow.exists_subgroup_card_pow_prime
attribute [distill_name Sylow's second theorem, distill_name second Sylow theorem]
  Sylow.isPretransitive_of_finite
attribute [distill_name Sylow's third theorem, distill_name third Sylow theorem]
  card_sylow_modEq_one
attribute [distill_name orbit-stabilizer theorem]
  MulAction.card_orbit_mul_card_stabilizer_eq_card_group
attribute [distill_name Burnside's lemma]
  MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
attribute [distill_name class equation] Group.nat_card_center_add_sum_card_noncenter_eq_card
attribute [distill_name first isomorphism theorem] QuotientGroup.quotientKerEquivRange
attribute [distill_name second isomorphism theorem]
  QuotientGroup.quotientInfEquivProdNormalQuotient
attribute [distill_name third isomorphism theorem] QuotientGroup.quotientQuotientEquivQuotient
