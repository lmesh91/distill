import Distill.Engine
import Mathlib.Algebra.CharP.Defs
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.ZMod

/-!
# Names for rings and fields

The terms of a first course, as in Dummit and Foote, *Abstract Algebra*, chapters 7 to 9 and 13.
-/

/-! ## Kinds of rings -/

attribute [distill_name semiring] Semiring
attribute [distill_name ring] Ring
attribute [distill_name commutative ring] CommRing
attribute [distill_name integral domain] IsDomain
attribute [distill_name division ring] DivisionRing
attribute [distill_name field] Field
attribute [distill_name principal ideal ring] IsPrincipalIdealRing
attribute [distill_name unique factorization domain] UniqueFactorizationMonoid
attribute [distill_name Euclidean domain] EuclideanDomain
attribute [distill_name Noetherian ring] IsNoetherianRing
attribute [distill_name characteristic] ringChar

/-! ## Elements -/

attribute [distill_name unit] IsUnit
attribute [distill_name nilpotent] IsNilpotent
attribute [distill_name idempotent] IsIdempotentElem
attribute [distill_name associated] Associated

/-! ## Subrings, ideals and quotients -/

attribute [distill_name subring] Subring
attribute [distill_name ideal] Ideal
distill noun Ideal "ideal of {1}"
attribute [distill_name generated ideal] Ideal.span
attribute [distill_name prime ideal] Ideal.IsPrime
attribute [distill_name maximal ideal] Ideal.IsMaximal
attribute [distill_name principal, distill_name principal ideal] Submodule.IsPrincipal
attribute [distill_name radical] Ideal.radical

/-! ## Homomorphisms and polynomials -/

distill noun RingHom "ring homomorphism from {1} to {2}"
distill noun RingEquiv "ring isomorphism from {1} to {2}"
attribute [distill_name kernel] RingHom.ker
attribute [distill_name polynomial] Polynomial
attribute [distill_name degree] Polynomial.natDegree
attribute [distill_name leading coefficient] Polynomial.leadingCoeff
attribute [distill_name monic] Polynomial.Monic
attribute [distill_name root] Polynomial.IsRoot

/-! ## Theorems -/

attribute [distill_name left distributivity] mul_add
attribute [distill_name right distributivity] add_mul
attribute [distill_name zero product property] mul_eq_zero
attribute [distill_name first isomorphism theorem] RingHom.quotientKerEquivOfSurjective
attribute [distill_name Chinese remainder theorem] Ideal.quotientInfRingEquivPiQuotient
attribute [distill_name existence of maximal ideals] Ideal.exists_le_maximal
attribute [distill_name Hilbert's basis theorem] Polynomial.isNoetherianRing
attribute [distill_name factor theorem] Polynomial.dvd_iff_isRoot
attribute [distill_name Eisenstein's criterion] Polynomial.IsEisensteinAt.irreducible
