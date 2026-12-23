import Distill.Core.Citations
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# What a mathematician says instead of a lemma's name

The lemmas that Mathlib cites most, by `survey.py`. Those with a name of their own are in
`DistillMathlib/Names`. See `Distill.Core.Citations`.
-/

/-! ## Not worth a word -/

distill obvious one_mul mul_one zero_add add_zero zero_mul mul_zero sub_zero zero_sub neg_neg inv_inv
  one_div div_one pow_one pow_zero one_pow zero_smul one_smul smul_zero sub_self add_neg_cancel neg_add_cancel
  sub_add_cancel add_sub_cancel_right add_sub_cancel_left inv_one neg_zero one_ne_zero zero_ne_one zero_lt_one zero_le_one two_mul two_pos
  sub_eq_add_neg div_eq_mul_inv sub_ne_zero sub_eq_zero sub_nonneg sub_pos
  neg_mul mul_neg pow_two sq pow_succ pow_succ' smul_eq_mul
  MulZeroClass.mul_zero MulZeroClass.zero_mul mul_eq_mul_left_iff mul_inv_cancel inv_mul_cancel mul_inv_cancel₀ inv_mul_cancel₀
  mul_div_assoc  add_div half_pos half_lt_self add_halves
distill obvious le_rfl le_refl le_of_eq le_of_lt le_trans lt_trans lt_of_lt_of_le lt_of_le_of_lt lt_irrefl ne_of_gt ne_of_lt
  LE.le.trans LE.le.trans_lt LT.lt.trans_le LT.lt.trans LT.lt.le LT.lt.ne LT.lt.ne' LT.lt.not_ge LE.le.not_gt LE.le.trans_eq
  Eq.le Eq.ge Eq.trans_le Eq.trans_lt LE.le.lt_of_ne lt_of_le_of_ne le_of_not_gt not_le not_lt not_le_of_gt lt_of_not_ge le_of_not_ge
  le_max_left le_max_right min_le_left min_le_right lt_min max_lt ge_iff_le gt_iff_lt le_antisymm_iff
  le_imp_le_of_le_of_le lt_iff_lt_of_le_iff_le ne_comm eq_comm LT.lt.false
  Nat.cast_zero Nat.cast_one Nat.cast_add Nat.cast_mul Nat.cast_ofNat Nat.cast_succ Nat.cast_pow Nat.cast_lt Nat.cast_le Nat.cast_pos
  Nat.cast_nonneg Nat.cast_nonneg' Nat.cast_inj Int.cast_one Int.cast_zero Int.cast_add Int.cast_mul CharP.cast_eq_zero
distill obvious Subtype.property Subtype.prop Subtype.ext Subtype.ext_iff Subtype.forall Subtype.exists Subtype.coe_injective
  Subtype.val_injective Prod.forall Prod.exists Prod.ext Prod.mk.injEq SetLike.mem_coe SetLike.coe_injective SetLike.ext SetLike.coe_subset_coe
  DFunLike.ext DFunLike.coe_injective DFunLike.ext_iff Subsingleton.elim
  Function.comp_apply Function.comp_def Function.comp_assoc id_eq congr_arg congr_fun funext_iff
  Iff.not Iff.and Iff.or Iff.of_eq iff_of_eq Exists.imp Exists.choose_spec Classical.choose_spec Or.imp Or.imp_right Or.resolve_left Or.resolve_right
  Or.symm And.imp And.imp_right and_comm and_assoc and_imp or_comm forall_congr' exists_congr forall₂_congr and_congr
  not_and not_or not_exists not_not Classical.not_not Classical.not_forall not_forall forall_exists_index exists_prop forall_const
  true_and and_true iff_of_true iff_of_false imp_self not_congr not_iff_not forall_comm eq_true eq_false forall_eq
  and_iff_left and_iff_right Classical.not_imp Classical.or_iff_not_imp_left iff_self Nonempty.elim Nonempty.map
distill obvious abs_of_nonneg abs_of_pos abs_of_neg abs_of_nonpos Real.sq_sqrt Real.mul_self_sqrt Real.sqrt_sq mul_inv_eq_one
  Nat.not_even_iff_odd Int.not_even_iff_odd Nat.not_odd_iff_even Int.not_odd_iff_even dvd_refl le_of_not_gt
distill obvious iff_def iff_iff_and_or_not_and_not Decidable.iff_iff_and_or_not_and_not and_or_imp or_iff_not_imp_left EuclideanDomain.zero_mod
distill obvious Set.mem_univ Set.mem_image Set.mem_image_of_mem Set.mem_preimage Set.mem_range Set.mem_range_self Set.mem_singleton Set.mem_singleton_iff
  Set.mem_inter_iff Set.mem_union Set.mem_compl_iff Set.mem_iUnion Set.mem_iInter Set.mem_iUnion₂ Set.mem_iInter₂ Set.mem_insert_iff Set.mem_insert Set.mem_prod Set.mk_mem_prod
  Set.mem_Icc Set.mem_Ioo Set.mem_Iio Set.mem_ofPred_eq Set.left_mem_Icc Set.right_mem_Icc
  Set.inter_subset_left Set.inter_subset_right Set.subset_union_left Set.subset_union_right Set.subset_univ Set.empty_subset
  Set.Subset.rfl Set.Subset.refl Set.Subset.trans subset_rfl subset_trans Set.subset_insert Set.singleton_subset_iff Set.forall_mem_range Set.forall_mem_image
  Set.image_subset_iff Set.disjoint_left Set.eq_empty_iff_forall_notMem Set.nonempty_iff_ne_empty Set.not_nonempty_iff_eq_empty Set.Nonempty.ne_empty
  Set.eq_univ_iff_forall Set.eq_univ_of_forall Set.ext_iff Set.sdiff_eq Set.sdiff_subset Set.union_subset Set.subset_inter
  Finset.mem_range Finset.mem_univ Finset.mem_filter Finset.mem_image Finset.coe_injective Finset.coe_subset Finset.sum_congr Finset.prod_congr
  compl_compl Set.inter_univ Set.univ_inter Set.image_id Set.image_id' Set.image_univ Set.image_empty Set.image_singleton Disjoint.symm
  Filter.Tendsto.eventually Filter.mem_of_superset Filter.univ_mem Filter.univ_mem' Filter.mp_mem Filter.inter_mem Filter.Eventually.mono Filter.Eventually.of_forall Filter.Eventually.and
  continuous_id continuous_id' continuous_const tendsto_const_nhds Filter.tendsto_id Continuous.tendsto Continuous.tendsto' Continuous.continuousAt Continuous.continuousOn
  ContinuousAt.tendsto continuous_iff_continuousAt ContinuousMap.continuous isOpen_univ isClosed_univ mem_of_mem_nhds
  Metric.mem_ball Metric.mem_ball' Metric.mem_closedBall Metric.mem_closedBall' Metric.mem_sphere iff_iff_and_or_not_and_not
  MonoidHom.mem_ker LinearMap.mem_ker RingHom.mem_ker Subgroup.mem_bot Subgroup.mem_top Submodule.mem_bot
  IsCompl.symm Equiv.symm_apply_apply Equiv.apply_symm_apply Set.toFinite Finset.finite_toSet

distill obvious Trans.trans Filter.mp_mem Filter.univ_mem' not_and_or not_or not_imp neg_one_smul one_pos lt_of_le_of_ne' even_two_mul neg_sub le_of_max_le_left le_of_max_le_right abs_zero zpow_neg_one zpow_add_one zpow_zero zpow_one_add
  Right.add_pos_of_nonneg_of_pos OfNat.ofNat_ne_zero zero_pow Nat.le_succ_of_le add_le_iff_nonpos_right nonpos_iff_eq_zero Fintype.card_fin even_iff_two_dvd
  Set.diff_eq continuousOn_id continuousOn_const div_lt_iff₀ lt_div_iff₀ div_le_iff₀ le_div_iff₀ SMulCommClass.smul_comm
  congrFun' Eq.trans propext
distill obvious DecidableEq Decidable DecidablePred DecidableRel

/-! ## Order and numbers -/

distill fact le_antisymm LE.le.antisymm "two numbers that are at most each other are equal"
distill fact abs_pos "$|x| > 0$ for every $x \\neq 0$"
distill fact abs_nonneg "an absolute value is never negative"
distill fact le_abs_self "$x \\le |x|$"
distill fact neg_abs_le "$-|x| \\le x$"
distill fact abs_sub_comm "$|a - b| = |b - a|$"
distill fact abs_mul "$|a b| = |a| \\, |b|$"
distill fact abs_neg "$|-x| = |x|$"
distill fact abs_lt "$|x| < a$ means that $-a < x < a$"
distill fact abs_le "$|x| \\le a$ means that $-a \\le x \\le a$"
distill fact sq_nonneg pow_two_nonneg "squares are never negative"
distill fact mul_self_nonneg "squares are never negative"
distill fact sq_abs "$|x|^2 = x^2$"
distill fact mul_pos "a product of positive numbers is positive"
distill fact mul_nonneg "a product of numbers that are not negative is not negative"
distill fact div_pos "a quotient of positive numbers is positive"
distill fact div_nonneg "a quotient of numbers that are not negative is not negative"
distill fact add_pos "a sum of positive numbers is positive"
distill fact add_nonneg "a sum of numbers that are not negative is not negative"
distill fact pow_pos "powers of a positive number are positive"
distill fact pow_nonneg "powers of a number that is not negative are not negative"
distill fact pow_ne_zero "powers of a number other than $0$ are not $0$"
distill fact inv_pos "the inverse of a positive number is positive"
distill fact mul_ne_zero "a product is $0$ only if one of its factors is"
distill fact add_le_add "inequalities can be added"
distill fact mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right "an inequality can be multiplied by a number that is not negative"
distill fact mul_le_mul mul_le_mul' "inequalities between numbers that are not negative can be multiplied"
distill fact mul_lt_mul_of_pos_left mul_lt_mul_of_pos_right "an inequality can be multiplied by a positive number"
distill fact lt_trichotomy "of two numbers, one is less than the other or they are equal"
distill fact le_total "of two numbers, one is at most the other"
distill fact not_isMax not_isMin "there is no largest or smallest element"
distill fact exists_between "there is a number between any two others"
distill fact Real.sqrt_nonneg "a square root is never negative"
distill fact Real.exp_pos "$e^x$ is always positive"
distill fact Real.rpow_pos_of_pos "powers of a positive number are positive"
distill fact norm_nonneg "a norm is never negative"
distill fact norm_pos_iff "only $0$ has the norm $0$"
distill fact norm_zero "the norm of $0$ is $0$"
distill fact norm_smul "$\\|a x\\| = |a| \\, \\|x\\|$"
distill fact dist_nonneg "a distance is never negative"
distill fact dist_self "every point has the distance $0$ from itself"
distill fact dist_eq_norm "the distance of $x$ and $y$ is $\\|x - y\\|$"
distill fact Nat.succ_pos Nat.zero_lt_succ "$n + 1$ is positive"
distill fact Nat.pos_of_ne_zero "a natural number other than $0$ is positive"
distill fact Nat.le_of_dvd "a divisor of a positive number is at most that number"
distill fact Nat.Prime.two_le "a prime number is at least $2$"
distill fact Nat.Prime.one_lt "a prime number is greater than $1$"
distill fact Nat.Prime.pos "prime numbers are positive"
distill fact Nat.Prime.ne_zero "$0$ is not prime"
distill fact Nat.factorial_pos "factorials are positive"
distill fact Nat.minFac_dvd "the smallest prime factor of a number divides it"
distill fact Nat.minFac_prime "every natural number other than $1$ has a smallest prime factor"
distill fact Nat.even_or_odd Int.even_or_odd "every number is even or odd"
distill fact Odd.pow "powers of an odd number are odd"
distill fact Even.pow_of_ne_zero "powers of an even number are even"
distill fact Odd.mul "a product of odd numbers is odd"
distill fact Even.mul_left Even.mul_right "a multiple of an even number is even"
distill fact Even.add "a sum of even numbers is even"
distill fact Odd.add_odd "a sum of two odd numbers is even"
distill fact Nat.one_le_two_pow Nat.one_le_pow "powers of a natural number other than $0$ are at least $1$"
distill fact dvd_add "a number that divides two others divides their sum"
distill fact dvd_sub Nat.dvd_sub "a number that divides two others divides their difference"
distill fact dvd_mul_right dvd_mul_left "every number divides its multiples"
distill fact dvd_mul_of_dvd_left dvd_mul_of_dvd_right Dvd.dvd.mul_left Dvd.dvd.mul_right "a divisor of a number divides its multiples"
distill fact Nat.dvd_antisymm "two natural numbers that divide each other are equal"
distill fact Nat.Prime.dvd_of_dvd_pow "a prime that divides a power of a number divides the number"
distill fact Nat.gcd_dvd_left Nat.gcd_dvd_right "$\\gcd(a, b)$ divides $a$ and $b$"
distill fact Nat.dvd_gcd "a common divisor of two numbers divides their greatest common divisor"
distill fact Nat.find_spec "a property that some natural number has holds for a smallest one"

distill fact Int.mul_emod Nat.mul_mod "the remainder of a product depends only on the remainders of its factors"
distill fact Int.add_emod Nat.add_mod "the remainder of a sum depends only on the remainders of its terms"

distill fact Odd.add_one "the number after an odd number is even"
distill fact Even.add_one "the number after an even number is odd"
distill fact Even.sub "a difference of even numbers is even"
distill fact Even.pow_nonneg "even powers are never negative"
distill fact Nat.dvd_add_right "a number that divides a sum and one of its terms divides the other"
distill fact Nat.dvd_one "only $1$ divides $1$"
distill fact Nat.Prime.dvd_factorial "a prime $p$ divides $n!$ if and only if $p \\le n$"
distill fact Nat.even_mul_succ_self "one of two consecutive numbers is even"
distill fact Nat.prime_two "$2$ is prime"
distill fact Nat.prime_three "$3$ is prime"
distill fact Nat.prime_dvd_prime_iff_eq "a prime divides another prime only if they are equal"
distill fact Nat.factorial_succ "$(n + 1)! = (n + 1) \\, n!$"
distill fact dvd_neg "a divisor of a number divides its negative"
distill fact mul_sub sub_mul "multiplication distributes over subtraction"
distill fact abs_sub "$|a - b| \\le |a| + |b|$"
distill obvious inv_mul_cancel_left₀ mul_inv_cancel_left₀ inv_smul_smul₀ smul_inv_smul₀
distill fact mul_left_cancel₀ mul_right_cancel₀ "a factor other than $0$ can be cancelled"
distill fact add_left_cancel add_right_cancel "equal terms can be cancelled"
distill fact exists_rat_btwn "there is a rational number between any two different real numbers"
distill fact irrational_iff_ne_rational "the rational numbers are the quotients of integers"
distill fact monotone_nat_of_le_succ "a sequence is monotone if no term is larger than the next one"
distill fact StrictMono.id_le "a strictly increasing function on $\\mathbb{N}$ has a value of at least $n$ at each $n$"
distill fact Real.le_sqrt_of_sq_le Real.le_sqrt Real.le_sqrt' Real.sqrt_le_left Real.sqrt_le_iff "squaring keeps the order of numbers that are not negative"
distill fact Finset.sum_comm "the order of two finite sums can be changed"
distill fact orderOf_eq_one_iff "only $1$ has the order $1$"
distill fact orderOf_dvd_of_mem_zpowers "the order of an element of a cyclic group divides the order of a generator"
distill fact Subgroup.mem_center_iff "the elements of the center commute with every element"
distill fact Subgroup.eq_bot_iff_forall "a subgroup is trivial if $1$ is its only element"
distill fact dist_pos "different points have a positive distance"
distill fact dist_eq_zero "only equal points have the distance $0$"
distill fact dist_triangle_left dist_triangle_right "distances satisfy the triangle inequality"

/-! ## Sums -/

distill fact Finset.sum_range_succ "the last term can be taken out of the sum"
distill fact Finset.prod_range_succ "the last factor can be taken out of the product"
distill fact Finset.sum_singleton "a sum with one term is that term"
distill fact Finset.sum_add_distrib "sums can be added term by term"
distill fact Finset.mul_sum Finset.sum_mul "a factor can be taken out of a sum"
distill fact Finset.sum_le_sum "a sum with larger terms is larger"
distill fact Finset.sum_nonneg "a sum of terms that are not negative is not negative"
distill fact Finset.sum_const "a sum of equal terms is a multiple of that term"

distill fact Finset.sum_sub_distrib "sums can be subtracted term by term"
distill fact Finset.card_union_add_card_inter "$|A| + |B|$ counts the elements of $A \\cap B$ twice"
distill fact Finset.card_union_le "$|A \\cup B| \\le |A| + |B|$"
distill fact Fintype.card_le_of_injective "an injective function goes to a set with at least as many elements"

/-! ## Sets and functions -/

distill fact Set.image_mono "a larger set has a larger image"
distill fact Set.preimage_mono "a larger set has a larger preimage"
distill fact Set.image_comp "the image under $g \\circ f$ is the image under $g$ of the image under $f$"
distill fact Set.range_comp "the image of $g \\circ f$ is the image under $g$ of the image of $f$"
distill fact Set.preimage_comp "$(g \\circ f)^{-1}(A) = f^{-1}(g^{-1}(A))$"
distill fact Set.image_union "$f(A \\cup B) = f(A) \\cup f(B)$"
distill fact Set.preimage_compl "$f^{-1}(A^{c}) = f^{-1}(A)^{c}$"
distill fact Set.image_preimage_subset "$f(f^{-1}(A)) \\subseteq A$"
distill fact Set.subset_preimage_image "$A \\subseteq f^{-1}(f(A))$"
distill fact Set.preimage_image_eq "$f^{-1}(f(A)) = A$ for an injective $f$"
distill fact Set.image_preimage_eq "$f(f^{-1}(A)) = A$ for a surjective $f$"
distill fact Set.compl_subset_compl "taking complements reverses inclusions"
distill fact Set.inter_eq_left Set.inter_eq_right "$A \\cap B = A$ means that $A \\subseteq B$"
distill fact Set.union_eq_right Set.union_eq_left "$A \\cup B = B$ means that $A \\subseteq B$"
distill fact Set.disjoint_iff_inter_eq_empty "disjoint sets have an empty intersection"
distill fact Set.Finite.subset "a subset of a finite set is finite"
distill fact Set.Finite.image "the image of a finite set is finite"
distill fact Set.Finite.union "the union of two finite sets is finite"
distill fact Set.finite_singleton "a set with one element is finite"
distill fact Set.Countable.image "the image of a countable set is countable"
distill fact Set.Countable.mono "a subset of a countable set is countable"
distill fact Function.Injective.comp "a composition of injective functions is injective"
distill fact Function.Surjective.comp "a composition of surjective functions is surjective"
distill fact Function.Bijective.comp "a composition of bijective functions is bijective"
distill fact Function.Injective.of_comp "$f$ is injective if $g \\circ f$ is"
distill fact Function.Surjective.of_comp "$g$ is surjective if $g \\circ f$ is"
distill fact Function.bijective_iff_has_inverse "a function is bijective if and only if it has an inverse"
distill fact Function.LeftInverse.injective "a function with a left inverse is injective"
distill fact Function.Injective.injOn "an injective function is injective on every set"
distill fact Function.Injective.eq_iff Function.Injective.eq_iff' "an injective function takes equal values only at equal points"
distill fact Function.Bijective.injective Equiv.injective "a bijective function is injective"
distill fact Function.Bijective.surjective Equiv.surjective "a bijective function is surjective"
distill fact Equiv.bijective "a function with an inverse is bijective"
distill fact Monotone.comp "a composition of monotone functions is monotone"
distill fact StrictMono.injective "a strictly increasing function is injective"
distill fact StrictMono.monotone "a strictly increasing function is monotone"

/-! ## Lattices and bounds -/

distill fact inf_le_left inf_le_right "a meet is below both elements"
distill fact le_sup_left le_sup_right "a join is above both elements"
distill fact le_inf "the meet is the greatest lower bound"
distill fact sup_le "the join is the least upper bound"
distill fact bot_le "the least element is below every other"
distill fact le_top "the greatest element is above every other"
distill fact le_csSup le_sSup le_iSup "a supremum is an upper bound"
distill fact csSup_le sSup_le iSup_le "a supremum is at most every upper bound"
distill fact csInf_le sInf_le iInf_le "an infimum is a lower bound"
distill fact le_csInf le_sInf le_iInf "an infimum is at least every lower bound"
distill fact isLUB_csSup "a nonempty set that is bounded above has a supremum"
distill fact IsLUB.csSup_eq "the supremum is the least upper bound"

/-! ## Topology -/

distill fact IsClosed.inter "the intersection of two closed sets is closed"
distill fact IsClosed.union "the union of two closed sets is closed"
distill fact IsOpen.inter "the intersection of two open sets is open"
distill fact IsOpen.union "the union of two open sets is open"
distill fact isOpen_iUnion isOpen_biUnion isOpen_sUnion "a union of open sets is open"
distill fact isClosed_iInter isClosed_sInter "an intersection of closed sets is closed"
distill fact IsClosed.isOpen_compl isOpen_compl_iff "a set is closed if and only if its complement is open"
distill fact IsOpen.isClosed_compl isClosed_compl_iff "a set is open if and only if its complement is closed"
distill fact IsOpen.preimage "the preimage of an open set under a continuous function is open"
distill fact IsClosed.preimage "the preimage of a closed set under a continuous function is closed"
distill fact continuous_def "a function is continuous if and only if the preimage of every open set is open"
distill fact IsOpen.mem_nhds "an open set is a neighborhood of each of its points"
distill fact isOpen_iff_mem_nhds "a set is open if and only if it is a neighborhood of each of its points"
distill fact Continuous.comp Continuous.comp' ContinuousAt.comp ContinuousOn.comp "a composition of continuous functions is continuous"
distill fact Continuous.add continuous_add "a sum of continuous functions is continuous"
distill fact Continuous.mul continuous_mul "a product of continuous functions is continuous"
distill fact continuous_fst continuous_snd continuous_apply "projections are continuous"
distill fact continuous_pi Continuous.prodMk "a function to a product is continuous if its components are"
distill fact continuous_subtype_val "the inclusion of a subspace is continuous"
distill fact ContinuousOn.add "a sum of continuous functions is continuous"
distill fact ContinuousOn.sub Continuous.sub "a difference of continuous functions is continuous"
distill fact ContinuousOn.mul "a product of continuous functions is continuous"
distill fact ContinuousOn.mono "a function that is continuous on a set is continuous on every subset"
distill fact subset_closure "every set is contained in its closure"
distill fact closure_mono "a larger set has a larger closure"
distill fact closure_minimal "the closure is the smallest closed set that contains the set"
distill fact isClosed_closure "closures are closed"
distill fact IsClosed.closure_eq "a closed set is its own closure"
distill fact interior_subset "the interior of a set is contained in it"
distill fact isOpen_interior "interiors are open"
distill fact IsOpen.interior_eq "an open set is its own interior"
distill fact interior_mono "a larger set has a larger interior"
distill fact IsCompact.inter_right IsCompact.inter_left "the intersection of a compact set and a closed set is compact"
distill fact Continuous.ext_on "continuous functions to a Hausdorff space that agree on a dense set are equal"
distill fact IsCompact.isClosed "compact sets in a Hausdorff space are closed"
distill fact IsCompact.of_isClosed_subset IsClosed.isCompact "a closed subset of a compact set is compact"
distill fact IsCompact.image "the image of a compact set under a continuous function is compact"
distill fact IsCompact.union "the union of two compact sets is compact"
distill fact isCompact_singleton Set.Finite.isCompact "finite sets are compact"
distill fact isCompact_Icc "closed intervals are compact"
distill fact IsConnected.image IsPreconnected.image "the image of a connected set under a continuous function is connected"
distill fact isClosed_singleton "a set with one point is closed"
distill fact isOpen_Ioo isOpen_Iio isOpen_Ioi "open intervals are open"
distill fact isClosed_Icc isClosed_Ici isClosed_Iic "closed intervals are closed"
distill fact isClosed_le "a weak inequality between continuous functions defines a closed set"
distill fact Metric.isOpen_ball "open balls are open"
distill fact Metric.isClosed_closedBall "closed balls are closed"
distill fact Metric.isOpen_iff "a set is open if and only if it contains a ball around each of its points"
distill fact Filter.Tendsto.comp "limits can be composed"
distill fact IsClosed.mem_of_tendsto "a closed set contains the limits of its sequences"
distill fact le_of_tendsto' ge_of_tendsto' "limits preserve weak inequalities"
distill fact UniformContinuous.continuous "a uniformly continuous function is continuous"
distill fact UniformContinuous.comp "a composition of uniformly continuous functions is uniformly continuous"
distill fact LipschitzWith.continuous LipschitzWith.uniformContinuous "Lipschitz functions are uniformly continuous"
distill fact Isometry.continuous "isometries are continuous"

/-! ## Calculus -/

distill fact HasDerivAt.deriv "the derivative is unique"
distill fact DifferentiableAt.hasDerivAt "a differentiable function has a derivative"
distill fact DifferentiableAt.continuousAt Differentiable.continuous HasDerivAt.continuousAt "a differentiable function is continuous"
distill fact HasDerivAt.differentiableAt HasFDerivAt.differentiableAt "a function with a derivative is differentiable"
distill fact Summable.hasSum "a convergent series has a sum"
distill fact HasSum.tsum_eq HasSum.unique "the sum of a series is unique"
distill fact HasSum.summable "a series with a sum converges"

distill fact is_const_of_deriv_eq_zero "a function whose derivative is $0$ everywhere is constant"
distill fact deriv_sub deriv_fun_sub "derivatives can be subtracted"
distill fact deriv_add deriv_fun_add "derivatives can be added"
distill fact Differentiable.sub "a difference of differentiable functions is differentiable"
distill fact Differentiable.add "a sum of differentiable functions is differentiable"

/-! ## Algebra -/

distill fact IsUnit.mul "a product of units is a unit"
distill fact mul_inv_rev "the inverse of a product is the product of the inverses in the other order"
distill fact inv_eq_of_mul_eq_one_left inv_eq_of_mul_eq_one_right eq_inv_of_mul_eq_one_left "$a b = 1$ means that $a$ and $b$ are inverse to each other"
distill fact map_mul MonoidHom.map_mul "homomorphisms preserve products"
distill fact map_one MonoidHom.map_one "homomorphisms map $1$ to $1$"
distill fact map_inv MonoidHom.map_inv "homomorphisms preserve inverses"
distill fact map_add "homomorphisms preserve sums"
distill fact map_zero "homomorphisms map $0$ to $0$"
distill fact map_smul "linear maps preserve scalar multiples"
distill fact map_sub "homomorphisms preserve differences"
distill fact Subgroup.mul_mem MulMemClass.mul_mem Submonoid.mul_mem "subgroups are closed under products"
distill fact Subgroup.inv_mem InvMemClass.inv_mem "subgroups are closed under inverses"
distill fact Subgroup.one_mem OneMemClass.one_mem "a subgroup contains $1$"
distill fact Subgroup.subset_closure "a set is contained in the subgroup that it generates"
distill fact Subgroup.closure_le "the generated subgroup is the smallest one that contains the set"
distill fact Submodule.add_mem "subspaces are closed under sums"
distill fact Submodule.smul_mem "subspaces are closed under scalar multiples"
distill fact Submodule.zero_mem "a subspace contains $0$"
distill fact Submodule.subset_span "a set is contained in its span"
distill fact Ideal.mul_mem_left Ideal.mul_mem_right "an ideal contains the multiples of its elements"
distill fact Ideal.add_mem "an ideal contains the sums of its elements"
distill fact orderOf_dvd_of_pow_eq_one "the order of an element divides every exponent that gives $1$"
distill fact orderOf_dvd_natCard orderOf_dvd_card "the order of an element divides the order of the group"
distill fact pow_orderOf_eq_one "an element to the power of its order is $1$"
distill fact pow_add "$a^{m + n} = a^m a^n$"
distill fact pow_mul "$a^{m n} = (a^m)^n$"
distill fact mul_pow "$(a b)^n = a^n b^n$"
