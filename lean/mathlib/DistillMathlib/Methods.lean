import Distill.Library.Base
import Mathlib.Tactic

/-!
# Methods that Mathlib brings

Tactics that prove routine facts, and what a proof on paper calls them. `Distill.Core.Methods`
explains the options. A method without `for` has to be named: it can prove more than a reader would
take as routine.
-/

-- Where a proof has several tactics in one step, only the theorem that it starts with tells which it was.
proof_method (cite_only) (explains := Mathlib.Tactic.Linarith.lt_irrefl)
  "linear arithmetic" := linarith | linarith [facts]
proof_method (cite_only) "nonlinear arithmetic" := nlinarith | nlinarith [facts]
-- `gcongr` and others call it for their side conditions, so the lemmas that it starts with count too.
proof_method (cite_only) (explains := Mathlib.Meta.Positivity.abs_pos_of_ne_zero
    Mathlib.Meta.Positivity.pos_of_isNat Mathlib.Meta.Positivity.nonneg_of_isNat
    Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos Mathlib.Meta.Positivity.pos_of_isNNRat Mathlib.Meta.Positivity.nonneg_of_isNNRat)
  "positivity" := positivity
/-- Multiplying out and collecting terms, in whatever structure there is. `linear_combination` also says
which multiples of the facts to add, and that is a detail of the calculation. -/
proof_method (cite_only) (explains := Mathlib.Tactic.RingNF.ringNF
    Mathlib.Tactic.LinearCombination.linearCombination Mathlib.Tactic.LinearCombination.eq_of_eq
    Mathlib.Tactic.LinearCombination.le_of_le Mathlib.Tactic.Ring.of_eq
    Mathlib.Tactic.Module.NF.eq_of_eval_eq_eval)
  "algebra" := ring | noncomm_ring | abel | module | field
proof_method (cite_only) "comparing coefficients" := match_scalars
proof_method (cite_only) "clearing denominators" := field_simp
proof_method (cite_only) "numerical computation" := norm_num | norm_num [facts] | norm_num at facts
/-- `(2 + n : ℝ)` is the same number as `((2 + n : ℕ) : ℝ)`. -/
proof_method (cite_only) "the rules for casts" := norm_cast | push_cast
proof_method (cite_only) "the group axioms" := group
/-- `fin_cases` starts with this theorem: every value is in the list of all values. -/
proof_method (cite_only) (priority := 800) (explains := Fintype.complete) "checking every case" := decide
/-- Both sides are built in the same way from parts that compare. -/
proof_method (cite_only) "monotonicity" := gcongr
/-- `fun x => sin (f x) * x ^ 2` is continuous, differentiable or measurable since its parts are. -/
proof_method (cite_only) "the rules for composed functions" := fun_prop
proof_method (cite_only) "logic" := tauto
/-- Mathlib's general search. It has no better name, like `grind`. -/
proof_method (cite_only) (priority := 90) "automation" := aesop

tactic_internals Mathlib.Tactic Mathlib.Meta Nat.rawCast Int.rawCast Rat.rawCast NNRat.rawCast
