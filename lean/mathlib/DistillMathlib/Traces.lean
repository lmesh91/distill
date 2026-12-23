import Distill.Engine
import DistillMathlib.Methods

/-!
# What Mathlib's tactics did

Readers for the proofs of `linarith` and `ring`, for a reader who opens a step.
`Distill.Informalize.Trace` explains how they are used.
-/

namespace DistillMathlib

open Lean Meta Distill.Core Distill.Informalize Mathlib.Tactic

/-! ## linarith

It adds up inequalities, each times a number, until the sum says `0 < 0`. -/

/-- Lemmas that only write a comparison in another way. -/
private def rearranging : Array Name := #[``Linarith.sub_nonpos_of_le, ``Linarith.sub_neg_of_lt,
  ``sub_nonpos_of_le, ``sub_neg_of_lt, ``sub_eq_zero_of_eq, ``Iff.mp, ``Iff.mpr, ``Eq.mp,
  ``Eq.mpr, ``id, ``not_lt_of_ge, ``Int.add_one_le_of_lt]

/-- What `proof` adds to the sum, `times?` a number. -/
private partial def summands (proof : Expr) (times? : Option Expr := none) :
    MetaM (Array (Option Expr × Expr)) := do
  let proof := proof.consumeMData
  let (c, args) := proof.getAppFnArgs
  let isComparison (e : Expr) : MetaM Bool := do
    if !(← isProof e) then return false
    let type ← whnfR (← instantiateMVars (← inferType e))
    return [``LT.lt, ``LE.le, ``Eq, ``Not].any (type.isAppOf ·)
  if rearranging.contains c then
    if let some inner := args.back? then return ← summands inner times?
  if [``Linarith.mul_neg, ``Linarith.mul_nonpos, ``Linarith.mul_eq].contains c then
    let #[fact, _] := args.extract (args.size - 2) args.size | throwError "not a sum"
    -- The product is `number * a`.
    let type ← whnfR (← instantiateMVars (← inferType proof))
    let product := if type.isAppOf ``Eq then type.getArg! 1 else type.getArg! 2
    return ← summands fact (product.getArg! 4)
  if `Mathlib.Tactic.Linarith |>.isPrefixOf c then
    return ← (← args.filterM isComparison).flatMapM (summands · times?)
  let shown ← withoutNot (← inferType proof)
  -- `0 < 1` and the like need no mention.
  return if shown.hasFVar then #[(times?, shown)] else #[]

@[distill_trace Mathlib.Tactic.linarith, distill_trace Mathlib.Tactic.nlinarith]
def traceLinarith : TraceFn := fun { proof, .. } => do
  let contradiction (proof : Expr) : TraceM Bool := do
    unless proof.isAppOf ``Linarith.lt_irrefl do return false
    let terms ← summands proof.appArg!
    if terms.isEmpty then throwError "nothing to add"
    note <| .addUp <| ← terms.mapM fun (times?, term) =>
      return (← times?.mapM (Formula.of ·), ← Formula.of term)
    return true
  return (← (readContradictions contradiction proof).run #[]).2

/-! ## ring

It writes both sides as the same sum of products. -/

@[distill_trace Mathlib.Tactic.RingNF.ring]
def traceRing : TraceFn := fun { claim, proof, .. } => do
  let some (_, l, r) := claim.eq? | return #[]
  let some proof := proof.find? (·.isAppOf ``Ring.of_eq) | return #[]
  let #[_, sum, _, _] := proof.getAppArgs.extract (proof.getAppNumArgs - 4) proof.getAppNumArgs
    | return #[]
  -- The form that `ring` uses is for computers. This is how `ring_nf` writes it for people.
  let { expr := sum, .. } ← RingNF.cleanup {} { expr := sum }
  -- It does not always succeed, and then there is nothing to show.
  if sum.getUsedConstants.any (isTacticInternal (← getEnv)) then return #[]
  if sum == l || sum == r then return #[]
  let link (a b : Expr) : MetaM (Link Formula Reason) := return {
    claim := ← Formula.of (← mkEq a b), right := ← Formula.of b, facts := #[], reason := {} }
  return #[.calculate (← Formula.of l) #[← link l sum, ← link sum r]]

end DistillMathlib
