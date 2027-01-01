import Distill.Informalize.Calculate

/-!
# What automation did

A step such as "x < 4 by arithmetic" can be opened, and then shows how the tactic proved it. This is
read from the proof that the tactic made. Rewriting is shown as a calculation, and otherwise the
theorems in the proof are listed. A tactic whose proofs say more can have a reader of its own:

    @[distill_trace Lean.Parser.Tactic.omega]
    def traceOmega : TraceFn := fun { claim, proof, .. } => …

It gives sentences, or none if it cannot read the proof.
-/

namespace Distill.Informalize

open Lean Meta Elab Distill.Core

structure TraceInput where
  declName : Name
  claim : Expr
  /-- The proof, marked with the tactic that made it. -/
  proof : Expr

abbrev TraceFn := TraceInput → MetaM (Array (Move Formula Reason))

unsafe def mkTraceAttr : IO (KeyedDeclsAttribute TraceFn) :=
  KeyedDeclsAttribute.init {
    builtinName := .anonymous
    name := `distill_trace
    descr := "Reads what a tactic did from its proofs"
    valueTypeName := ``TraceFn
    evalKey := fun _ stx => return (← Attribute.Builtin.getIdent stx).getId }

@[implemented_by mkTraceAttr]
opaque mkTraceAttrSafe : IO (KeyedDeclsAttribute TraceFn)

initialize traceAttr : KeyedDeclsAttribute TraceFn ← mkTraceAttrSafe

/-- As many sentences as a reader is shown. -/
private def maxMoves := 12
private def maxTheorems := 8

/-- The facts and the theorems in a proof, if there are theorems. -/
private def traceSupport (input : TraceInput) : MetaM (Array (Move Formula Reason)) := do
  let { declName, claim, proof } := input
  let (facts, reason) ← analyzeProofTerm declName (← getLCtx) claim proof.consumeMData
    (inRewriting := true)
  if reason.theorems.isEmpty then return #[]
  let facts ← facts.mapM (Formula.of ·)
  let theorems := reason.theorems.extract 0 maxTheorems
  let step := .claim #[← Formula.of claim] facts { theorems } .plain (closes := true)
  return if reason.theorems.size > maxTheorems then #[step, .shortened] else #[step]

register_option distill.traces : Bool := {
  defValue := true
  descr := "Say what automation did inside of a step."
}

/-- What the tactic did that made this proof, or nothing if the proof has no more to say. -/
def traceProof (input : TraceInput) : MetaM (Array (Move Formula Reason)) := do
  unless distill.traces.get (← getOptions) do return #[]
  if let some kind := tacticOfProof? input.proof then
    for read in traceAttr.getValues (← getEnv) kind do
      let moves ← try read input catch _ => pure #[]
      if moves.size > maxMoves then return (moves.extract 0 maxMoves).push .shortened
      if !moves.isEmpty then return moves
  let chain ← calculation input.declName input.claim input.proof
  if let some (Move.calculate _ links) := chain[0]? then
    if links.size ≥ 2 || links.any (!·.reason.theorems.isEmpty) then return chain
  -- A step that is not by automation says itself what it uses.
  if (methodOfProof? (← getEnv) input.proof).isNone then return #[]
  traceSupport input

/-! ## Proofs by contradiction -/

abbrev TraceM := StateRefT (Array (Move Formula Reason)) MetaM

def note (m : Move Formula Reason) : TraceM Unit := modify (·.push m)

/-- `|n|` for `if 0 ≤ n then n else -n`, which tactics write to split it into cases. -/
private def withAbs (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    let (``ite, #[type, condition, _, a, b]) := e.getAppFnArgs | return .continue
    let (``LE.le, #[_, _, zero, x]) := condition.getAppFnArgs | return .continue
    let (``Neg.neg, #[_, _, y]) := b.getAppFnArgs | return .continue
    unless type.isConstOf ``Int && zero.int? == some 0 && x == a && y == a do return .continue
    return .done (← mkAppOptM ``Nat.cast #[type, none, mkApp (mkConst ``Int.natAbs) a]))

/-- The same comparison without a negation: `b ≤ a` for `¬ a < b`. Only for linear orders. -/
def withoutNot (e : Expr) : MetaM Expr := do
  let e ← withAbs (← instantiateMVars e)
  let some inner := e.not? | return e
  match inner.getAppFnArgs with
  | (``LT.lt, #[_, _, a, b]) => mkAppM ``LE.le #[b, a]
  | (``LE.le, #[_, _, a, b]) => mkAppM ``LT.lt #[b, a]
  | (``Eq, #[_, a, b]) => mkAppM ``Ne #[a, b]
  | _ => return e

/-- Go through a proof that supposes the opposite of what it shows, perhaps in several cases, and
let `finish` read each contradiction. `finish` says whether it could. `first` says how the next assumption is
introduced: as the opposite of the claim, as one of several cases, or as something else. -/
partial def readContradictions (finish : Expr → TraceM Bool) (proof : Expr)
    (first : Formula → Move Formula Reason := .suppose) : TraceM Unit := do
  let proof := (← instantiateMVars proof).consumeMData.headBeta
  if proof.isLambda then
    return ← lambdaBoundedTelescope proof 1 fun xs body => do
      let supposed ← inferType xs[0]!
      if !(← isProp supposed) then return ← readContradictions finish body first
      note <| first (← Formula.of (← withoutNot supposed))
      readContradictions finish body fun fact => .introduce #[.fact fact]
  if ← finish proof then return
  let some c := proof.getAppFn.constName? | throwError "not a proof by contradiction"
  if c.isInternalDetail then
    let some proof ← unfoldProof? proof | throwError "the proof of {c} is not known"
    return ← readContradictions finish proof first
  let parts ← proof.getAppArgs.filterM fun arg => do
    if !(← isProof arg) then return false
    forallTelescopeReducing (← inferType arg) fun _ end_ => return end_.isFalse
  match parts with
  | #[] => throwError "not a proof by contradiction"
  | #[part] => readContradictions finish part first
  | _ =>
    note <| .cases none (some parts.size)
    for part in parts do readContradictions finish part fun fact => .case #[fact] #[]
where
  unfoldProof? (e : Expr) : MetaM (Option Expr) := do
    let .const c us := e.getAppFn | return none
    let some info := (← getEnv).find? c | return none
    let some value := info.value? (allowOpaque := true) | return none
    return (value.instantiateLevelParams info.levelParams us).beta e.getAppArgs

end Distill.Informalize
