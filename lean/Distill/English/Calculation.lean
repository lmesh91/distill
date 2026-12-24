import Distill.English.Automation
import Distill.English.Obligations

/-!
# Calculations

`We have a * c = b * c (since a = b) = c * b (by commutativity).` Each link is shown on its own, with
the remarks after it. What the sentence claims is how its two ends are related. In Lean it is a `calc`.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

/-- A link with its proof, and how Lean says that. -/
private structure Shown where
  claim : Expr
  pf : Expr
  lean : String

/-- `b` in `a R b`. Lean has the set in `x ∈ A` before the element. -/
private def rightOf (claim : Expr) : Expr :=
  if claim.isAppOfArity ``Membership.mem 5 then claim.appFn!.appArg! else claim.appArg!

/-- Show one link. `left?` is what the last one ended with, so that all are about the same objects. -/
private def showLink (link : Link Syntax SaidReason) (left? : Option Expr) (prefixReason : ResolvedReason) :
    TacticM (Shown × Array Syntax) := withMainContext do
  let stx ← match left? with
    | some left => pure <| link.claim.setArg 0 (← Term.exprToSyntax left)
    | none => pure link.claim
  let claim ← elabDistillProp stx
  let (reason, extra, followUps) ← inspectParens link.reason.notes prefixReason
  let found ←
    if !extra.isEmpty || link.facts.isEmpty then
      proveClaimWithAudit claim (← extra.mapM resolveCitedFact) reason
    else
      -- "Since P and Q, a = b = c": not every link needs both.
      let saved ← saveState
      try proveClaimWithAudit claim #[] reason catch _ =>
        restoreState saved
        proveClaimWithAudit claim (← (← chooseFacts link.facts).mapM resolveCitedFact) reason
  let lean := match found.recordedLean with
    | .inl term => term
    | .inr tactic => byBlock tactic
  return ({ claim, pf := found.pf, lean }, followUps)

/-- `a R c` from `a R b` and `b R c`, if the relations go together. -/
private def join? (first second : Shown) : MetaM (Option (Expr × Expr)) := do
  try some <$> Term.mkCalcTrans first.pf first.claim second.pf second.claim catch _ => return none

/-- `a = b := h`, and `_ = c := k` for the links after the first. -/
private def calcStep (link : Link Syntax SaidReason) (shown : Shown) (isFirst : Bool) : TacticM String := do
  let step ← if isFirst then ppExprOneLine shown.claim
    else pure s!"_ {link.claim[1].getAtomVal} {← ppExprOneLine (rightOf shown.claim)}"
  return s!"  {step} := {shown.lean.replace "\n" "\n    "}"

@[distill_clause Move.calculate]
def elabCalculate : ClauseElab := onMove fun ref move prefixReason => do
  let .calculate _ links := move | throwUnsupportedSyntax
  if (← getGoals).isEmpty then throwErrorAt ref "no goals to be solved"
  introLeadingAmbientBinders
  let mut shown : Array Shown := #[]
  let mut followUps := #[]
  for link in links do
    let left? := shown.back?.map (rightOf ·.claim)
    let (next, more) ← try showLink link left? prefixReason catch e =>
      -- The other links still make sense, so say which one does not.
      withMainContext do
        let claim ← try elabDistillProp link.claim catch _ => throw e
        logErrorAt link.claim e.toMessageData
        return ({ claim, pf := ← mkSorry claim true, lean := "sorry" }, #[])
    shown := shown.push next
    followUps := followUps ++ more
  withMainContext do
    let some first := shown[0]? | throwUnsupportedSyntax
    let mut all := some first
    for next in shown.extract 1 shown.size do
      if let some whole := all then
        all := (← join? whole next).map fun (pf, claim) => { whole with claim, pf }
    match all with
    | some whole =>
      let steps ← (links.zip shown).mapIdxM fun i (link, step) => calcStep link step (i == 0)
      assertClaim whole.claim whole.pf ("calc\n" ++ "\n".intercalate steps.toList)
    -- Relations that do not go together, as in `x ∈ A ⊆ B`, are claims one after another.
    | none => for step in shown do withMainContext <| assertClaim step.claim step.pf step.lean
  followUps.forM elabClause
where
  assertClaim (claim pf : Expr) (lean : String) : TacticM Unit := do
    let before ← getLCtx
    applyOrAssertClaim claim { pf, usedFVars := exprFVarIds pf, usedDefs := #[], recordedLean := .inl lean }
    if pf.hasSorry && !(← getGoals).isEmpty then
      for d in ← withMainContext getLCtx do
        if !before.contains d.fvarId then markUnproved d.fvarId

end Distill.English
