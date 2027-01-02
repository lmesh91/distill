import Distill.Informalize.PlannedStep

/-!
# Where long facts come from

"Since for every n ≥ N, |a n - L| < ε, we have that |a m - L| < ε" repeats a fact that the reader saw
two sentences earlier. A mathematician says "by the choice of N". This finds out where the long facts
that a proof uses were said. `Move.say` decides on the words.
-/

namespace Distill.Informalize

open Lean Meta Elab Distill.Core

/-- What the reader knows at some point of a proof, and what `Move.say` can call it. A fact that a step
proved has no such name. -/
private abbrev Known := Array (Expr × Option FactOrigin)

/-- How many objects the words for a statement introduce: 3 in "for every ε > 0 there exists N such
that for every n ≥ N, …". -/
private partial def countObjects (e : Expr) : Nat :=
  match e.consumeMData with
  | .forallE _ d b _ => (if b.hasLooseBVar 0 then 1 else countObjects d) + countObjects b
  | .lam _ _ b _ => countObjects b
  | .app f a => (if f.isAppOfArity ``Exists 1 then 1 else countObjects f) + countObjects a
  | _ => 0

/-- The only fact that the sentence before says, and whether it claims it. -/
private def justSaid? : PlannedAction → Option (Formula × Bool)
  | .move (.claim #[claim] _ _ _ false) | .move (.prove claim _) => some (claim, true)
  | .move (.suppose fact) => some (fact, false)
  | .move (.introduce items) => match items.back? with
    | some (.fact f) | some (.member f) => some (f, false)
    | _ => none
  -- "The claim holds for n" is the first fact about `n`.
  | .move (.supposeFor object) => do
    let n ← object.expr.fvarId?.bind object.lctx.find?
    let hypothesis ← object.lctx.findDecl? fun d =>
      if d.index > n.index && d.type.containsFVar n.fvarId then some d.type else none
    return ({ object with expr := (instantiateMVarsCore object.mctx hypothesis).1 }, false)
  | _ => none

private def mark (known : Known) (last? : Option (Formula × Bool)) (f : Formula) : Formula :=
  if let some isClaim := last?.bind fun (last, isClaim) => if last.same f then some isClaim else none then
    { f with origin? := some (.justSaid isClaim) } else
  let origin? := (known.find? (·.1 == f.expr)).bind (·.2)
  -- A shorter statement is easier to read again than to look for.
  let isWorthIt : Bool := match origin? with
    | some .assumption => countObjects f.expr > 1
    | _ => countObjects f.expr > 0
  if isWorthIt then { f with origin? } else f

private def add (known : Known) (facts : Array Formula) (origin? : Option FactOrigin) : Known :=
  facts.map (·.expr, origin?) ++ known

private def learn (known : Known) : PlannedAction → Known
  | .move (.obtain objects facts _ _) =>
    add known facts (if objects.isEmpty then none else some (.choice (objects.map (·.expr))))
  | .move (.introduce items) => add known (items.filterMap fun | .fact f => some f | _ => none) (some .assumption)
  | .move (.claim claims ..) => add known claims none
  | .move (.suppose fact) => add known #[fact] none
  | .move (.supposeFor _ (some fact)) => add known #[fact] (some .inductiveHypothesis)
  | .move (.case facts _) => add known facts none
  | _ => known

/-- Mark the facts that the steps use, knowing these facts at the start. -/
partial def withOrigins (known : Known) (steps : Array PlannedStep) : Array PlannedStep := Id.run do
  let mut known := known
  let mut out := #[]
  let mut last? := none
  for step in steps do
    let f := mark known last?
    let action := match step.action with
      | .move (.claim claims facts r manner closes) => .move (.claim claims (facts.map f) r manner closes)
      | .move (.reduce goal r facts) => .move (.reduce goal r (facts.map f))
      | .move (.obtain objects facts sources r) => .move (.obtain objects facts (sources.map f) r)
      | .move (.cases about? count) => .move (.cases (about?.map f) count)
      | a => a
    known := learn known action
    last? := justSaid? action
    out := out.push { step with action, children := withOrigins known step.children, details := withOrigins known step.details }
  return out

/-- Mark the facts in a whole proof, which starts by knowing the hypotheses of its theorem. -/
def findOrigins (hypotheses : Array Expr) (steps : Array PlannedStep) : Array PlannedStep :=
  withOrigins (hypotheses.map (·, some .assumption)) steps

end Distill.Informalize
