import Distill.Core.Connectives
import Distill.Informalize.Eliminations
import Distill.Informalize.PlannedStep

/-!
# What a case gives, in moves

`Eliminations` reads what is taken apart. This says it: "Since n is even, we can choose k such that
n = k + k", "Case n = k + 1 for some k", or "Suppose that the claim holds for k". Tactics and terms
share it.
-/

namespace Distill.Informalize

open Lean Meta Elab Distill.Core

/-- Go into an alternative, with a variable for each thing that it introduces. -/
def Alternative.enter [Inhabited α] (a : Alternative) (k : Array Expr → Expr → MetaM α) : MetaM α := do
  let value := a.proof.consumeMData
  let count := a.isHypothesis.size
  -- Lean adds an argument to an alternative that has none.
  if count == 0 then
    return ← if value.isLambda then lambdaBoundedTelescope value 1 fun _ body => k #[] body else k #[] value
  let binders := value.getNumHeadLambdas
  if binders ≥ count then lambdaBoundedTelescope value count k
  else forallBoundedTelescope (← inferType value) count fun xs _ => k xs (value.beta xs)

/-- What the reader learns in one case. -/
structure GivenCase where
  objects : Array Formula := #[]
  names : Array Name := #[]
  facts : Array Formula := #[]
  /-- Induction hypotheses. -/
  hypotheses : Array Formula := #[]
  /-- They say the claim for the object itself, and not for something else that is smaller. -/
  isAboutObject : Bool := true
  deriving Inhabited

def GivenCase.isEmpty (c : GivenCase) : Bool := c.objects.isEmpty && c.facts.isEmpty

/-- Read a case from what it introduces, which is `added`. An object that is taken apart is equal to
something in this case, and that is a fact, too. -/
def readCase (targets : Array Expr) (a : Alternative) (added : Array LocalDecl) : MetaM GivenCase := do
  let mut case_ : GivenCase := {}
  let mut fields := #[]
  for d in added, i in [0:added.size] do
    if a.isHypothesis[i]?.getD false then
      case_ := { case_ with hypotheses := case_.hypotheses.push (← Formula.of d.type) }
      continue
    if i < a.isHypothesis.size then fields := fields.push d.toExpr
    if ← isProp d.type then case_ := { case_ with facts := case_.facts.push (← Formula.of d.type) }
    else if !d.type.isSort then
      case_ := { case_ with objects := case_.objects.push (← Formula.of d.toExpr), names := case_.names.push d.userName }
  -- "0 < x and p x" does not have to be said next to its parts.
  let said := case_.facts.map (·.expr)
  case_ := { case_ with facts := case_.facts.filter fun f => f.conjuncts.size < 2 || !f.conjuncts.all said.contains }
  if fields.size != (a.isHypothesis.filter (!·)).size then return case_
  let mut equations := #[]
  for target in targets, value in a.values do
    if ← isProof target then continue
    let equation? ← try some <$> mkEq target (value.beta fields) catch _ => pure none
    if let some e := equation? then equations := equations.push (← Formula.of e)
  return { case_ with facts := equations ++ case_.facts }

/-- Why `proof : claim` holds: facts and a reason, or nothing if it is one of the facts. -/
private def supportFor (declName : Name) (proof claim : Expr) : MetaM (Array Formula × Reason) := do
  if proof.consumeMData.isFVar then return (#[← Formula.of claim], {})
  let (cited, reason) ← analyzeProofTerm declName (← getLCtx) claim proof
  return (← cited.mapM (Formula.of ·), reason)

/-- What `proofs` show cannot all be, so this is a contradiction. -/
def contradictionBy (declName : Name) (proofs : Array Expr) : MetaM (Move Formula Reason) := do
  let mut facts := #[]
  let mut reason : Reason := {}
  for shown in proofs do
    let claim ← instantiateMVars (← inferType shown)
    let (used, why) ← supportFor declName shown claim
    -- "x ∈ ∅" cannot be, because of what ∅ is.
    let isPlain := proofs.size > 1 || claim.isFalse || !shown.consumeMData.isFVar
    let definition? ← if isPlain then pure none else unfoldedConcept? shown (mkConst ``False) #[] #[claim]
    let why := { why with definition? := why.definition? <|> definition? }
    facts := facts ++ used
    reason := { theorems := reason.theorems ++ why.theorems
                definition? := reason.definition? <|> why.definition?
                method? := reason.method? <|> why.method? }
  -- A proof of `False` is a contradiction because of what it uses.
  return .contradiction (withoutRepeats (facts.filter (!·.expr.consumeMData.isFalse))) reason

/-- Take `targets` apart when there is only one case. `none` if there is nothing to say about it, or
no words for it. -/
def openTargets (declName : Name) (targets types : Array Expr) (case_ : GivenCase) :
    MetaM (Option (Array (Move Formula Reason))) := do
  let mut (sources, reason) := ((#[], {}) : Array Formula × Reason)
  for target in targets, type in types do
    if !(← isProp type) then continue
    let (facts, why) ← supportFor declName target type
    sources := sources ++ facts
    reason := { theorems := reason.theorems ++ why.theorems
                definition? := reason.definition? <|> why.definition?
                method? := reason.method? <|> why.method? }
  let isKnown := targets.all (·.consumeMData.isFVar)
  if case_.objects.isEmpty then
    if case_.facts.isEmpty then return none
    -- "P and Q" says both already.
    let parts := sources.flatMap (·.conjuncts)
    if isKnown && case_.facts.all (fun f => parts.contains f.expr) then return some #[]
    if isKnown && reason.isNone then if let #[type] := types then
      if !(← whnfR type).isAppOf ``And then
        let definition? ← try resolveOverload? type catch _ => pure none
        reason := { reason with definition? }
    return some #[.claim case_.facts sources reason .plain (closes := false)]
  if isKnown then if let #[type] := types then
    -- It says so in these words.
    if (← whnfR type).isAppOfArity ``Exists 2 then
      return some #[.obtain case_.objects case_.facts #[] {}]
  return some #[.obtain case_.objects case_.facts sources reason]

/-- Whether an induction supposes the goal for every smaller object: `∀ m, m < n → P m` for `n`. -/
def isStrongInduction (cases : Array GivenCase) : MetaM Bool := do
  let #[only] := cases | return false
  only.hypotheses.anyM fun h => do
    let .forallE _ _ (.forallE _ smaller _ _) _ := h.expr.consumeMData | return false
    return smaller.isAppOf ``LT.lt

/-- What comes before `count` cases: why they are all, if that is not known, and what they are. -/
def beforeCases (declName : Name) (targets types : Array Expr) (isInduction : Bool) (count : Nat) (isStrong := false) :
    MetaM (Array (Move Formula Reason)) := do
  if isInduction then
    let object? ← (targets.zip types).back?.mapM fun (x, type) => do Formula.of (if ← isProof x then type else x)
    return #[.induct object? isStrong]
  let (#[target], #[type]) := (targets, types) | return #[.cases none (some count)]
  if !(← isProp type) then return #[.cases (some (← Formula.of target)) (some count)]
  let about ← Formula.of type
  if target.consumeMData.isFVar then return #[.cases (some about) (some count)]
  -- That something holds or not needs no reason, and neither do all the values of a finite type.
  if (methodOfProof? (← getEnv) target).isSome then return #[.cases none (some count)]
  if let (``Or, #[p, q]) := type.consumeMData.getAppFnArgs then
    if q == mkNot p || p == mkNot q then return #[.cases none (some count)]
  let (facts, reason) ← supportFor declName target type
  if reason.isNone && facts.any about.same then return #[.cases (some about) (some count)]
  return #[.claim #[about] facts reason .plain (closes := false), .cases (some about) (some count)]

/-- The start of a case, and what is said first in it. -/
def GivenCase.asBranch (c : GivenCase) (isInduction : Bool) (goal : Formula) :
    PlannedAction × Array (Move Formula Reason) :=
  if !isInduction then (.move (.case c.facts c.names), #[])
  else if c.hypotheses.isEmpty then (.move (.inductionCase false false), #[])
  else
    let isGeneral := goal.expr.consumeMData.isForall
    let suppose? : Option (Move Formula Reason) := match c.objects, c.hypotheses with
      | #[object], #[hypothesis] =>
        if !c.isAboutObject then none else if isGeneral || !hypothesis.expr.consumeMData.isForall then some (.supposeFor object hypothesis) else none
      | _, _ => none
    (.move (.inductionCase true false),
      #[suppose?.getD (.introduce (c.objects.map (Intro.object ·) ++ c.hypotheses.map (Intro.fact ·)))])

/-- "Take x = a" for a goal `∃ x, property x`. -/
def witnessMove (property value : Expr) (works : Bool) : MetaM (Move Formula Reason) := do
  let (name, type) ← match property with
    | .lam x type _ _ => pure (x.eraseMacroScopes, type)
    | _ => pure (`x, ← inferType value)
  let value_ ← Formula.of value
  -- "Take x", and not "Take x' = x".
  let isNamed ← match value.consumeMData with
    | .fvar id => pure ((← id.getUserName) == name)
    | _ => pure false
  if isNamed then return .witness #[value_] #[value_] works
  withLocalDeclD name type fun x => return .witness #[← Formula.of x] #[value_] works

end Distill.Informalize
