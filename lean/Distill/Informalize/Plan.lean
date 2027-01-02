import Lean
import Distill.Core.Attempts
import Distill.Core.Registry
import Distill.Core.Document
import Distill.Informalize.Origins
import Distill.Informalize.PlanHoles
import Distill.Informalize.StepCheck
import Distill.Informalize.Tidy
import Distill.Informalize.PlanCases

/-!
# Distill.Informalize.Plan

Typed informalizer-only step IR (`PlannedAction` / `PlannedStep`) for the supported core set
(`intro`, `exact`, `apply`, `have`, `ext`, term-mode equivalents, gaps, and opaque fallback),
derived strictly from elaborated proof terms (`Expr`) and `InfoTree` goal/context deltas.
-/

namespace Distill.Informalize

open Lean Meta Elab Distill.Core

/-- The goals of a split are the cases of a disjunction, each taken apart into facts and objects.
Only say so when English can say the same: the cases must be exactly the parts that
`Since ..., we consider n cases.` would produce. -/
private def casesMatchDisjunction (ctx : ContextInfo) (lctxBefore : LocalContext) (aTy bTy : Expr)
    (branches : Array Branch) : IO Bool := do
  let count := branches.size
  for branch in branches, i in [:count] do
    let { lctx, .. } := branch.goal
    let ok ← ctx.runMetaM lctx do
      let some cases ← ConnTree.ofProp? ``Or (mkApp2 (mkConst ``Or) aTy bTy) count | return false
      if branch.gives.facts.isEmpty then return count == 2
      let added := newlyIntroducedDeclsPlan lctxBefore lctx
      let facts ← added.filterM (isProp ·.type)
      let objects ← added.filterM fun d => return !(← isProp d.type)
      if facts.size != branch.gives.facts.size || objects.size != branch.gives.objects.size then
        return false
      let some case := cases.leaves[i]? | return false
      let same? ← ConnTree.withExistsParts? case (objects.map (·.userName)) facts.size
        fun vars parts => do
          for (var, object) in vars.zip objects do
            if !(← isDefEq (← inferType var) object.type) then return some false
          let vars' := objects.map (mkFVar ·.fvarId)
          return some <| ← (parts.leaves.zip facts).allM fun (part, fact) =>
            isDefEq (part.replaceFVars vars vars') fact.type
      return same? == some true
    if !ok then return false
  return count ≥ 2

/-- A step by a tactic that a library has a name for, from what it does: it proves the goal, derives
a fact, or changes the goal. -/
private def planMethodStep (declName : Name) (step : ExtractedStep) (method : Method) :
    IO (Option (PlannedAction × Option Expr)) := do
  let some proof := step.assignedExpr? | return none
  let goal :: rest := step.goalsBefore | return none
  let some before := step.mctxBefore.findDecl? goal | return none
  ({ step.ctx with mctx := step.mctxAfter }).runMetaM before.lctx do
    let type ← instantiateMVars before.type
    let (facts, reason) ← analyzeProofTerm declName before.lctx type proof method
    let goalsLeft ← step.goalsAfter.mapM fun (g : MVarId) => do instantiateMVars (← g.getType)
    let facts ← (facts.filter (!goalsLeft.contains ·)).mapM (Formula.of ·)
    if step.goalsAfter.length == rest.length then
      return some (.move (closingMove (← Formula.of type) facts reason), type)
    let after? : Option MetavarDecl := step.goalsAfter.head?.bind (step.mctxAfter.findDecl? ·)
    let some after := after? | return none
    if step.goalsAfter.length != rest.length + 1 then
      let left : List MetavarDecl ← step.newGoals.mapM fun (g : MVarId) => g.getDecl
      if !facts.isEmpty || left.isEmpty || left.any (·.lctx.size != before.lctx.size) then return none
      return some (.move (.split (← left.toArray.mapM (fun (d : MetavarDecl) => do Formula.of (← instantiateMVars d.type))) .enough { method? := method }), none)
    let newType ← instantiateMVars after.type
    let added : Array LocalDecl := newlyIntroducedDeclsPlan before.lctx after.lctx
    withLCtx after.lctx after.localInstances do
      if added.isEmpty then
        if newType == type then return none
        return some (.move (.reduce (← Formula.of newType) (← changedGoalReason type newType) facts), none)
      if newType != type || !(← added.allM (isProp <| LocalDecl.type ·)) then return none
      let claims ← added.mapM (Formula.of <| LocalDecl.type ·)
      return some (.move (.claim claims facts { method? := method } .plain (closes := false)),
        added.back?.map LocalDecl.type)
where
  changedGoalReason (type newType : Expr) : MetaM Reason := do
    if !method.unfolds then return { method? := method }
    let definition? ← unfoldedConcept? (← mkFreshExprMVar newType) type newType.getUsedConstants
    return { definition?, method? := if definition?.isSome then none else method }

/-- Whether a proof puts a statement together from its parts, and leaves all of them to be shown. -/
private def leavesParts (env : Environment) (proof : Expr) : Bool := Id.run do
  let proof := proof.consumeMData
  let some (.ctorInfo info) := proof.getAppFn.constName?.bind env.find? | return false
  let isProp := (env.find? info.induct).any (resultSort? ·.type == some .zero)
  let parts := proof.getAppArgs.extract info.numParams proof.getAppNumArgs
  return isProp && isStructure env info.induct && parts.size ≥ 2 && parts.all (·.consumeMData.isMVar)

/-- `⟨x, h⟩`, `Or.inl h` -/
private def startsWithConstructor (env : Environment) (proof : Expr) : Bool :=
  proof.consumeMData.headBeta.getAppFn.constName?.any env.isConstructor

/-- What a step by automation did, if that says more than the step itself. -/
private def traceStep (declName : Name) (step : ExtractedStep) (planned : PlannedStep) :
    IO (Array (Move Formula Reason)) := do
  if planned.sourceMode == .english || !planned.children.isEmpty then return #[]
  if !(planned.action matches .move (.claim ..) | .move (.reduce ..) | .move (.contradiction ..)) then return #[]
  let some proof := step.assignedExpr? | return #[]
  let some before := step.goalsBefore.head?.bind step.mctxBefore.findDecl? | return #[]
  ({ step.ctx with mctx := step.mctxAfter }).runMetaM before.lctx do
    let proof ← instantiateMVars proof
    let made := extractHaveProof? proof
    let proof := made.getD proof
    let claim ← instantiateMVars (← if made.isSome then inferType proof else pure before.type)
    let proof := if isTacticProof proof then proof else markMethod step.stxKind proof
    let moves ← traceProof { declName, claim, proof }
    return if repeats moves then #[] else moves
where
  /-- "This contradicts the fact that n + 1 ≤ n" says no more than the step, and "P if and only if Q, by
  the theorem" no more than "by the theorem, it suffices to show Q". How "not" moves through a statement
  needs no explanation at all. -/
  repeats (moves : Array (Move Formula Reason)) : Bool :=
    let names (r : Reason) := r.theorems.map (·.declName)
    match moves, planned.action with
    | #[.contradiction ..], _ => true
    | #[.calculate _ #[link]], .move (.reduce _ reason _) => !reason.theorems.isEmpty && names link.reason == names reason
    | #[.calculate start links], _ =>
      start.expr.consumeMData.isAppOf ``Not && links.all fun l => l.reason.isNone && l.facts.isEmpty
    | _, _ => false

/-- The proof of what a sentence claims, in what it has made of its goal. A passage goes on, so what comes after this fact is open, and Lean keeps that as an unknown
that the fact is given to. -/
private def provedIn? (found : Expr) : Option Expr :=
  if found.consumeMData.getAppFn.isMVar then found.consumeMData.getAppArgs.back? else
    extractHaveProof? found <|> (if found.hasExprMVar then none else some found)

/-- The proofs of the sentences that are in the explanation. One that only repeats the author's own is not. -/
private def shownProofs (step : ExtractedStep) : Array DetailProof :=
  step.generatedProofs.filter fun one => step.generatedChildren.any (·.englishSource? == some one.sentence)

/-- Whether one of these sentences claims `claim`. One sentence of the author can make two claims, and what was recorded can be about the other one. -/
private def isRecorded (step : ExtractedStep) (claim : Expr) : MetaM Bool := do
  -- Nothing was recorded, so nothing is about another claim.
  if step.generatedChildren.isEmpty then return true
  if step.generatedProofs.isEmpty then
    -- Nobody has read it as a sentence, so it says itself what it is about. Where Lean could not read anything, `Render` says the claim from its proof.
    return claim.isFalse || step.generatedChildren.any (·.kind == .explanationUnavailable) ||
      (← step.generatedClaims.anyM fun said => return (← instantiateMVars said).consumeMData.eqv claim.consumeMData)
  (shownProofs step).anyM fun (one : DetailProof) => do
    let some proof := provedIn? one.found | return false
    -- "This is a contradiction" is about that, whatever follows from it.
    if proof.consumeMData.isAppOf ``False.elim then return claim.isFalse
    try withLCtx one.lctx #[] do return (← instantiateMVars (← inferType proof)).consumeMData.eqv claim.consumeMData catch _ => return false

/-- The facts and the reason behind a claim that was written in English. The parts of its proof that Lean
found are recorded while it is checked, and this says them in the same words as for any other proof. -/
private def justify (declName : Name) (step : ExtractedStep) : IO (Option (Move Formula Reason)) := do
  if step.generatedChildren.isEmpty && step.detailsOnDemand?.isNone then return none
  -- What is found with the heading of a case is why there is no other case, and not what the steps below it show.
  if step.isCaseHeading then return none
  let some proof := step.assignedExpr? | return none
  let some before := step.goalsBefore.head?.bind step.mctxBefore.findDecl? | return none
  ({ step.ctx with mctx := step.mctxAfter }).runMetaM before.lctx do
    let proof ← instantiateMVars proof
    let made := extractHaveProof? proof
    let proof := made.getD proof
    if isOpaqueProof (← getEnv) proof then return none
    let claim ← instantiateMVars (← if made.isSome then inferType proof else pure before.type)
    if !step.generatedProofs.isEmpty && !(← isRecorded step claim) then return none
    let (facts, reason) ← analyzeProofTerm declName before.lctx claim proof
    if facts.isEmpty && reason.isNone then return none
    return some <| .claim #[← Formula.of claim] (← facts.mapM (Formula.of ·)) reason .plain (closes := false)

/-- "Since P, we have that P" has no words, and "Since P, Q" may be what the author has written. Then a step that says it has details could open to nothing. So these are
found at once, unless they say more than the sentence: as far as its proof can be read, or else by what the check knows of them already. -/
private def withDetailsIfUnsaid (declName : Name) (step : ExtractedStep) : IO ExtractedStep := do
  let some find := step.detailsOnDemand? | return step
  let inProof : IO (Option Bool) := do
    (← justify declName step).mapM fun move => step.ctx.runMetaM {} (move.saysMoreThan step.rawSource)
  let inCheck : IO Bool := do
    let lctx? := (step.goalsBefore.head?.bind step.mctxBefore.findDecl?).map (·.lctx)
    step.detailsAbout.anyM fun
      -- After the end of a proof there is no place that this is about.
      | some (claim, facts) => lctx?.elim (pure false) fun lctx => ({ step.ctx with mctx := step.mctxAfter }).runMetaM lctx do
          Move.saysMoreThan (.claim #[← Formula.of claim] (← facts.mapM (Formula.of ·)) {} .plain (closes := false)) step.rawSource
      | none => pure true
  let isMore ← match ← try inProof catch _ => pure none with
    | some isMore => pure isMore
    | none => try inCheck catch _ => pure false
  if isMore then return step
  let { steps, proofs, claims } ← find
  return { step with generatedChildren := steps, generatedProofs := proofs, generatedClaims := claims.flatMap (·.claims), detailsOnDemand? := none }

/-- Without the `id` around a fact, which only tells Lean how to read its type. Around a proof it is a step: "by the definition". -/
private partial def withoutHints (proof : Expr) : Expr :=
  proof.replace fun e => do
    guard (e.isAppOfArity ``id 2)
    let inner := withoutHints e.appArg!
    guard (isFact inner)
    return inner
where
  isFact (e : Expr) : Bool :=
    e.isFVar || ((e.isAppOfArity ``And.left 3 || e.isAppOfArity ``And.right 3) && isFact e.appArg!)

/-- What a proof by cases, from an object that exists, or by contradiction is made of. There are words for each of them, whatever the proof is about. -/
private def waysToArgue : Array Name := #[``Or.casesOn, ``Or.rec, ``Or.elim, ``Exists.casesOn, ``Exists.elim, ``And.casesOn, ``And.rec, ``Iff.casesOn,
  ``Decidable.byContradiction, ``Classical.byContradiction, ``Classical.byCases, ``Decidable.byCases, ``absurd, ``False.elim]

/-- Whether a person would write a proof in this way: it takes facts apart, puts them together, looks at cases, and uses theorems, assumptions and `omega`. What
`simp` leaves behind is a proof for Lean, whose parts say nothing. -/
private partial def isWrittenLikeAProof (e : Expr) : MetaM Bool := do
  if (tacticOfProof? e).isSome then return true
  match e with
  | .mdata _ e => isWrittenLikeAProof e
  | .proj ``And _ e => isWrittenLikeAProof e
  | .lam .. => lambdaTelescope e fun _ body => isWrittenLikeAProof body
  | .letE n t v b _ =>
    if !(← isProp t) || !(← isWrittenLikeAProof v) then return false
    withLocalDeclD n t fun x => isWrittenLikeAProof (b.instantiate1 x)
  | _ =>
    let head := e.getAppFn
    let env ← getEnv
    if let .const c _ := head then if !waysToArgue.contains c then
      if c.isInternalDetail || rewritingLemmas.contains c || isTacticInternal env c || isAuxRecursor env c || isNoConfusion env c ||
        (← isRec c) || c == ``Decidable.byContradiction then return false
    else if !head.isFVar then return false
    e.getAppArgs.allM fun a => do
      if ← isProof a then isWrittenLikeAProof a else
        -- An object that Lean has chosen has no name.
        return (a.find? fun a => [``Exists.choose, ``Classical.choose, ``Classical.choice, ``Classical.epsilon].any a.isConstOf).isNone

/-- No step gives as a reason what it claims: "since x ∈ C, x ∈ C" is "then x ∈ C", after a fact has been taken apart. -/
private partial def withoutCircles (step : PlannedStep) : PlannedStep :=
  let action := match step.action with
    | .move (.claim claims facts reason manner closes) => .move (.claim claims (facts.filter fun f => !claims.any (·.expr == f.expr)) reason manner closes)
    | action => action
  { step with action, children := step.children.map withoutCircles }

/-- The Lean of a step with others inside is what these have. To print it again at each level takes longer than everything else. -/
private partial def withoutWholes (step : PlannedStep) : PlannedStep :=
  if step.children.isEmpty then step else { step with source := .written "", children := step.children.map withoutWholes }

/-- Whether `omega` does show what it is said to show. A proof is marked with the tactic after it has been put together, and another tactic can have prepared what
`omega` was given inside, so that "by omega" in its place would not check. -/
private def marksHold (proof : Expr) : MetaM Bool := do
  let holds ← IO.mkRef true
  discard <| Meta.transform proof (pre := fun e => do
    if !(← holds.get) then return .done e
    unless tacticOfProof? e == some ``Lean.Parser.Tactic.omega do return .continue
    unless ← provesHere (← inferType e) (← `(tactic| omega)) do holds.set false
    return .done e)
  holds.get

/-- Quotients, remainders and the like, by which a search writes down what it has found -/
private def isMachineTerm (e : Expr) : Bool :=
  [``HDiv.hDiv, ``HMod.hMod, ``Int.ediv, ``Int.emod, ``Int.tdiv, ``Int.tmod, ``Nat.div, ``Nat.mod, ``Int.natAbs, ``Int.toNat, ``Int.sign].any e.isAppOf

/-- Whether these steps speak of something that is neither in the claim nor in what is known. A search can show that b^n is even by b^n = 2 * (b^n / 2). That is true only
because b^n is even, so it is no reason, and the quotient is nothing that anybody else has mentioned. -/
private def inventsTerms (claim : Expr) (steps : Array PlannedStep) : MetaM Bool := do
  let mut known := #[← instantiateMVars claim]
  for d in ← getLCtx do unless d.isImplementationDetail do known := known.push (← instantiateMVars d.type) ++ (← d.value?.toArray.mapM instantiateMVars)
  let isKnown (t : Expr) := known.any fun k => (k.find? (· == t)).isSome
  let rec go (steps : Array PlannedStep) (fuel : Nat) : MetaM Bool := match fuel with
    | 0 => return false
    | fuel + 1 => steps.anyM fun step => do
      let formulas : Array Formula := match step.action with | .move m => m.formulas | _ => #[]
      let own ← formulas.anyM fun f => do
        let e ← instantiateMVars f.expr
        let rec visit (e : Expr) : Bool := (isMachineTerm e && !e.hasLooseBVars && !isKnown e) || match e with
          | .app f a => visit f || visit a
          | .lam _ t b _ | .forallE _ t b _ => visit t || visit b
          | .mdata _ e | .proj _ _ e => visit e
          | _ => false
        return visit e
      return own || (← go step.children fuel)
  go steps 20

/-- The steps of a proof that Distill has found, if they are worth reading -/
private def proofInWords (declName : Name) (span : RpcSpan) (claim proof : Expr) : MetaM (Array PlannedStep) := do
  let proof := readableProof (← getEnv) (withoutHints (← Core.betaReduce proof))
  if ← isVisiblePart proof then return #[]
  unless ← isWrittenLikeAProof proof do return #[]
  unless ← marksHold proof do return #[]
  -- A reader who wants to know how `omega` calculates can open the claim that it proves elsewhere. For every detail, that takes too long.
  let steps ← withOptions (fun o => distill.traces.set (distill.fieldsAsMembership.set o true) false) <| planExprProof (← getEnv) declName span claim proof
  -- The sentence itself says what is shown.
  let inside := match steps with
    | #[whole] => whole.children
    | _ => steps
  if inside.size < 2 || !inside.all (·.isExplained) then return #[]
  if ← inventsTerms claim inside then return #[]
  -- "Since 3 ∣ a ^ 2, 3 ∣ a. Therefore, 3 ∣ a." is what the sentence has said.
  let says (s : PlannedStep) := match s.action with
    | .move (.claim claims ..) => claims.all (·.expr.consumeMData == claim.consumeMData)
    | _ => false
  if inside.all says then return #[]
  return inside.mapIdx fun i (s : PlannedStep) => { withoutWholes (withoutCircles s) with idx := i, origin := .generated, folded := true }

/-- Whether a theorem only says how to reason, such as "if p is not false, then p", or that equal things can take each other's place. Nobody is told that. The first
kind is about propositions and predicates, and nothing else. -/
private def isAboutReasoning (c : Name) : MetaM Bool := do
  -- What the author has stated, and perhaps not proved, is something to tell, whatever it is about.
  unless isOfLibrary (← getEnv) c || isFromDistill (← getEnv) c do return false
  if congruences.contains c || c == ``congrFun' || [``Eq, ``HEq, ``Ne, ``Iff, ``Not, ``And, ``Or, ``Exists, ``False, `Decidable, `Classical].contains c.getPrefix then return true
  forallTelescope (← getConstInfo c).type fun xs _ => xs.allM fun x => do
    let type ← inferType x
    -- "Not every x is so" is about any kind of object and any predicate.
    let isAnything := type.isSort || (type.isForall && type.getForallBody.isProp)
    return (isAnything || (← isProp type) || (← isClass? type).isSome : Bool)

/-- The theorems in a proof that a reader should hear about. -/
private def theoremsIn (declName : Name) (claim proof : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let mut found := #[]
  for used in ← supportOf (readableProof (← getEnv) (← Core.betaReduce proof)) do
    let some c ← cite? declName used claim | continue
    if !isTheorem (← getEnv) c.declName || found.contains c.declName then continue
    -- What Lean calls internal is for a tactic.
    if c.declName.components.contains `Internal then continue
    unless ← isAboutReasoning c.declName do found := found.push c.declName
  -- What `simp` puts together from many theorems is no reason that anybody would give. What a library has words for is one.
  let (known, others) := found.partition fun c => (citedFact? env c).isSome
  return if others.size > 2 then known else found

/-- Why the sentences of an explanation hold, from the proofs that Lean found when it read them -/
private def whyOf (declName : Name) (step : ExtractedStep) : IO (Array (String × Array PlannedStep × Array Name)) :=
  (step.generatedProofs.filter (·.isOfPassage)).filterMapM fun (one : DetailProof) => do
    let { sentence, lctx, found, .. } := one
    let some proof := provedIn? found | return none
    if proof.hasExprMVar || proof.hasSorry then return none
    let words : MetaM (Array PlannedStep) := do
      -- "b is even" can be shown as "2 divides b", and that is only another way to write it.
      let inner := (rewrittenProof? (← Core.betaReduce proof)).getD proof
      let steps ← proofInWords declName step.span (← instantiateMVars (← inferType proof)) proof
      if !steps.isEmpty || inner == proof then return steps
      proofInWords declName step.span (← instantiateMVars (← inferType inner)) inner
    -- If there are no words for the steps, what the theorems in them say is still worth reading.
    let attempt {α} [EmptyCollection α] (act : MetaM α) : IO α := try step.ctx.runMetaM lctx act catch _ => return {}
    return some (sentence, ← attempt words, ← attempt do theoremsIn declName (← instantiateMVars (← inferType proof)) proof)

private partial def partsOf (e : Expr) : Array Expr := match e.consumeMData.and? with
  | some (p, q) => partsOf p ++ partsOf q
  | none => #[e.consumeMData]

/-- Whether the explanation of a sentence can take its place: the sentence does nothing but to claim something, and the explanation claims all of that. What else
a sentence can do, such as to name something or to give a reason, would be lost, so the syntax of the sentence decides and not what Lean has made of it. -/
private def isCoveredByPassage (step : ExtractedStep) : MetaM Bool := do
  let some claims := step.onlyClaims? | return false
  let wanted ← claims.flatMapM conjunctsOf
  let claimed ← (shownProofs step).flatMapM fun (one : DetailProof) => one.claims.flatMapM conjunctsOf
  return !wanted.isEmpty && wanted.all fun p => claimed.any (·.eqv p)
where conjunctsOf (e : Expr) : MetaM (Array Expr) := return partsOf (← instantiateMVars e)

/-- What a sentence leaves to the reader. If all that was recorded for it is one claim, the proof that was found still has its parts: what a definition asks for, and why each of that holds. They are read like the proof of any other term. -/
private def detailsOf (declName : Name) (step : ExtractedStep) : IO (Array PlannedStep × Array Name) := do
  if step.detailsOnDemand?.isSome || step.generatedChildren.size > 1 || step.generatedChildren.any (!·.children.isEmpty) || !step.children.isEmpty || step.hasSorry then return (#[], #[])
  if step.generatedProofs.any (·.isOfPassage) then return (#[], #[])
  let some proof := step.assignedExpr? | return (#[], #[])
  let some before := step.goalsBefore.head?.bind step.mctxBefore.findDecl? | return (#[], #[])
  ({ step.ctx with mctx := step.mctxAfter }).runMetaM before.lctx do
    let proof ← instantiateMVars proof
    let made := extractHaveProof? proof
    if made.isNone && !step.goalsAfter.isEmpty && step.goalsAfter.length ≥ step.goalsBefore.length then return (#[], #[])
    let proof := made.getD proof
    if proof.hasExprMVar then return (#[], #[])
    let claim ← instantiateMVars (← if made.isSome then inferType proof else pure before.type)
    -- "This is a contradiction" is about that, and not about what was to be shown.
    let (claim, proof) := match proof.consumeMData.getAppFnArgs with
      | (``False.elim, #[_, inner]) => (mkConst ``False, inner)
      | _ => (claim, proof)
    unless ← isRecorded step claim do return (#[], #[])
    let steps ← try proofInWords declName step.span claim proof catch _ => pure #[]
    return (steps, ← theoremsIn declName claim proof)

/-- A step that leaves one goal, if it shows the goal in part, argues by contradiction, or changes
nothing that a reader sees. -/
private def planOneGoal (step : ExtractedStep) :
    IO (Option (Array (Move Formula Reason))) := do
  let [goal] := step.newGoals | return none
  let some proof := step.assignedExpr? | return none
  let some before := step.goalsBefore.head?.bind step.mctxBefore.findDecl? | return none
  let some after := step.mctxAfter.findDecl? goal | return none
  ({ step.ctx with mctx := step.mctxAfter }).runMetaM before.lctx do
    let (old, new) := (← instantiateMVars before.type, ← instantiateMVars after.type)
    let added : Array LocalDecl := newlyIntroducedDeclsPlan before.lctx after.lctx
    let news : Array LocalDecl ← added.filterM fun (d : LocalDecl) => return (← isClass? d.type).isNone
    if ← contraposes proof.consumeMData.headBeta old then if let some d := after.lctx.lastDecl then
      let (assumed, left) ← withLCtx after.lctx after.localInstances do
        return (← Formula.of (← instantiateMVars d.type), ← Formula.of new)
      return some #[Move.suppose assumed, Move.reduce left {}]
    if let .forallE _ p q _ := old.consumeMData then
      if ← pure !q.hasLooseBVars <&&> isProp p <&&> turnsAround proof.consumeMData.headBeta.getAppArgs p q then
        return some #[Move.contrapose (← withLCtx after.lctx after.localInstances <| Formula.of new)]
    if let (``Iff, #[p, q]) := old.consumeMData.getAppFnArgs then
      if ← negatesBoth proof.consumeMData.headBeta.getAppArgs p q then return some #[.reduce (← Formula.of new) {}]
    if new.consumeMData.isFalse && !old.consumeMData.isFalse then if let #[d] := news then
      if ← isProp d.type then
        return some #[.suppose (← withLCtx after.lctx after.localInstances <| Formula.of d.type)]
    -- `rename_i`, `classical` and `clear` are about names and instances.
    if ← pure news.isEmpty <&&> (pure (old == new) <||> readsTheSame old new) then
      if ← keepsFacts before.lctx after.lctx then return some #[]
    if let (``False.elim, #[_, inner]) := proof.consumeMData.getAppFnArgs then
      if inner.consumeMData.getAppFn.isMVar then return some #[.reduce (← Formula.of new) {}]
    if [``Classical.byContradiction, ``Decidable.byContradiction].any proof.consumeMData.isAppOf then
      if news.isEmpty then return some #[.reduce (← Formula.of new) {}]
    if (proof.find? fun e => substitutions.any e.isAppOf).isSome then
      if let some moves ← substituting proof before.lctx after new then return some moves
      if let some moves ← replacing before.lctx after old new then return some moves
    -- `intro` by itself also says which definition it unfolds.
    return none
where
  /-- `contrapose h`: from "not q implies not p" and `h : p` follows `q`. The new `h` is an assumption. It does
  not follow from the old one, although it has the same name. -/
  contraposes (proof q : Expr) : MetaM Bool := do
    let some h := proof.getAppArgs.back? | return false
    if !h.isFVar || !(← isProof h) then return false
    turnsAround proof.getAppArgs.pop (← inferType h) q
  /-- Whether one of these proofs says "not p if and only if not q". -/
  negatesBoth (proofs : Array Expr) (p q : Expr) : MetaM Bool :=
    proofs.anyM fun a => do
      if !(← isProof a) then return false
      let (``Iff, #[x, y]) := (← instantiateMVars (← inferType a)).consumeMData.getAppFnArgs | return false
      isContrary x p <&&> isContrary y q
  /-- Whether one of these proofs says that "not q" implies "not p". -/
  turnsAround (proofs : Array Expr) (p q : Expr) : MetaM Bool :=
    proofs.anyM fun a => do
      if !(← isProof a) then return false
      isContrapositive (← instantiateMVars (← inferType a)) p q
  /-- `rintro rfl` uses an assumption `x = a` at once, so that is the only place where it can be seen. -/
  substituting (proof : Expr) (lctx : LocalContext) (after : MetavarDecl) (new : Expr) : MetaM (Option (Array (Move Formula Reason))) := do
    if !proof.consumeMData.isLambda then return none
    lambdaTelescope proof.consumeMData fun xs body => do
      if !substitutions.any body.consumeMData.headBeta.isAppOf then return none
      withLCtx (← withReadableNames (← getLCtx)) (← getLocalInstances) do
        let decls ← xs.mapM (·.fvarId!.getDecl)
        let equations := decls.filter (·.type.isAppOfArity ``Eq 3)
        let isNamed (d : LocalDecl) := decls.any (·.userName == d.userName) || lctx.usesUserName d.userName
        if equations.isEmpty || !(newlyIntroducedDeclsPlan lctx after.lctx).all isNamed then return none
        let goal ← withLCtx after.lctx after.localInstances <| Formula.of new
        return some ((← introMoves decls false).push (.reduce goal {} (← equations.mapM (Formula.of ·.type))))
  /-- `subst` replaces a variable by what it is equal to, in the goal and in the facts. -/
  replacing (lctx : LocalContext) (after : MetavarDecl) (old new : Expr) : MetaM (Option (Array (Move Formula Reason))) := do
    let gone := lctx.foldl (init := #[]) fun out d =>
      if d.isImplementationDetail || after.lctx.contains d.fvarId then out else out.push d
    if gone.isEmpty || !gone.any (fun d => !after.lctx.usesUserName d.userName) then return none
    let isEquation (d : LocalDecl) := d.type.isAppOfArity ``Eq 3
    let equations := gone.filter fun d => isEquation d && !after.lctx.usesUserName d.userName
    if equations.isEmpty then return none
    let facts ← equations.mapM (Formula.of ·.type)
    if old != new then return some #[.reduce (← withLCtx after.lctx after.localInstances <| Formula.of new) {} facts]
    let changed ← after.lctx.foldlM (init := #[]) fun out d => do
      let some before := gone.find? (·.userName == d.userName) | return out
      if !(← isProp before.type) then return out
      return out.push (← Formula.of before.type, ← withLCtx after.lctx after.localInstances <| Formula.of d.type)
    if changed.isEmpty then return some #[]
    return some #[.claim (changed.map (·.2)) (facts ++ changed.map (·.1)) {} .plain (closes := false)]
  /-- Every fact that is there afterwards was there before. -/
  keepsFacts (before after : LocalContext) : MetaM Bool :=
    after.allM fun d => do
      if d.isImplementationDetail then return true
      let some old := before.find? d.fvarId | return (← isClass? d.type).isSome
      return (← instantiateMVars old.type) == (← instantiateMVars d.type)

/-- The theorems that a rewriting uses. An error in reading them ends the step, which is then shown as Lean:
a step without its reason would look as if it needed none. -/
private def rewritingReason (declName : Name) (proof new : Expr) : MetaM Reason := do
  let theorems : Array Citation ← (← supportOf (← instantiateMVars proof)).filterMapM fun (used : Expr) => do
    if used.getAppFn.constName?.any rewritingLemmas.contains then return none
    let some citation ← cite? declName used new | return none
    return if isTidying new (← instantiateMVars (← inferType used)) then none else some citation
  let theorems := theorems.foldl (init := #[]) fun (out : Array Citation) (c : Citation) =>
    if out.any (·.declName == c.declName) then out else out.push c
  return { theorems }

/-- `push Not` and others that only write the goal in a different way. -/
private def planRewritten (declName : Name) (step : ExtractedStep) :
    IO (Option (Array (Move Formula Reason))) := do
  let [goal] := step.newGoals | return none
  let some proof := step.assignedExpr? | return none
  let some before := step.goalsBefore.head?.bind step.mctxBefore.findDecl? | return none
  let some after := step.mctxAfter.findDecl? goal | return none
  ({ step.ctx with mctx := step.mctxAfter }).runMetaM before.lctx do
    let (``Eq.mpr, #[_, _, _, rest]) := (← instantiateMVars proof).consumeMData.getAppFnArgs | return none
    if rest.consumeMData != Expr.mvar goal then return none
    let new ← instantiateMVars after.type
    return some #[.reduce (← Formula.of new) (← rewritingReason declName proof new)]

/-- What `rw … at *`, `simp at h` or `push_neg at h` left: the facts that say something else now, and
the goal if it changed. `none` if the step did anything else. -/
private def planRestated (declName : Name) (step : ExtractedStep) :
    IO (Option (Array (Move Formula Reason))) := do
  let [goal] := step.newGoals | return none
  let some proof := step.assignedExpr? | return none
  let some before := step.goalsBefore.head?.bind step.mctxBefore.findDecl? | return none
  let some after := step.mctxAfter.findDecl? goal | return none
  ({ step.ctx with mctx := step.mctxAfter }).runMetaM before.lctx do
    let formula (e : Expr) : MetaM Formula := withLCtx after.lctx after.localInstances <| Formula.of e
    let mut (was, is) : Array Formula × Array Formula := (#[], #[])
    for d in after.lctx do
      if d.isImplementationDetail then continue
      -- A fact that says the same by definition is still the same one to Lean.
      let same? := before.lctx.find? d.fvarId
      let some old := same? <|> before.lctx.findFromUserName? d.userName | return none
      if same?.isNone && after.lctx.contains old.fvarId then return none
      -- An object between the facts can get a new identity, too.
      if !(← isProp old.type) then if d.value? == old.value? then continue else return none
      let (oldType, type) := (← instantiateMVars old.type, ← instantiateMVars d.type)
      if oldType != type then (was, is) := (was.push (← Formula.of oldType), is.push (← formula type))
    let (old, new) := (← instantiateMVars before.type, ← instantiateMVars after.type)
    if is.isEmpty then return none
    let reason ← rewritingReason declName proof new
    -- "Since b ∈ B and b = a": the rewriting can use other facts.
    let used := (← supportOf (← instantiateMVars proof)).filterMap fun (e : Expr) => e.fvarId?.bind before.lctx.find?
    let used : Array LocalDecl ← used.filterM fun (d : LocalDecl) => return after.lctx.contains d.fvarId && !d.isImplementationDetail && (← isProp d.type)
    was := was ++ (← used.mapM fun (d : LocalDecl) => do Formula.of (← instantiateMVars d.type))
    let facts : Move Formula Reason := .claim is was reason .plain (closes := false)
    if ← pure (old == new) <||> readsTheSame old new then return some #[facts]
    return some #[facts, .reduce (← formula new) {}]

/-- `let x := a` and `set x := a with h` give a name to something. -/
private def defines? (introduced : Array LocalDecl) : MetaM (Option (Move Formula Reason)) := do
  let some x := introduced[0]? | return none
  let some value := x.value? | return none
  if (← isProp x.type) || x.type.isSort then return none
  let equation ← mkEq x.toExpr value
  if !(← (introduced.extract 1).allM fun h => withReducible (isDefEq h.type equation)) then return none
  return some <| .obtain #[← Formula.of x.toExpr] #[← Formula.of equation] #[] {}

/-- `∀ a b, P a b` with the names that the proof gives them. -/
private def namedAs : List Name → Expr → Expr
  | x :: xs, .forallE _ d b bi => .forallE x d (namedAs xs b) bi
  | _, e => e

/-- Whether `value` is only what the `property` that it has determines: in "there is a c with n + 1 = 2c", that is a name that is there already, 0 or 1, or the quotient
`(n + 1) / 2` of something that an equation in the property speaks of. A sum such as `k + m` is an idea, and so are 42 and the middle of a and b. A reader has to be told. -/
private def isDetermined (env : Environment) (property value : Expr) : Bool :=
  let e := value.consumeMData
  let isNumber (e : Expr) := e.nat?.isSome || e.int?.isSome
  let isSmall := e.nat?.any (· ≤ 1) || e.int?.any fun n => n.natAbs ≤ 1
  let rec whole (e : Expr) : Nat → Expr
    | 0 => e
    | n + 1 => if (e.isAppOfArity ``HSub.hSub 6 || e.isAppOfArity ``HAdd.hAdd 6) && isNumber e.appArg! then whole e.appFn!.appArg! n else e
  let isQuotient := e.isAppOfArity ``HDiv.hDiv 6 &&
    let x := e.appFn!.appArg!
    let isInEquation (x : Expr) := (property.find? fun e => e.isAppOfArity ``Eq 3 && (e.find? (· == x)).isSome).isSome
    !isNumber x && [x, whole x 4].any isInEquation
  e.isFVar || e.isBVar || e.isMVar || isSmall || isQuotient || e.constName?.any (isOfLibrary env)

/-- Whether a step is that `0 < 2`, or something else that is only about numbers and that Lean computes -/
private def isComputation (step : PlannedStep) : Bool :=
  match step.action with
  | .move (.claim #[claim] #[] { method? := some method, theorems := #[], .. } _ _) => method.name == "computation" && !claim.expr.hasFVar && step.children.isEmpty
  | _ => false

/-- `have : P := …` by one of Distill's own theorems, which is there so that the next tactic finds it -/
private def isForAutomation (step : ExtractedStep) : Bool :=
  (step.haveDecl?.any fun decl => decl.isOfKind ``Parser.Term.letIdDecl && !decl[0][0].isIdent) && step.usedConstants.any (isFromDistill step.ctx.env)

/-- A proof with what `let c := a + b` and `have c := a + b` stand for in the place of `c`. Each part is gone through once, also if it occurs in many places. -/
private partial def withoutNames (proof : Expr) : Expr := (go proof).run' {}
where
  go (e : Expr) : StateM (Std.HashMap Expr Expr) Expr := do
    if let some known := (← get)[e]? then return known
    let r ← match e with
      | .letE _ _ value body _ => go (body.instantiate1 value)
      | .app f a => if e.isHeadBetaTarget then go e.headBeta else pure (e.updateApp! (← go f) (← go a))
      | .lam _ t b _ => pure (e.updateLambdaE! (← go t) (← go b))
      | .forallE _ t b _ => pure (e.updateForallE! (← go t) (← go b))
      | .mdata _ b => pure (e.updateMData! (← go b))
      | .proj _ _ b => pure (e.updateProj! (← go b))
      | _ => pure e
    modify (·.insert e r)
    return r

/-- Whether a proof has an idea in it: a new object, which the claim does not determine -/
private def hasIdea (env : Environment) (proof : Expr) : Bool :=
  ((withoutNames proof).find? fun e => e.isAppOfArity ``Exists.intro 4 && !isDetermined env (e.getArg! 1) (e.getArg! 2)).isSome

/-- Whether these steps only say in other words what is known: they take facts apart, unfold definitions, look at the cases of a fact, and put the parts together,
and there is no idea in them, which is a claim of the author or a new object. This is what a sentence such as "Then x ∈ B" leaves out, and what Distill looks for when it reads
one. So the claim is one step, and these are its details. -/
private partial def onlyRearrange (steps : Array PlannedStep) (fuel : Nat := 24) : Bool :=
  (count? steps fuel).isSome
where
  count? (steps : Array PlannedStep) (fuel : Nat) : Option Nat :=
    steps.foldlM (init := fuel) fun fuel step => do
      let fuel + 1 := fuel | none
      guard (step.sourceMode == .lean && !step.isAdmitted && step.block?.isNone && !saysClaim step)
      match step.action with
      | .move (.introduce items) => guard (items.all fun | .fact _ | .member _ => true | _ => false)
      -- What is no idea about an object is for `hasIdea`, which knows what the object is for.
      | .move (.witness ..) => pure ()
      | .move (.claim ..) | .move (.reduce ..) | .move (.prove ..) | .move (.split ..) | .move (.cases ..) | .move (.case ..) | .move (.obtain ..)
      | .move (.suppose _) | .move (.contradiction ..) | .move .done | .branch _ => pure ()
      | _ => none
      count? step.groupedChildren (← count? step.children fuel)
  /-- `have h : P := …` is a claim that somebody wants to be read. `have : P`, which has no name, is often there for `omega`, and it is no claim if it holds by one of
  the lemmas that Distill has for that. -/
  saysClaim (step : PlannedStep) : Bool := step.primaryStep?.any fun written => written.states?.isSome && !isForAutomation written

/-- Whether these steps only name the parts that the last one puts together, as `⟨hxA, hxB⟩` does for x ∈ A ∩ B. A part by arithmetic is a step, and so is one that
takes two facts, such as x ∈ A from C ⊆ A and x ∈ C. -/
private partial def onlyPutTogether (steps : Array PlannedStep) : Bool :=
  onlyRearrange steps && steps.all fun step => match step.action with
    | .move (.claim _ facts reason ..) => facts.size ≤ 1 && reason.method?.isNone && reason.theorems.isEmpty && onlyPutTogether step.children
    | .move (.prove ..) => onlyPutTogether step.children
    | _ => false

/-- The one method that these steps name, if they name the same one -/
private partial def methodsOf (steps : Array PlannedStep) : Array Method :=
  steps.foldl (init := #[]) fun out step =>
    let own := match step.action with
      | .move (.claim _ _ reason ..) | .move (.contradiction _ reason) => reason.method?.toArray
      | _ => #[]
    (own ++ methodsOf step.children).foldl (init := out) fun out m => if out.any (·.name == m.name) then out else out.push m

/-- The theorems that these steps name -/
private partial def theoremsNamedIn (steps : Array PlannedStep) : Array Name :=
  steps.flatMap fun step =>
    (match step.action with | .move m => m.reasons.flatMap (·.theorems.map (·.declName)) | _ => #[]) ++ theoremsNamedIn step.children ++ theoremsNamedIn step.groupedChildren

/-- Whether these steps cite a theorem, so that they are told and not put into one sentence. Such a sentence could leave the theorem out, or give what it says for a known fact, or
say "by T" where T is the reason for one part: each of these has happened. How to reason, and Distill's own lemmas, which are its search, are no theorems to cite. -/
private def citesTheorem (reason : Reason) (steps : Array PlannedStep) : MetaM Bool :=
  -- What a rewriting step uses is only in the proof, and not in its words.
  (theoremsNamedIn steps ++ reason.theorems.map (·.declName)).anyM fun c => return !isFromDistill (← getEnv) c && !(← isAboutReasoning c)

/-- Whether these steps look at the cases of something -/
private partial def hasCases (steps : Array PlannedStep) : Bool :=
  steps.any fun step => step.action matches .move (.cases ..) | .move (.case ..) || hasCases step.children

/-- Whether these steps take an object from a fact, or name one -/
private partial def findsObjects (steps : Array PlannedStep) : Bool :=
  steps.any fun step => step.action matches .move (.obtain ..) | .move (.witness ..) || findsObjects step.children

/-- Why a claim holds whose proof only rearranges what is known. That logic is used for it says nothing, and neither do Distill's own lemmas. -/
private def reasonForAll (reason : Reason) (steps : Array PlannedStep) (isSearch := true) : MetaM Reason := do
  let theorems ← reason.theorems.filterM fun c => return !(← isAboutReasoning c.declName)
  -- "By simplification" is about how the facts are written. Somebody who reads that looks for a `simp` that does all of it.
  let isNews (m : Method) := m.name != "simplification"
  -- Arithmetic finds no object: "by arithmetic, we can choose a such that x = 2a" would send the reader looking for something else.
  let method? := if findsObjects steps then none else reason.method?.filter isNews <|> match (methodsOf steps).filter isNews with
    -- At the end of a search, the tactic has found all of it. In a claim with several steps it is the reason of one of them.
    | #[one] => if isSearch && theorems.isEmpty && reason.definition?.isNone then some one else none
    | _ => none
  return { reason with theorems, method? }

/-- Steps as the details of one that says what they show -/
private partial def asDetails (steps : Array PlannedStep) : Array PlannedStep :=
  steps.map fun step => { step with
    origin := .generated, folded := true, children := asDetails step.children, groupedChildren := asDetails step.groupedChildren }

/-- `simp only` or `dsimp only` -/
private def isSimpOnly (stx : Syntax) : Bool :=
  (stx.isOfKind ``Parser.Tactic.simp || stx.isOfKind ``Parser.Tactic.dsimp) && !stx[3].isNone

/-- The steps from the `i`th one on, if they are the search for one claim: facts and the goal are written in another way, and then a tactic closes the goal. That is one
sentence. What a tactic does to get ready is a detail of it. -/
private def closingSearch? (declName : Name) (steps : Array ExtractedStep) (i : Nat) (plan : ExtractedStep → IO (Array PlannedStep)) : IO (Option PlannedStep) := do
  let rest := steps.extract i
  let (some first, some last) := (rest[0]?, rest.back?) | return none
  let getsReady (s : ExtractedStep) : Bool := s.sourceMode == .lean && s.goalsAfter.length == s.goalsBefore.length &&
    (isSimpOnly s.stx || s.stx.isOfKind ``Parser.Tactic.tacticExfalso || isForAutomation s)
  unless rest.size ≥ 2 && rest.pop.all getsReady && last.sourceMode == .lean && last.goalsAfter.length + 1 == last.goalsBefore.length do return none
  unless rest.all (!·.hasSorry) && (methodExplaining? last.ctx.env last.stxKind).isSome do return none
  let some g := first.goalsBefore.head? | return none
  let some goal := first.mctxBefore.findDecl? g | return none
  let details ← rest.flatMapM plan
  let action? ← ({ last.ctx with mctx := last.mctxAfter }).runMetaM goal.lctx do
    let proof ← instantiateMVars (.mvar g)
    if proof.hasExprMVar then return none
    let claim ← instantiateMVars goal.type
    let (facts, reason) ← analyzeProofTerm declName goal.lctx claim proof
    if ← citesTheorem reason details then return none
    let reason ← reasonForAll reason details
    -- There is something that this rests on, and the steps say what.
    if facts.isEmpty && reason.isNone then return none
    return some (closingMove (← Formula.of claim) (← facts.mapM (Formula.of ·)) reason, claim)
  let some (move, claim) := action? | return none
  -- That something is written out for the tactic, by a definition or a lemma that is named in full, is how Distill writes a step. That tells a reader nothing. That a fact of
  -- the author's is used does.
  let isNews := rest.pop.any fun s => (s.stx.find? fun part => part.isIdent && (`Distill).isPrefixOf part.getId).isNone
  return some {
    idx := first.idx, action := .move move, sourceMode := .lean, spans := rest.map (·.span)
    source := .written ("\n".intercalate (rest.toList.map (·.rawSource))), primaryStep? := some (first.andThen last)
    details := if isNews then asDetails details else #[], concludes? := some claim, admittedDeps := rest.foldl (init := #[]) (mergeNatDeps · ·.admittedDeps) }

/-- The fact that is known after `last` and not before `first`, if nothing else has changed: the same goal, about objects with the same names, of which the same is known. Then
these steps show that the fact can be supposed without loss of generality, in whatever way. -/
private def newFact? (first last : ExtractedStep) : IO (Option Formula) := do
  let (some before, some after) := (first.goalsBefore.head?.bind first.mctxBefore.findDecl?, last.goalsAfter.head?.bind last.mctxAfter.findDecl?) | return none
  unless first.goalsBefore.length == last.goalsAfter.length do return none
  let decls (d : MetavarDecl) := (d.lctx.decls.toArray.filterMap id).filter (!·.isImplementationDetail)
  let some new := (decls after).back? | return none
  ({ last.ctx with mctx := last.mctxAfter }).runMetaM after.lctx do
    unless ← isProp new.type do return none
    let old := decls before
    let mut (xs, ys) := (#[], #[])
    for d in (decls after).pop do
      if before.lctx.contains d.fvarId then continue
      let some o := old.findRev? fun (o : LocalDecl) => o.userName == d.userName | return none
      unless ← withReducible (isDefEq d.type ((← instantiateMVars o.type).replaceFVars xs ys)) do return none
      xs := xs.push o.toExpr
      ys := ys.push d.toExpr
    -- It is about objects that have been exchanged, or this is only a fact.
    unless xs != ys && (← withReducible (isDefEq after.type ((← instantiateMVars before.type).replaceFVars xs ys))) do return none
    -- A fact that speaks of others, wherever in it, is no case that is as good as any. It is the hypothesis of an induction, or the choice of the smallest. So is one that says the
    -- goal for another object.
    let fact ← Formula.of new.type
    let isBinder (e : Expr) := match e with
      | .lam .. => true
      | .forallE _ _ b _ => b.hasLooseBVars
      | _ => false
    let isAboutOthers := (fact.expr.find? isBinder).isSome
    let others ← ys.mapM fun y => do mkFreshExprMVar (← inferType y)
    let saysGoal ← withReducible (isDefEq new.type ((← instantiateMVars after.type).replaceFVars ys others))
    if (isAboutOthers || saysGoal) && !(← saysSmallest fact) then return none
    return some fact

/-- Whether a step adds no fact. What it does otherwise is for the steps after it. -/
private def addsNoFact (step : ExtractedStep) : Bool := Id.run do
  let some before := step.goalsBefore.head?.bind step.mctxBefore.findDecl? | return true
  let some after := step.goalsAfter.head?.bind step.mctxAfter.findDecl? | return true
  return after.lctx.all fun d => before.lctx.contains d.fvarId

/-- Whether all that a step adds is a fact `G → P`, where `G` is the goal that the step `last` has begun with, and `P` the goal of this one, perhaps under more hypotheses: the case
that is supposed is enough for the others. -/
private def saysOtherCase (step last : ExtractedStep) : IO Bool := do
  let (some before, some after) := (step.goalsBefore.head?.bind step.mctxBefore.findDecl?, step.goalsAfter.head?.bind step.mctxAfter.findDecl?) | return false
  let some goal := last.goalsBefore.head?.bind last.mctxBefore.findDecl? | return false
  let new := after.lctx.foldl (init := #[]) fun new d => if before.lctx.contains d.fvarId then new else new.push d
  let #[new] := new | return false
  ({ last.ctx with mctx := last.mctxBefore }).runMetaM after.lctx do
    let .forallE _ general rest _ := (← instantiateMVars new.type).consumeMData | return false
    unless !rest.hasLooseBVars && (← withReducible (isDefEq general goal.type)) do return false
    let shown ← instantiateMVars before.type
    let mut left := rest
    for _ in [0 : rest.getForallArity] do
      if ← withReducible (isDefEq left shown) then return true
      let .forallE _ _ next _ := left.consumeMData | return false
      if next.hasLooseBVars then return false
      left := next
    withReducible (isDefEq left shown)

/-- "Without loss of generality, suppose that a ≤ b", if the steps from the `i`th one do that. Also returns how many steps these are. -/
private def withoutLoss? (steps : Array ExtractedStep) (i : Nat) (plan : ExtractedStep → IO (Array PlannedStep)) : IO (Option (PlannedStep × Nat)) := do
  let some first := steps[i]? | return none
  -- It begins with why the other case follows.
  unless first.sourceMode == .lean && first.stx.isOfKind ``Parser.Tactic.tacticHave__ && first.goalsAfter.length == first.goalsBefore.length do return none
  for n in [2:7] do
    let some last := steps[i + n - 1]? | return none
    unless last.sourceMode == .lean && last.stx.isOfKind ``Parser.Tactic.intro do continue
    let some fact ← (try newFact? first last catch _ => pure none) | return none
    let all := steps.extract i (i + n)
    let facts := all.pop.filter (!addsNoFact ·)
    -- "If P holds whenever a ≤ b, then it holds also if a > b" is no claim for a reader, and its proof is the detail. Everything else that is shown on the way is a claim, and told
    -- as one. What is not proved of it is told in its place.
    let whys ← facts.filterM (saysOtherCase · last)
    let isWhy (step : ExtractedStep) := whys.any (·.idx == step.idx)
    unless !whys.isEmpty && all.all fun step => !step.hasSorry || isWhy step do return none
    let isSmallest ← try last.ctx.runMetaM fact.lctx (saysSmallest fact) catch _ => pure false
    let why ← facts.flatMapM fun step => do
      let planned ← plan step
      if !isWhy step then return planned
      -- That there is a smallest solution, if they are bounded from below, needs no proof.
      if isSmallest && facts.size > 1 && !step.hasSorry then return #[]
      return planned.flatMap fun step =>
        let inside := if step.children.isEmpty then step.details else step.children
        if inside.isEmpty then #[step] else inside
    return some ({
      idx := first.idx, action := .move (.wlog fact), sourceMode := .lean, spans := all.map (·.span)
      source := .written ("\n".intercalate (all.toList.map (·.rawSource))), primaryStep? := some (first.andThen last)
      details := why.map fun step => { step with origin := .generated, folded := true }
      isAdmitted := all.any (·.hasSorry), admittedDeps := all.foldl (init := #[]) (mergeNatDeps · ·.admittedDeps) }, n)
  return none

/-- Plan steps one after the other. One that has nothing to say, such as `obtain ⟨h1, h2⟩ := h` after "x ∈ A and x ∈ B", belongs to the sentence after it, or to
the last one. So every line of a proof belongs to a sentence, and one that does not is a mistake that the page shows. -/
private def planInOrder (declName : Name) (steps : Array ExtractedStep) (plan : ExtractedStep → IO (Array PlannedStep)) : IO (Array PlannedStep) := do
  let mut out : Array PlannedStep := #[]
  let mut silent : Array ExtractedStep := #[]
  let mut skip := 0
  for step in steps, i in [0:steps.size] do
    if skip > 0 then
      skip := skip - 1
      continue
    let planned ← if let some (reduced, count) ← withoutLoss? steps i plan then
        skip := count - 1
        pure #[reduced]
      else if let some closing ← closingSearch? declName steps i plan then
        skip := steps.size
        pure #[closing]
      else plan step
    -- A tactic that fails leaves the goals as they were, and is a part of no sentence.
    if planned.isEmpty && step.sourceMode == .lean && step.goalsAfter != step.goalsBefore then silent := silent.push step
    if let some first := planned[0]? then
      let whole := if first.sourceMode != .lean then first else silent.foldr (init := first) fun before first =>
        { first with spans := #[before.span] ++ first.spans, source := .both (.written before.rawSource) first.source }
      out := out ++ planned.set! 0 whole
      silent := #[]
  if let some last := out.back? then if last.sourceMode == .lean then
    out := out.pop.push <| silent.foldl (init := last) fun last after =>
      { last with spans := last.spans.push after.span, source := .both last.source (.written after.rawSource) }
  return out

mutual

/-- Plan a step, or show it as it is if that fails: one step must not hide the others. -/
private partial def planStep (declName : Name) (step : ExtractedStep) : IO (Array PlannedStep) := do
  try
    let steps ← fillBlocks (← planKnownStep declName (← withDetailsIfUnsaid declName step))
    if (← usesRecursion step) && !steps.any saysInduction then return #[asLean]
    -- What `t` and `s` do in `t <;> s` says more than what their proof uses, if it is not one method. But a case can have a step
    -- in it that nothing explains, and then the whole says more.
    unless steps.all fun p => p.isExplained && usesMethod p do
      if let some parts ← planParts then if countUnexplained parts ≤ countUnexplained steps then return parts
    let #[one] := steps | return steps
    if !one.trace.isEmpty then return steps
    return #[{ one with trace := ← try traceStep declName step one catch _ => pure #[] }]
  catch _ => return #[asLean]
where
  usesMethod (step : PlannedStep) : Bool := match step.action with
    | .move m => m.reasons.any (·.method?.isSome)
    | _ => false
  asLean : PlannedStep := {
    idx := step.idx, action := .opaque false (step.goalsBefore.head?.bind (goalFormula? step.mctxBefore))
    sourceMode := step.sourceMode, spans := #[step.span], source := .written step.rawSource
    primaryStep? := some step, admittedDeps := step.admittedDeps, isAdmitted := step.hasSorry }
  /-- Plan the tactics that made a part of a term where the term itself has no explanation. -/
  fillBlocks (steps : Array PlannedStep) : IO (Array PlannedStep) :=
    steps.flatMapM fun p => do
      let children ← fillBlocks p.children
      let some goal := p.block? | do
        -- A part that stays as it is does not need its claim twice.
        if let (.move (.prove ..), some _, #[{ action := .opaque .., .. }]) := (p.action, p.children[0]?.bind (·.block?), children) then
          return children
        return #[{ p with children }]
      let block := step.stepsFor goal
      if block.isEmpty then return children
      let planned ← block.flatMapM (planStep declName)
      return if countUnexplained planned < countUnexplained children then planned else children
  /-- `t <;> s` as `t` and then `s` for each goal, if there are words for all of that. -/
  planParts : IO (Option (Array PlannedStep)) := do
    let some first := step.parts[0]? | return none
    let rest := step.parts.extract 1
    let goals := first.newGoals
    if rest.map (·.goalsBefore.head?) != goals.toArray.map some then return none
    let mut planned ← planStep declName first
    for s in rest do
      let steps ← planStep declName s
      if goals.length == 1 then planned := planned ++ steps else
        -- What `s` leaves belongs to the steps after this one.
        if !s.newGoals.isEmpty then return none
        let target? := s.goalsBefore.head?.bind (goalFormula? s.mctxBefore)
        planned := planned.push { asLean with action := .branch target?, primaryStep? := some s, source := .written s!"· {s.rawSource}", children := steps }
    return if planned.all (·.isExplained) then some planned else none
  /-- To use the theorem itself is only right in an induction, so that has to be said. -/
  usesRecursion (step : ExtractedStep) : IO Bool := do
    if step.sourceMode == .english then return false
    let some goal := step.goalsBefore.head?.bind step.mctxBefore.findDecl? | return false
    return step.assignedExpr?.any fun e => (e.find? fun e =>
      e.isFVar && (goal.lctx.find? e.fvarId!).any (·.isAuxDecl)).isSome
  saysInduction (step : PlannedStep) : Bool := step.action matches .move (.induct ..)

/-- Classify one atomic `ExtractedStep` into zero or more `PlannedStep`s based on its goal
delta, introduced local declarations, and elaborated proof term. -/
private partial def planKnownStep (declName : Name) (step : ExtractedStep) : IO (Array PlannedStep) := do
  let raw := step.rawSource.trimAscii.toString
  let mkStep (action : PlannedAction) (children : Array PlannedStep := #[])
      (sourceMode : StepSourceMode := .lean)
      (generatedChildren : Array InteractiveStep := step.generatedChildren)
      (concludes? : Option Expr := none)
      (isTrivialConclude : Bool := false) (branches : Array Branch := #[]) : PlannedStep :=
    let isGap :=
      match action with
      | .move .omit => true
      | _ => false
    let isAdm := step.hasSorry || children.any (·.isAdmitted) || isGap
    {
      idx := step.idx
      action
      sourceMode
      spans := #[step.span]
      source := .written raw
      primaryStep? := some step
      generatedChildren
      children
      branches
      admittedDeps := step.admittedDeps
      concludes?
      isTrivialConclude
      isAdmitted := isAdm
    }
  let ciBefore : ContextInfo := { step.ctx with mctx := step.mctxBefore }
  let ciAfter : ContextInfo := { step.ctx with mctx := step.mctxAfter }
  let env := step.ctx.env
  -- `swap` and `rotate_left` only say which goal comes next, and `skip` does nothing.
  -- `show x ∈ A` can leave the goal, too, but it says something.
  if step.sourceMode != .english && !step.hasSorry && step.goalsBefore.length == step.goalsAfter.length &&
      (step.goalsBefore != step.goalsAfter || !step.hasTermInfo) &&
      step.goalsBefore.all step.goalsAfter.contains then return #[]
  let goalBefore? := step.goalsBefore.head?.bind fun g => step.mctxBefore.findDecl? g
  let target? := step.goalsBefore.head?.bind (goalFormula? step.mctxBefore)
  let goalAfter? := step.goalsAfter.head?.bind fun g => step.mctxAfter.findDecl? g
  let lctxBefore := goalBefore?.map (·.lctx) |>.getD {}
  let lctxAfter := goalAfter?.map (·.lctx) |>.getD lctxBefore
  let planKids : IO (Array PlannedStep) :=
    planInOrder declName step.children (planStep declName)
  if step.sourceMode == .english then
    let act :=
      if step.hasSorry && (raw == "Proof omitted." || raw == "proof omitted.") then .move .omit
      else .english raw
    let justification? ← if step.detailsOnDemand?.isSome then pure none else try justify declName step catch _ => pure none
    let isCovered ← try ({ step.ctx with mctx := step.mctxAfter }).runMetaM {} (isCoveredByPassage step) catch _ => pure false
    let (details, theorems) ← try detailsOf declName step catch _ => pure (#[], #[])
    return #[{ mkStep act (children := ← planKids) (sourceMode := .english) with justification?, details, theorems, why := ← whyOf declName step, isCovered }]
  if !step.children.isEmpty && isBranchContainerKind step.stxKind then
    return #[mkStep (.branch target?) (children := ← planKids)]
  if step.hasSorry && step.children.isEmpty then
    return #[mkStep (.move .omit)]
  -- Several moves of one tactic. Only the first has its source.
  let asSteps (moves : Array (Move Formula Reason)) (branches : Array Branch := #[]) : Array PlannedStep :=
    moves.mapIdx fun i m =>
      let planned := mkStep (.move m) (branches := if i + 1 == moves.size then branches else #[])
        (generatedChildren := if i == 0 then step.generatedChildren else #[])
      if i == 0 then planned else { planned with source := .written "" }
  let asHoles : IO (Option (Array PlannedStep)) := do
    let (some proof, some before) := (step.assignedExpr?, goalBefore?) | return none
    let steps? ← try ciAfter.runMetaM lctxBefore do
        planHoles declName step.span step.newGoals.toArray (← instantiateMVars before.type) proof
      catch _ => pure none
    return steps?.map fun steps => steps.mapIdx fun i planned =>
      let planned := { planned with idx := step.idx, primaryStep? := some step, admittedDeps := step.admittedDeps }
      if i == 0 then { planned with source := .written raw, generatedChildren := step.generatedChildren } else planned
  let mkOpaque := do
    if let some moves ← planRestated declName step then return asSteps moves
    if let some steps ← asHoles then return steps
    if let some moves ← planRewritten declName step then return asSteps moves
    let mut branches : Array Branch := #[]
    if step.goalsAfter.length ≥ step.goalsBefore.length then
      let numNew := max 1 (step.goalsAfter.length - (step.goalsBefore.length - 1))
      for g in step.goalsAfter.take numNew do
        let some goal := goalFormula? step.mctxAfter g | continue
        let mut gives : CaseFacts := {}
        let isSameGoal := target?.any (·.expr == goal.expr)
        if numNew ≥ 2 || isSameGoal then
          let added := newlyIntroducedDeclsPlan lctxBefore goal.lctx
          gives ← try
            ciAfter.runMetaM goal.lctx do
              let (facts, objects) ← added.foldlM (init := (#[], #[])) fun (facts, objects) d => do
                if ← isProp d.type then return (facts.push (← Formula.of d.type), objects)
                return (facts, if hasMadeUpName d then objects else objects.push d.userName)
              return { facts := withoutRepeats facts, objects }
          catch _ => pure {}
        branches := branches.push { goal, gives }
    if let some (aTy, bTy, _, _) := step.assignedExpr?.bind findOrElimInfo? then
      if ← try casesMatchDisjunction ciAfter lctxBefore aTy bTy branches catch _ => pure false then
        let (disjunction, a, b) ← ciAfter.runMetaM lctxBefore do
          return (← Formula.of (mkApp2 (mkConst ``Or) aTy bTy), ← Formula.of aTy, ← Formula.of bTy)
        if branches.all (·.gives.facts.isEmpty) then
          branches := branches.zipWith (fun br f => { br with gives.facts := #[f] }) #[a, b]
        return #[mkStep (.move (.cases disjunction (some branches.size))) (branches := branches)]
    let (facts, reason) ← try
        let (some proof, some before) := (step.assignedExpr?, goalBefore?) | pure (#[], {})
        ciAfter.runMetaM lctxBefore do
          usesOf declName lctxBefore (← instantiateMVars before.type) (← instantiateMVars proof)
      catch _ => pure (#[], {})
    -- Who reads "it suffices to show that P m" has to know where `m` comes from, and nothing here would say it.
    let hasNews := step.goalsAfter.any fun g => (goalFormula? step.mctxAfter g).any fun goal =>
      !step.goalsBefore.contains g && !target?.any (·.same goal) && !(newlyIntroducedDeclsPlan lctxBefore goal.lctx).isEmpty
    let (facts, reason) := if hasNews then (#[], {}) else (facts, reason)
    if let #[one] := branches then if !one.gives.facts.isEmpty && one.gives.objects.isEmpty && target?.any (·.same one.goal) then
      -- The goal stays, and there is something new to know.
      if facts.isEmpty && reason.isNone then branches := #[{ goal := one.goal }]
      else return #[mkStep (.move (.claim one.gives.facts facts reason .plain (closes := false)))]
    return #[mkStep (.opaque false target? facts reason) (branches := branches)]
  -- An instance such as `Decidable p` is not proved, although there can be proofs in it.
  if step.goalsBefore == [termGoal] then
    if let some goal := goalBefore? then
      if !(← ciBefore.runMetaM lctxBefore (isProp goal.type)) then return #[]
  -- A library can say more about its own tactics.
  let word := (raw.takeWhile fun c => c.isAlphanum || c == '_' || c == '\'').toString
  if !(distillStepRenderAttr.getValues env (Name.mkSimple word)).isEmpty then return ← mkOpaque
  if (methodExplaining? env step.stxKind).isNone then
    if let some (moves, branches) ← planCases declName step then return asSteps moves branches
    if let some moves ← planOneGoal step then return asSteps moves
    -- `use x` and `refine ⟨h, ?_⟩` show the goal in part.
    if step.newGoals.length == 1 && step.assignedExpr?.any (startsWithConstructor env) then
      if let some steps ← asHoles then return steps
  if let some method := methodExplaining? env step.stxKind then
    match ← planMethodStep declName step method with
    | some (action, concludes?) => return #[mkStep action (concludes? := concludes?)]
    | none => return ← mkOpaque
  -- Goal closed (`exact` / term proof)
  if step.goalsAfter.length < step.goalsBefore.length || step.goalsAfter.isEmpty then
    let some val := step.assignedExpr? | return ← mkOpaque
    let valClean := val.consumeMData
    -- A tactic that found the proof itself can have used more theorems than a reader can follow.
    if !step.hasTermInfo then
      let some md := goalBefore? | return ← mkOpaque
      let isShort ← try ciAfter.runMetaM lctxBefore do
          return (← analyzeProofTerm declName lctxBefore (← instantiateMVars md.type) val).2.theorems.size.ble 3
        catch _ => pure false
      if !isShort then return ← mkOpaque
    let planViaExpr : IO (Array PlannedStep) :=
      match goalBefore? with
      | some md =>
        try ciAfter.runMetaM lctxBefore <|
          planExprProof env declName step.span md.type valClean step.idx
        catch _ => pure #[]
      | none => pure #[]
    let hasCases ← match goalBefore? with
      | none => pure false
      | some md => try ciAfter.runMetaM lctxBefore do
          if (contradicting? valClean).isSome || (← elimination? valClean).isSome then return true
          return valClean.isAppOfArity ``Exists.intro 4 && (← whnfR (← instantiateMVars md.type)).isAppOf ``Exists
        catch _ => pure false
    if hasCases || valClean.isAppOfArity ``Iff.intro 4 then
      let dec ← planViaExpr
      if !dec.isEmpty then
        return dec.mapIdx fun i ps =>
          if i == 0 then { ps with primaryStep? := some step, source := .written raw } else ps
    if valClean.isLambda then
      let dec ← planViaExpr
      if !dec.isEmpty then
        return dec.mapIdx fun i ps =>
          if i == dec.size - 1 then
            { ps with
              primaryStep? := some step
              source := if dec.size == 1 then .written raw else ps.source }
          else ps
    -- Without a term, the parts of the proof are not the author's.
    if let (some md, true) := (goalBefore?, step.hasTermInfo) then
      let comp? ←
        try
          ciAfter.runMetaM lctxBefore do
            let ty ← instantiateMVars md.type
            planCompoundClose env declName lctxBefore step.span ty val
              step.idx false step.admittedDeps
        catch _ => pure none
      if let some comp := comp? then
        -- "Therefore, x ∈ A ∩ B", and not "We show that x ∈ A ∩ B", if there is nothing else to say below it.
        if let .move (.prove goal _) := comp.action then if !goal.expr.consumeMData.isFalse && onlyPutTogether comp.children then
          let (facts, reason) ← ciAfter.runMetaM lctxBefore do
            let (facts, reason) ← analyzeProofTerm declName lctxBefore (← instantiateMVars md.type) val
            return (← facts.mapM (Formula.of ·), ← reasonForAll reason comp.children)
          -- These steps only name facts that the sentence names.
          return #[mkStep (.move (closingMove goal facts reason)) (concludes? := goal.expr)]
        return #[{
          comp with
          primaryStep? := some step
          source := .written raw
          generatedChildren := step.generatedChildren
        }]
    if isOpaqueProof env val then
      let steps ← if step.hasTermInfo then planViaExpr else pure #[]
      if steps.size < 2 && !steps.any (·.block?.isSome) then return ← mkOpaque
      return steps.mapIdx fun i s => if i == 0 then { s with primaryStep? := some step, source := .written raw } else s
    let (mdType, action, isTrivial) ←
      ciAfter.runMetaM lctxBefore do
        let mdType ← instantiateMVars (goalBefore?.map (·.type) |>.getD (mkSort Level.zero))
        let (cited, reason) ←
          analyzeProofTerm declName lctxBefore mdType val
        let restates ←
          if cited.size == 1 && reason.isNone then
            try isDefEq cited[0]! mdType catch _ => pure false
          else pure false
        let isAssumption := val.consumeMData.isFVar || restates
        let reason := if isAssumption then { reason with definition? := none } else reason
        let action ← concludeWith (← Formula.of mdType) cited reason isAssumption
          (isProjectionProof val)
        return (mdType, action, isAssumption && reason.isNone)
    return #[mkStep action (concludes? := if goalBefore?.isSome then some mdType else none)
      (isTrivialConclude := isTrivial)]
  let leanExt? ← match step.assignedExpr?, goalBefore? with
    | some val, some md =>
      try ciAfter.runMetaM lctxBefore (extTheoremUsed? md.type val) catch _ => pure none
    | _, _ => pure none
  let byExtensionality (ext : Name) : Reason :=
    { theorems := #[{ declName := ext, name := .named <|
        (findByDecl? env ext).map (·.phrase) |>.getD "extensionality" }] }
  -- Goal split (`ext` / `apply`)
  if step.goalsAfter.length > step.goalsBefore.length then
    let ext? := step.usedConstants.find? (isExtLemma env) <|> leanExt?
    let splits := step.assignedExpr?.any (leavesParts env)
    if ext?.isNone && !splits then
      if let some steps ← asHoles then return steps
      if !step.hasTermInfo then return ← mkOpaque
      let some val := step.assignedExpr? | return ← mkOpaque
      if isUnsupportedTerm env val then return ← mkOpaque
    let (bad, allSub, parts) ← ciAfter.runMetaM lctxAfter do
      let mut bad := false
      let mut allSub := !step.goalsAfter.isEmpty
      let mut parts : Array Formula := #[]
      for g in step.goalsAfter do
        if let some md := step.mctxAfter.findDecl? g then
          let (isBad, isSub, part) ← withLCtx md.lctx md.localInstances do
            let ty ← instantiateMVars md.type
            if !(← try isProp ty catch _ => pure false) || ty.hasMVar then
              return (true, false, default)
            let added := newlyIntroducedDeclsPlan lctxBefore md.lctx
            if !added.isEmpty && ext?.isSome then
              if added.size == 2 &&
                 added[1]!.type.isAppOfArity ``Membership.mem 5 &&
                 ty.isAppOfArity ``Membership.mem 5 then
                let lhs := added[1]!.type.appFn!.appArg!
                let rhs := ty.appFn!.appArg!
                let sub? ←
                  try some <$> mkAppM ``HasSubset.Subset #[lhs, rhs] catch _ => pure none
                if let some sub := sub? then
                  return (false, isSubsetExpr sub, ← Formula.of sub)
              let closedTy ← mkForallFVars (added.map fun d => mkFVar d.fvarId) ty
              return (false, isSubsetExpr closedTy, ← Formula.of closedTy)
            return (false, isSubsetExpr ty, ← Formula.of ty)
          if isBad then
            bad := true
          else
            if !isSub then allSub := false
            parts := parts.push part
      return (bad, allSub, parts)
    if bad then return ← mkOpaque
    if let some ext := ext? then
      let into := if parts.size == 2 && allSub then .inclusions else .extensional
      let reason := byExtensionality ext
      -- Each goal starts with the objects that the lemma introduces.
      let branches ← step.goalsAfter.toArray.mapM fun g => do
        let goal := (goalFormula? step.mctxAfter g).getD default
        let added := newlyIntroducedDeclsPlan lctxBefore goal.lctx
        try
          ciAfter.runMetaM goal.lctx do
            let objects ← added.filterM fun d => return !d.type.isSort && !(← isProp d.type)
            let names ← withReadableNames goal.lctx
            return { goal, intro := ← buildIntroItems added
                     introNames := objects.map (names.get! ·.fvarId |>.userName), introSpan := step.span }
        catch _ => return { goal }
      let branches := branches.mapIdx fun i (b : Branch) => { b with goal := parts[i]?.getD b.goal }
      return #[mkStep (.move (.split parts into reason)) (branches := branches)]
    if splits then
      let isIff := step.assignedExpr?.any (·.consumeMData.isAppOf ``Iff.intro)
      return #[mkStep (.move (.split parts (if isIff then .directions else .parts) {}))]
    let (reason, isTooLong) ←
      match step.assignedExpr?, goalBefore? with
      | some val, some md =>
        ciAfter.runMetaM lctxBefore do
          let (_, reason) ← analyzeProofTerm declName lctxBefore md.type val
          return ({ theorems := reason.theorems }, ← hidesTheorems declName md.type val reason)
      | _, _ => pure ({}, false)
    if isTooLong then return ← mkOpaque
    return #[mkStep (.move (.split parts .parts reason))]
  -- Single-goal transition (`intro` / `have` / `apply`)
  let introduced := newlyIntroducedDeclsPlan lctxBefore lctxAfter
  let replaced := introduced.filter fun d =>
    (lctxBefore.findFromUserName? d.userName).any fun old => !lctxAfter.contains old.fvarId
  if replaced.size > 1 then return ← mkOpaque
  if !introduced.isEmpty then
    let isPureIntro :=
      match step.assignedExpr? with
      | some val =>
        !isUnsupportedTerm env val && (extractHaveProof? val).isNone && (isPureLambdaToMVar val || isExtLambdaToMVar env val)
      | none => false
    -- `refine Subset.antisymm h fun x hx => ?_` is by a theorem that `ext` knows, too.
    if isPureIntro && step.hasTermInfo && !step.assignedExpr?.any isPureLambdaToMVar then
      if let some steps ← asHoles then return steps
    if isPureIntro then
      let lctxClean ← ciAfter.runMetaM lctxAfter (withReadableNames lctxAfter)
      let items ← ciAfter.runMetaM lctxAfter do
        withLCtx lctxClean (← getLocalInstances) do
          buildIntroItems (introduced.map fun d => lctxClean.get! d.fvarId)
      let firstName? := (introduced.find? fun d => items.any fun
        | .object x _ => x.expr == .fvar d.fvarId
        | .member f => isMemOfFVar f.expr d.fvarId
        | .described xs _ => xs.any (·.expr == .fvar d.fvarId)
        | .fact _ => false).map fun d => toString (lctxClean.get! d.fvarId).userName
      let autoChildren ←
        if !step.generatedChildren.isEmpty then
          pure #[]
        else
          let entry? ← match goalBefore? with
            | some mdB =>
              try ciBefore.runMetaM lctxBefore (resolveOverload? mdB.type) catch _ => pure none
            | none => pure none
          match goalBefore?, entry? with
          | some mdB, some concept =>
            try
              let after ← ciBefore.runMetaM lctxBefore do
                let unfolded ← whnf (← instantiateMVars mdB.type)
                let names := introduced.toList.map fun d => (lctxClean.get! d.fvarId).userName
                Formula.of (if firstName?.isSome then namedAs names unfolded else unfolded) (inWords := true)
              pure #[{
                idx := 0
                action := .move (.reduce after { definition? := concept })
                sourceMode := .english
                origin := .generated
                folded := true
                spans := #[step.span]
                source := .written s!"dsimp [{concept.declName}]"
              }]
            catch _ => pure #[]
          | _, _ => pure #[]
      let intro := mkStep (.move (.introduce items)) (children := autoChildren)
      if let (some (.fact contrary), true) := (items.back?, goalAfter?.any (·.type.consumeMData.isFalse)) then
        if items.size > 1 then
          return #[{ intro with action := .move (.introduce items.pop) },
            { mkStep (.move (.suppose contrary)) (generatedChildren := #[]) with source := .written "" }]
      return #[intro]
    if let some defined ← ciAfter.runMetaM lctxAfter (defines? introduced) then return #[mkStep (.move defined)]
    -- `ext x` says first what is to be shown for all `x`, since the goal did not say it.
    if let (some ext, some goal) := (leanExt?, goalAfter?) then
      let (forAll, items) ← ciAfter.runMetaM lctxAfter do
        withLCtx (← withReadableNames lctxAfter) (← getLocalInstances) do
          let decls ← introduced.mapM (·.fvarId.getDecl)
          let forAll ← mkForallFVars (introduced.map (·.toExpr)) (← instantiateMVars goal.type)
          -- It is said before the objects are there.
          return ({ ← Formula.of forAll with lctx := lctxBefore }, ← buildIntroItems decls)
      let names := (introduced.filter (!·.type.isSort)).map (·.userName.eraseMacroScopes)
      return #[
        { mkStep (.move (.reduce forAll (byExtensionality ext))) (generatedChildren := #[]) with
          source := .written s!"apply {ext}" },
        { mkStep (.move (.introduce items)) with source := .intro names }]
    let haveVal? :=
      introduced.back?.bind (·.value?) <|> (step.assignedExpr?.bind extractHaveProof?)
    if haveVal?.isNone && step.children.isEmpty then
      return ← mkOpaque
    -- `rw … at h` looks for a proof by `rfl` inside, which is not worth a word.
    let isRewrite := haveVal?.any fun val => isRewriting val && !isOpaqueProof env val
    if step.children.isEmpty then
      if let some val := haveVal? then
        if isOpaqueProof env val then return ← mkOpaque
    let (claims, cited, reason) ← ciAfter.runMetaM lctxAfter do
      let claims ← (← introduced.filterM (isProp ·.type)).mapM (Formula.of ·.type)
      let primaryType := (claims.back?.map (·.expr)).getD (mkSort Level.zero)
      match haveVal? with
      | some val =>
        let (cited, reason) ←
          analyzeProofTerm declName lctxBefore primaryType val
        return (claims, ← cited.mapM (Formula.of ·), reason)
      | none =>
        return (claims, #[], {})
    let kids ← if isRewrite then pure #[] else planKids
    -- That 0 < 2, which a theorem asks for, is no step of a proof.
    let kids := if haveVal?.any (·.consumeMData.getAppFn.isConst) then kids.filter (!isComputation ·) else kids
    let some primary := claims.back? | return kids
    -- `have : P := by omega` is one step, not a step with another one inside.
    -- In `k n (by omega)`, what `omega` proves is something else.
    if let #[{ action := .move (.claim #[inner] facts reason@{ method? := some _, .. } _ true), trace, .. }] := kids then if inner.same primary then
      return #[{ mkStep (.move (.claim claims facts reason .plain (closes := false)))
        (concludes? := primary.expr) with trace }]
    -- A calculation says what it shows.
    if let #[{ action := .move chain@(.calculate ..), children := #[], trace, .. }] := kids then
      return #[{ mkStep (.move chain) (concludes? := primary.expr) with trace }]
    let links := haveVal?.elim #[] (calcSteps primary.expr ·.consumeMData)
    if links.size ≥ 2 && kids.all fun k => k.children.isEmpty && k.action matches .move (.claim ..) then
      if let some chain ← ciAfter.runMetaM lctxBefore (calcChain declName links) then
        return #[{ mkStep (.move chain) (concludes? := primary.expr) with details := asDetails kids }]
    -- If the cases are all that the whole proof is about, they are told.
    let isWholeProof := hasCases kids && goalBefore?.any (·.type.consumeMData == primary.expr.consumeMData)
    if let (#[_], true) := (claims, !kids.isEmpty && onlyRearrange kids && !haveVal?.any (hasIdea env) && !isWholeProof) then
      let (reason, citesTheorem) ← ciAfter.runMetaM lctxBefore do
        return (← reasonForAll reason kids (isSearch := false), ← citesTheorem reason kids)
      if !citesTheorem && !(cited.isEmpty && reason.isNone) then return #[{ mkStep (.move (.claim claims cited reason .plain (closes := false))) (concludes? := primary.expr) with details := asDetails kids }]
    -- A proof of several steps is announced. The steps give the reason.
    if let (#[claim], true) := (claims, kids.size ≥ 2 && kids.all (·.sourceMode == .lean)) then
      return #[mkStep (.move (.prove claim {})) (children := kids) (concludes? := primary.expr)]
    return #[mkStep (.move (.claim claims cited reason .plain (closes := false))) (children := kids)
      (concludes? := primary.expr)]
  let some val := step.assignedExpr? | return ← mkOpaque
  let valClean := val.consumeMData
  -- `subst` changes the facts too.
  let replacesVariable := (valClean.find? fun e => substitutions.any e.isAppOf).isSome
  if !step.hasTermInfo || replacesVariable ||
     isUnsupportedTerm env valClean || !valClean.isApp then
    return ← mkOpaque
  let some goalAfter := step.goalsAfter.head?.bind (goalFormula? step.mctxAfter)
    | return ← mkOpaque
  let (facts, reason, isTooLong) ←
    match goalBefore? with
    | some md =>
      ciAfter.runMetaM lctxBefore do
        let (facts, reason) ← analyzeProofTerm declName lctxBefore md.type val
        return (← (facts.filter (· != goalAfter.expr)).mapM (Formula.of ·), reason,
          ← hidesTheorems declName md.type val reason)
    | none => pure (#[], {}, false)
  if isTooLong then return ← mkOpaque
  return #[mkStep (.move (.reduce goalAfter reason facts))]

end

/-- Merge adjacent Lean-authored `intro x` + `intro hx` pairs (where `hx : x ∈ S`) into a single
`Let x ∈ S.` introduction step while preserving the original pair in `groupedChildren`. -/
private partial def groupPlannedSteps (steps : Array PlannedStep) : Array PlannedStep := Id.run do
  let mut out : Array PlannedStep := #[]
  let mut i := 0
  while h : i < steps.size do
    let cur := { steps[i] with children := groupPlannedSteps steps[i].children, details := groupPlannedSteps steps[i].details }
    if h2 : i + 1 < steps.size then
      let nxt := steps[i + 1]
      match cur.action, nxt.action with
      | .move (.introduce #[.object x _]), .move (.introduce #[.fact fact]) =>
        if cur.sourceMode == .lean && nxt.sourceMode == .lean &&
            x.expr.isFVar && isMemOfFVar fact.expr x.expr.fvarId! then
          out := out.push { cur.mergedWith nxt (.introduce #[.member fact]) with idx := out.size, groupedChildren := #[cur, nxt] }
          i := i + 2
          continue
      | _, _ => pure ()
    -- `intro a` and `intro b` on two lines: "Let a and b be integers."
    if let some last := out.back? then
      if let .move (.introduce items) := last.action then if let .move (.introduce #[.object x type?]) := cur.action then
        if last.sourceMode == .lean && cur.sourceMode == .lean && last.children.isEmpty && cur.children.isEmpty && items.all (· matches .object ..) then
          out := out.pop.push { last.mergedWith cur (.introduce (items.push (.object x type?))) with idx := last.idx, groupedChildren := #[] }
          i := i + 1
          continue
    out := out.push { cur with idx := out.size }
    i := i + 1
  return out

/-- Count the leading named and instance binders of a declaration type, stopping before trailing
universal quantifiers that belong inside the conclusion: `∀ x, …` after a hypothesis. A variable in
braces, as in `(h : 0 < x) {y : Nat}`, is not one of those. `hypotheses` are the ones before `e`. -/
partial def countExplicitBindersM (e : Expr) (hypotheses : Array Expr := #[]) : MetaM Nat := do
  match e with
  | .forallE n d b info =>
    let c := n.eraseMacroScopes
    if b.hasLooseBVar 0 || info.isInstImplicit || (!c.isAnonymous && !n.hasMacroScopes) then
      let isP ← try isProp d catch _ => pure false
      -- Objects are said before the hypotheses, so they cannot be about one.
      if !isP && !hypotheses.isEmpty && (info.isExplicit ||
        hypotheses.any fun h => d.containsFVar h.fvarId!) then return 0
      withLocalDeclD (if c.isAnonymous then `x else c) d fun fv =>
        return 1 + (← countExplicitBindersM (b.instantiate1 fv)
          (if isP && !info.isInstImplicit then hypotheses.push fv else hypotheses))
    else return 0
  | _ => return 0

/-- Propagate 1-based admitted-step dependencies through `admittedDeps` so downstream steps that
rely on a `sorry`/gap hypothesis are tagged with `verifiedGivenAdmitted`. -/
private partial def annotateAdmittedSteps
    (steps : Array PlannedStep) (admMap : Std.HashMap FVarId (Array Nat)) :
    Array PlannedStep × Std.HashMap FVarId (Array Nat) := Id.run do
  let mut curMap := admMap
  let mut out : Array PlannedStep := #[]
  let mut i := 0
  for ps in steps do
    let mut deps := ps.admittedDeps
    let (kids, kidMap) := annotateAdmittedSteps ps.children curMap
    curMap := kidMap
    if let some st := ps.primaryStep? then
      if let some assigned := st.assignedExpr? then
        deps := mergeNatDeps deps (collectAdmittedDepsFor curMap assigned)
      for k in kids do deps := mergeNatDeps deps k.admittedDeps
      let isGap :=
        match ps.action with
        | .move .omit => true
        | _ => false
      let isAdm := st.hasSorry || isGap
      let stepDeps := if isAdm then mergeNatDeps deps #[i + 1] else deps
      if !stepDeps.isEmpty then
        let lctxB :=
          (st.goalsBefore.head?.bind fun g => st.mctxBefore.findDecl? g).map (·.lctx) |>.getD {}
        let lctxA :=
          (st.goalsAfter.head?.bind fun g => st.mctxAfter.findDecl? g).map (·.lctx) |>.getD lctxB
        -- The steps of a case know what it supposes, and nobody else does. Then the goal after it is another case, and what that supposes does not come
        -- from this one, whatever is missing here. A claim with steps under it is no case: its fact is put into the goal by itself.
        let within? := st.children[0]?.bind fun c => (c.goalsBefore.head?.bind fun g => c.mctxBefore.findDecl? g).map (·.lctx)
        let isSplit := (st.goalsBefore.head?.bind (st.mctxAfter.eAssignment.find? ·)).any (·.consumeMData.getAppFn.isConst)
        let isCase := isSplit && within?.any fun within => within.any fun d => !d.isImplementationDetail && !lctxB.contains d.fvarId && !lctxA.contains d.fvarId
        -- But it depends on what the fact that is split depends on.
        let split? := st.goalsBefore.head?.bind (st.mctxAfter.eAssignment.find? ·)
        let known := if isCase then (split?.map (collectAdmittedDepsFor curMap ·)).getD #[] else stepDeps
        if !known.isEmpty then
          for nd in newlyIntroducedDeclsPlan lctxB lctxA do
            curMap := curMap.insert nd.fvarId known
    out := out.push { ps with children := kids, admittedDeps := deps }
    i := i + 1
  return (out, curMap)

/-- The goals that splits have left so far, so that a block of steps for one of them can be paired
with it regardless of nesting, reordering (`case`/`swap`), or intervening steps. -/
private abbrev PendingBranches := Std.HashMap MVarId Branch

/-- Identify the `MVarId` focused/discharged by a branch container (`·` or `case ... =>`),
optionally filtered by `pred`. -/
private def findFocusedGoal? (s : ExtractedStep) (pred : MVarId → Bool := fun _ => true)
    (allowHead : Bool := false) : Option MVarId :=
  let discharged? := s.goalsBefore.find? fun g =>
    pred g &&
    (!s.goalsAfter.contains g ||
      s.mctxAfter.eAssignment.contains g || s.mctxAfter.dAssignment.contains g)
  let firstChild? := s.children[0]?.bind fun c =>
    c.goalsBefore.head?.bind fun g => if pred g then some g else none
  let head? :=
    if allowHead then s.goalsBefore.head?.bind fun g => if pred g then some g else none
    else none
  discharged? <|> firstChild? <|> head?

/-- Recursively pair split/case subgoals with their corresponding branch containers by `MVarId`,
and merge `show P` steps with their focused `·` child block. -/
private partial def pairBranchGoals
    (steps : Array PlannedStep) (initPending : PendingBranches := {}) :
    Array PlannedStep × PendingBranches := Id.run do
  let mut out : Array PlannedStep := #[]
  let mut pending := initPending
  let steps := blocksForCases initPending steps
  for ps in steps do
    -- The details of a sentence are a proof of their own, with cases of their own.
    let ps := { ps with details := (pairBranchGoals ps.details).1 }
    let mut matched? : Option Branch := none
    -- A goal without a block of its own starts here, unless the step only names or reorders goals.
    if !(ps.action matches .branch _) then
      if let some g := ps.primaryStep?.bind (·.goalsBefore.head?) then if let some b := pending[g]? then
        if b.gives.facts.isEmpty && b.induction?.isNone && !b.isOnly then
          out := out ++ opening b
          pending := pending.erase g
    match ps.action with
    | .branch _ =>
      if let some g := ps.primaryStep?.bind (findFocusedGoal? · pending.contains true) then
        matched? := pending[g]?
        pending := pending.erase g
    | _ =>
      -- Several goals that differ only in what is left to show are not cases of anything.
      if ps.branches.any fun b => b.isOnly || !b.gives.facts.isEmpty || !b.intro.isEmpty || !b.moves.isEmpty || b.induction?.isSome then
        let goals := (ps.primaryStep?.map (·.goalsAfter)).getD []
        for (g, b) in goals.toArray.zip ps.branches do pending := pending.insert g b
    let (kids, pNext) := pairBranchGoals ps.children pending
    pending := pNext
    match ps.action, matched? with
    | .branch _, some b =>
      if b.isOnly then out := out ++ kids
      else if let some isStep := b.induction? then
        let hypothesis? := (b.hypothesisFor?.map (.supposeFor · b.hypothesis?)) <|>
          if b.intro.isEmpty then none else some (.introduce b.intro)
        let start := hypothesis?.toArray.map fun (m : Move Formula Reason) =>
          { idx := 0, action := .move m, sourceMode := .lean, spans := #[b.introSpan], source := .written "" : PlannedStep }
        out := out.push { ps with action := .move (.inductionCase isStep false), children := start ++ kids }
      else if !b.gives.facts.isEmpty then
        let restates : Bool := match (kids[0]?.map (·.action) : Option PlannedAction) with
          | some (.move (.introduce #[.fact f])) => b.gives.facts.any f.same
          | _ => false
        out := out.push { ps with
          action := .move (.case b.gives.facts b.gives.objects)
          children := bif restates then kids.extract 1 kids.size else kids }
      else
        out := out.push { ps with action := .branch b.goal, children := opening b ++ kids }
    | .branch goal?, none =>
      let merged? : Option PlannedStep :=
        out.back?.bind fun prev =>
          let isShow := prev.primaryStep?.map (·.stxKind == ``Lean.Parser.Tactic.show) == some true
          let goalMatches :=
            match prev.primaryStep?.bind (·.goalsAfter.head?),
                  ps.primaryStep?.bind (findFocusedGoal? ·) with
            | some g1, some g2 => g1 == g2
            | _, _ => false
          if isShow && goalMatches && !kids.isEmpty then
            some { prev.mergedWith ps (.prove (goal?.getD default) {}) with children := kids }
          else none
      match merged? with
      | some merged => out := out.set! (out.size - 1) merged
      | none => out := out.push { ps with children := kids }
    | _, _ => out := out.push { ps with children := kids }
  return (out, pending)
where
  /-- In `rcases h with h | h; · simp; exact k h`, the second case has no block, but a reader has to know that
  the steps are in it. This puts them in a block. -/
  blocksForCases (pending : PendingBranches) (steps : Array PlannedStep) : Array PlannedStep := Id.run do
    let mut cases : Std.HashSet MVarId := pending.fold (init := {}) fun out g b => if isCase b then out.insert g else out
    let mut out := #[]
    let mut rest := steps.toList
    while !rest.isEmpty do
      let ps :: more := rest | break
      rest := more
      if let some step := ps.primaryStep? then
        for (g, b) in step.goalsAfter.toArray.zip ps.branches do if isCase b then cases := cases.insert g
        if let some g := step.goalsBefore.head? then
          if cases.contains g && ps.sourceMode == .lean && !(ps.action matches .branch _) then
            cases := cases.erase g
            -- The goals that were there before are for the steps after this case.
            let (inside, after) := more.span fun s =>
              s.primaryStep?.all (·.goalsBefore.length ≥ step.goalsBefore.length)
            rest := after
            out := out.push { ps with
              action := .branch (goalFormula? step.mctxBefore g), source := .written "", children := (ps :: inside).toArray
              generatedChildren := #[], trace := #[], branches := #[], concludes? := none, isTrivialConclude := false }
            continue
      out := out.push ps
    return out
  isCase (b : Branch) : Bool := (!b.gives.facts.isEmpty || b.induction?.isSome) && !b.isOnly
  /-- What leads from the claim of a part to its goal. -/
  opening (b : Branch) : Array PlannedStep :=
    let step (m : Move Formula Reason) (source : StepSource) : PlannedStep :=
      { idx := 0, action := .move m, sourceMode := .lean, spans := #[b.introSpan], source }
    (if b.intro.isEmpty then #[] else #[step (.introduce b.intro) (.intro b.introNames)]) ++
      b.moves.map (step · (.written ""))

/-- Everything inside of a detail is one. The passes above make new steps, which do not know where they are. -/
private partial def withFoldedDetails (steps : Array PlannedStep) : Array PlannedStep :=
  steps.map fun step => { step with children := withFoldedDetails step.children, details := asDetails (withFoldedDetails step.details) }

/-- Plan all steps of an `ExtractedDecl` (tactic-mode or term-mode). Without `check`, there can be explanations that are not about
their steps: that is for someone who works on Distill. -/
def planDecl (d : ExtractedDecl) (check := true) : IO (Array PlannedStep) := do
  if !d.steps.isEmpty then
    let flatPlanned ← planInOrder d.declName d.steps (planStep d.declName)
    let (rawPlanned, _) := pairBranchGoals flatPlanned
    let start? := d.steps[0]?.bind fun s => s.goalsBefore.head?.bind s.mctxBefore.findDecl?
    let hypotheses := start?.elim #[] fun g => g.lctx.foldl (init := #[]) fun out x => out.push x.type
    let planned := (annotateAdmittedSteps (withFoldedDetails (groupPlannedSteps (findOrigins hypotheses (tidy rawPlanned)))) {}).1
    let atEnd := (d.steps.back?.map (·.mctxAfter)).getD d.ctx.mctx
    if check then checkedSteps planned atEnd else return planned
  else if d.endsUnfinished then return #[]
  else if let some val := d.proofTerm? then
    let planned ←
      try
        d.ctx.runMetaM {} do
          let nBinders ← countExplicitBindersM d.declType
          forallBoundedTelescope d.declType (some nBinders) fun fvars bodyTy => do
            let reduced ← whnfHeadPred (mkAppN val fvars) (fun _ => pure false)
            let rec peel (e : Expr) : Nat → Expr
              | 0 => e
              | n + 1 =>
                match e with
                | .lam _ _ b _ => peel b n
                | _ => e
            let body := (peel val fvars.size).instantiateRev fvars
            let proof := if body.hasLooseBVars then reduced else body
            let steps ← planExprProof d.ctx.env d.declName d.span bodyTy proof 0
            return findOrigins (← fvars.mapM fun x => do instantiateMVars (← inferType x)) (tidy steps)
      catch _ => pure #[]
    -- The proof of the other theorem is on the page, in the words of its author.
    if let some original := d.madeFrom? then if !planned.all (·.isExplained) then
      return #[mkLeanStep 0 (.sameAs original) d.span (.term { expr := val })]
    return groupPlannedSteps planned
  else return #[]

end Distill.Informalize
