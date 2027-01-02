import Distill.English.Leaner
import Distill.English.FalseFor
import Distill.English.Laws
import Distill.English.Logic
import Distill.English.ProofState
import Distill.English.NumberSteps
import Distill.English.Routine

/-!
# Distill English Automation & Justification Interface

Domain-agnostic, bounded proof-step justification in three clean layers:
1. **Direct match / projection** from context or cited facts (`tryDirectMatch`).
2. **Explicitly cited definition unfolding / theorem application** (`applyCitedReason`).
3. **Bounded closer** (registry-tracked `dsimp`, concrete closing tactics, local universal lemmas,
   registered `@[distill_ext]`).
4. **Methods** that a library brings (`Distill.English.Methods`), if none was cited.

A reason that names a method runs that method instead of all this.

Returns `JustificationResult` (proof `Expr`, used `FVarId`s, used definitions, and derived
recorded Lean term/tactic), enforcing `must_use` citation checks and rollback-safe tracking.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

/-- A proof as Lean reads it again: the shorter text for it if that says the same. What is printed leaves out what Lean cannot always fill in,
such as the element that a theorem was used for. -/
private def writtenProof? (pf claim : Expr) : MetaM (Option String) := do
  if pf.isFVar then return some (← ppExprOneLine pf)
  let short ← try formatCleanProofTerm pf catch _ => pure ""
  if !short.isEmpty then if ← provesHere short claim then return some short
  textOfProof? pf claim

/-- A proof that is short enough to read, such as `lemma_1 n h`. -/
private def shortProof? (pf : Expr) : MetaM (Option String) := do
  let pf := stripDistillCites (← instantiateMVars pf)
  if ← isSimpleProofExpr pf then writtenProof? pf (← instantiateMVars (← inferType pf)) else return none

/-- The Lean for a step: a term, or else what tactic found it. -/
private def finalizeRecordedProof (pf : Expr) (recordedTac? : Option String) :
    MetaM (Sum String String) := do
  if let some text ← shortProof? pf then return .inl text
  match recordedTac? with
  | some tac => return .inr tac
  | none =>
    let pf := stripDistillCites (← instantiateMVars pf)
    if ← isCleanProofExpr pf then
      if let some text ← writtenProof? pf (← instantiateMVars (← inferType pf)) then return .inl text
    return .inr "assumption"

/-- The variables of the current context that are not facts, such as `x` and `A`. Every
declaration is only looked at once per proof: new ones come last, so stop at the first known one. -/
private def dataVariables : TacticM (Array FVarId) := do
  let lctx ← getLCtx
  let known := (← getGoalTracking).knownDecls
  let mut new : Array LocalDecl := #[]
  let mut i := lctx.decls.size
  while i > 0 do
    i := i - 1
    if let some d := lctx.decls[i]! then
      if known.contains d.fvarId then break
      new := new.push d
  let isData ← new.filterM fun d => return d.isImplementationDetail || !(← isProp d.type)
  modifyGoalTracking fun gt => { gt with
    knownDecls := new.foldl (·.insert ·.fvarId) gt.knownDecls
    dataVars := gt.dataVars ++ isData.reverse.map (·.fvarId) }
  return (← getGoalTracking).dataVars.filter lctx.contains

/-- The goal `g` without the facts that are neither in `keep` nor mentioned by what is left. -/
private def clearUncited (g : MVarId) (keep : Array FVarId) : TacticM MVarId := g.withContext do
  let target ← instantiateMVars (← g.getType)
  let lctx := relevantLCtx (← getLCtx) target (keep ++ (← dataVariables))
  let insts := (← getLocalInstances).filter (lctx.contains ·.fvar.fvarId!)
  let g' ← mkFreshExprMVarAt lctx insts target .syntheticOpaque (← g.getTag)
  g.assign g'
  return g'.mvarId!

/-- Check whether `declName` was actually unfolded/used by `pf : claimType`. -/
private partial def stripIdAndBeta (e : Expr) : Expr :=
  let e := e.headBeta
  if e.isAppOfArity ``id 2 then stripIdAndBeta e.appArg! else e

/-- Return `true` if `declName` (or one of its unfolded helpers) appears in `pf`, `claimType`, or local types. -/
def isDefUsedInProof (declName : Name) (pf claimType : Expr) : MetaM Bool := do
  let pf := stripIdAndBeta (← instantiateMVars pf)
  let claimType ← instantiateMVars claimType
  if pf.getUsedConstants.any (·.getPrefix == declName) then return true
  withCanUnfoldPred (fun cfg info =>
    if info.name == declName then pure false else Meta.canUnfoldDefault cfg info) do
    resetCache
    try
      check pf
      return !(← isDefEq (← inferType pf) claimType)
    catch _ => return true

/-- Collect constants used by `pf`, transitively expanding private/auxiliary helper definitions. -/
def usedConstantsUnfoldingAux (env : Environment) (pf : Expr) : Array Name := Id.run do
  let mut out : Array Name := #[]
  let mut seen : NameSet := {}
  let mut work : List Name := pf.getUsedConstants.toList
  let mut fuel := 64
  while !work.isEmpty && fuel > 0 do
    fuel := fuel - 1
    match work with
    | [] => break
    | c :: rest =>
      work := rest
      if seen.contains c then continue
      seen := seen.insert c
      let short := match c with | .str _ tail => tail | _ => c.toString
      if short.startsWith "_proof_" then
        if let some ci := env.find? c then
          let val? := match ci with
            | .thmInfo ti => some ti.value
            | .defnInfo di => some di.value
            | _ => none
          if let some v := val? then work := v.getUsedConstants.toList ++ work
      else out := out.push c
  return out

/-- Infer the English phrase and definition flag for the primary reason actually used by `pf`. -/
def inferUsedReason? (reason : ResolvedReason) (exprs : Array Expr) (claimType pf : Expr) :
    MetaM (Option (String × Bool)) := do
  let env ← getEnv
  let pfConsts := usedConstantsUnfoldingAux env pf
  match reason with
  | .theoremRef _ dn =>
    if pfConsts.contains dn then
      if let some e := findByDecl? env dn then return some (e.phrase, false)
  | .definition _ dn _ =>
    if ← isDefUsedInProof dn pf claimType then
      if let some e := findByDecl? env dn then return some (e.phrase, true)
  | _ => pure ()
  for c in pfConsts do
    if let some e := findByDecl? env c then
      if e.kind.isTheorem then return some (e.phrase, false)
  let mut allC := pfConsts
  for e in exprs do allC := allC ++ e.getUsedConstants
  let mut seen : Array Name := #[]
  for c in allC do
    let cand? : Option (Name × String) :=
      match findByDecl? env c with
      | some e =>
        let isTypeCtor := match saidBy? env c with
          | some ci =>
            let rec endsInSort : Expr → Bool
              | .sort _ => true
              | .forallE _ _ b _ => endsInSort b
              | _ => false
            endsInSort ci.type
          | none => false
        if e.kind == .definition && !isTypeCtor then some (c, e.phrase) else none
      | none => (instanceConcept? env c).map fun e => (e.declName, e.phrase)
    if let some (dn, phrase) := cand? then
      if !seen.contains dn then
        seen := seen.push dn
        if ← isDefUsedInProof dn pf claimType then return some (phrase, true)
  return none

/-- The parts of `h : P ∧ Q` that `pf` uses, such as `h.2`, or `h` itself if it is used as a whole. -/
private partial def usedPartsOf (pf h : Expr) : Array Expr := Id.run do
  let isPart (e : Expr) : Bool := e.isAppOfArity ``And.left 3 || e.isAppOfArity ``And.right 3 || e.isProj
  let rec root (e : Expr) : Expr := match e with
    | .proj _ _ e => root e
    | e => if isPart e then root e.appArg! else e
  let mut parts := #[]
  let mut rest := #[pf]
  let mut seen : Std.HashSet Expr := {}
  while !rest.isEmpty do
    let e := rest.back!
    rest := rest.pop
    if seen.contains e || !e.hasFVar then continue
    seen := seen.insert e
    if e == h || isPart e && root e == h then parts := parts.push e; continue
    rest := rest ++ match e with
      | .app f a => #[f, a]
      | .lam _ t b _ | .forallE _ t b _ => #[t, b]
      | .letE _ t v b _ => #[t, v, b]
      | .mdata _ e | .proj _ _ e => #[e]
      | _ => #[]
  return if parts.contains h then #[h] else parts

/-- The hypotheses used in `pf`, by what they say. Each is given once. -/
def usedFacts (pf : Expr) : MetaM (Array Formula) := do
  let pf ← instantiateMVars pf
  let mut facts : Array Formula := #[]
  let mut said : Array String := #[]
  for ld in usedDecls (← getLCtx) pf do
    if !ld.isImplementationDetail && (← try isProp ld.type catch _ => pure false) then
      let types ← if ld.type.consumeMData.isAppOfArity ``And 2 then
          (usedPartsOf pf ld.toExpr).mapM fun part => do instantiateMVars (← inferType part)
        else pure #[ld.type]
      for type in types do
        let fact ← Formula.of type
        let source ← fact.print
        if !source.isEmpty && !said.contains source then
          said := said.push source
          facts := facts.push fact
  -- "a = 2k" says more than "there is an integer k with a = 2k".
  let known := facts.map (·.expr)
  facts.filterM fun fact => return !(← isKnownExample fact.expr known)

/-- Record how `claim` follows from `facts` as a detail of the current step. `reason?` is a name, and
whether it is of a definition. If it does not make a sentence, a detail says less, unless it `needsReason`.
Returns the detail. -/
def recordDetail (kind : StepKind) (facts : Array Formula) (claim : Expr)
    (reason? : Option (String × Bool)) (derivation : String) (stateBefore : Tactic.SavedState)
    (needsReason := false) : TacticM (Option Phrase) := do
  let said ← (← Formula.of claim).asClaim
  if said.source.isEmpty then return none
  -- "Since x ∈ C, we have that x ∈ C" explains nothing.
  if reason?.isNone && facts.any (·.expr == claim) then return none
  let known ← sayFacts facts
  let sentence (by_ : String) : Phrase := Phrase.oneLine <|
    if claim.isConstOf ``False then say (if facts.isEmpty then "This is a contradiction{by}." else "Since {facts}, we have a contradiction{by}.")
      [("facts", known), ("by", by_)] else
    say (if facts.isEmpty then "We have that {claim}{by}." else "Since {facts}, we have that {claim}{by}.")
      [("facts", known), ("claim", said), ("by", by_)]
  let lean := s!"have : {← ppExprOneLine claim} := {derivation}"
  match reason? with
  | none => recordValidatedEnglishDetail kind (sentence "") lean (some stateBefore)
  | some (name, isDef) =>
    let by_ := if isDef then s!" by the definition of {name}" else s!" by {name}"
    recordValidatedEnglishDetail kind (sentence by_) lean (some stateBefore)
      (if needsReason then none else some (sentence ""))

/-- Record how `claim` follows from `facts` by the proof `pf`. -/
def recordDerivation (kind : StepKind) (facts : Array Formula) (claim pf : Expr)
    (reason : ResolvedReason) (stateBefore : Tactic.SavedState) : TacticM Unit := sayOnDemand (about? := some (claim, facts.map (·.expr))) do
  let reason? ← inferUsedReason? reason ((facts.map (·.expr)).push claim) claim pf
  let term ← try formatCleanProofTerm pf catch _ => pure "assumption"
  discard <| recordDetail kind facts claim reason? term stateBefore

/-! ## 1. Layer 1: Direct Match & Projection -/

private def matchExprForProp (hExpr hType target : Expr) (depth : Nat := 3) :
    MetaM (Option Expr) := do
  if ← isDefEq hType target then return some hExpr
  let ty ← whnf hType
  if ty.isAppOfArity ``And 2 then
    let lhs := ty.appFn!.appArg!
    let rhs := ty.appArg!
    if ← isDefEq lhs target then return some (← mkAppM ``And.left #[hExpr])
    if ← isDefEq rhs target then return some (← mkAppM ``And.right #[hExpr])
    if depth > 0 then
      let leftPf ← mkAppM ``And.left #[hExpr]
      if let some pL ← matchExprForProp leftPf lhs target (depth - 1) then return some pL
      let rightPf ← mkAppM ``And.right #[hExpr]
      if let some pR ← matchExprForProp rightPf rhs target (depth - 1) then return some pR
  if ty.isAppOfArity ``Eq 3 then
    let symmPf ← mkAppM ``Eq.symm #[hExpr]
    if ← isDefEq (← inferType symmPf) target then return some symmPf
  return none

/-- Find a single hypothesis in `lctx` matching `target`, preferring direct match over projection
and non-admitted over admitted hypotheses. -/
private def findLocalMatch (target : Expr) :
    MetaM (Option (Expr × Array FVarId × Option Expr)) := do
  let admMap := (← getGoalTracking).admittedFVars
  let target ← instantiateMVars target
  -- Usually the fact was stated in the same words, which is much cheaper to check.
  let sameWords := (← getLCtx).findDeclRev? fun d =>
    if d.type == target && !d.isImplementationDetail && !admMap.contains d.fvarId then some d else none
  if let some d := sameWords then return some (mkFVar d.fvarId, #[d.fvarId], none)
  let decls := (← getLCtx).decls.toList.reverse.filterMap id |>.filter (!·.isImplementationDetail)
  let groups := [decls.filter (!admMap.contains ·.fvarId), decls.filter (admMap.contains ·.fvarId)]
  for group in groups do
    for decl in group do
      if ← isDefEq decl.type target then
        return some (mkFVar decl.fvarId, #[decl.fvarId], none)
  for group in groups do
    for decl in group do
      if let some pf ← matchExprForProp (mkFVar decl.fvarId) decl.type target 3 then
        return some (pf, #[decl.fvarId], some decl.type)
  return none

/-- Fast 1-step direct proof attempts: `exact`, `False.elim`, `And.intro`, modus ponens,
`And.left`/`right`, `Or.inl`/`inr`, cited theorem application, and bounded `And`/`Or`/`Exists`. -/
private def tryDirectMatch (factExprs : Array Expr) (reason : ResolvedReason) (g : MVarId)
    (fuel : Nat := 2) : TacticM Bool :=
  g.withContext do
    let target ← g.getType
    for fe in factExprs do
      let ty ← inferType fe
      if ← isDefEq ty target then g.assign fe; return true
      if (← whnf ty).isConstOf ``False then
        g.assign (← mkAppOptM ``False.elim #[some target, some fe]); return true
    -- The part `f x = f x` of a fact with a witness holds without a reason.
    if let some (_, a, b) := target.eq? then
      if ← withReducible (isDefEq a b) then g.assign (← mkEqRefl a); return true
    if factExprs.size >= 2 then
      -- "P and Q" from a fact for each part.
      if let some (p, q) := (← whnf target).and? then
        let factFor? (part : Expr) : TacticM (Option Expr) := factExprs.findM? fun fe => do isDefEq (← inferType fe) part
        if let some hp ← factFor? p then
          if let some hq ← factFor? q then
            g.assign (mkApp4 (mkConst ``And.intro) p q hp hq)
            return true
      for f1 in factExprs do
        let f1Ty ← whnf (← inferType f1)
        if f1Ty.isForall then
          for f2 in factExprs do
            let f2Ty ← inferType f2
            let s2 ← saveState
            try
              let xMvar ← mkFreshExprMVar (some f1Ty.bindingDomain!)
              let body1 ← whnf (f1Ty.bindingBody!.instantiate1 xMvar)
              if body1.isForall then
                if ← isDefEq body1.bindingDomain! f2Ty then
                  if ← isDefEq (body1.bindingBody!.instantiate1 f2) target then
                  let cand ← instantiateMVars (mkAppN f1 #[xMvar, f2])
                  if !cand.hasExprMVar then g.assign cand; return true
            catch _ => pure ()
            restoreState s2
            let s3 ← saveState
            try
              if ← isDefEq f1Ty.bindingDomain! f2Ty then
                if ← isDefEq (f1Ty.bindingBody!.instantiate1 f2) target then
                  let cand ← instantiateMVars (mkApp f1 f2)
                  if !cand.hasExprMVar then g.assign cand; return true
            catch _ => pure ()
            restoreState s3
    for fe in factExprs do
      for fn in [``And.left, ``And.right, ``Or.inl, ``Or.inr] do
        let s ← saveState
        try
          let cand ← mkAppM fn #[fe]
          if ← isDefEq (← inferType cand) target then
            let cand ← instantiateMVars cand
            if !cand.hasExprMVar then g.assign cand; return true
        catch _ => pure ()
        restoreState s
    if let .theoremRef _ declName := reason then
      let s ← saveState
      try
        let cand ← mkAppM declName factExprs
        if ← isDefEq (← inferType cand) target then
          let cand ← instantiateMVars cand
          if !cand.hasExprMVar then g.assign cand; return true
      catch _ => pure ()
      restoreState s
    let tgtWhnf ← whnf target
    if let some (make, fields) ← partsOfClaim? tgtWhnf then
      let proofs ← fields.mapM fun field => factExprs.findSomeM? fun fact => do matchExprForProp fact (← inferType fact) field
      if proofs.all (·.isSome) then
        g.assign (mkAppN make (proofs.filterMap id))
        return true
    if h : fuel > 0 then
      if tgtWhnf.isAppOfArity ``And 2 then
        let s ← saveState
        try
          let mL ← mkFreshExprMVar tgtWhnf.appFn!.appArg!
          let mR ← mkFreshExprMVar tgtWhnf.appArg!
          if (← tryDirectMatch factExprs .none mL.mvarId! (fuel - 1)) &&
             (← tryDirectMatch factExprs .none mR.mvarId! (fuel - 1)) then
            let cand ← mkAppM ``And.intro #[← instantiateMVars mL, ← instantiateMVars mR]
            if !cand.hasExprMVar then g.assign cand; return true
        catch _ => pure ()
        restoreState s
      if tgtWhnf.isAppOfArity ``Or 2 then
        for (ctor, side) in [(``Or.inl, tgtWhnf.appFn!.appArg!), (``Or.inr, tgtWhnf.appArg!)] do
          let s ← saveState
          try
            let mS ← mkFreshExprMVar side
            if ← tryDirectMatch factExprs .none mS.mvarId! (fuel - 1) then
              let cand ← mkAppM ctor #[← instantiateMVars mS]
              if ← isDefEq (← inferType cand) target then
                let cand ← instantiateMVars cand
                if !cand.hasExprMVar then g.assign cand; return true
          catch _ => pure ()
          restoreState s
      if tgtWhnf.isAppOfArity ``Exists 2 then
        let pred := tgtWhnf.appArg!
        for decl in (← getLCtx).decls.toList.reverse.filterMap id do
          if !decl.isImplementationDetail && !(← isProp decl.type) then
            let w := mkFVar decl.fvarId
            let s ← saveState
            try
              let m ← mkFreshExprSyntheticOpaqueMVar (mkApp pred w).headBeta
              if ← tryDirectMatch factExprs reason m.mvarId! (fuel - 1) then
                let bodyPf ← instantiateMVars m
                let cand ← mkAppOptM ``Exists.intro #[none, some pred, some w, some bodyPf]
                if ← isDefEq (← inferType cand) target then
                  let cand ← instantiateMVars cand
                  if !cand.hasExprMVar then g.assign cand; return true
            catch _ => pure ()
            restoreState s
    return false
termination_by fuel

/-! ## 2. Layer 2 & Layer 3: Cited Unfolding/Theorem + Bounded Closer -/

/-- Run `dsimpGoalWithRegistryTracked` and discard the list of unfolded definition names. -/
def dsimpGoalWithRegistry (g : MVarId) : TacticM MVarId :=
  return (← dsimpGoalWithRegistryTracked g).1

/-- Whether a tactic closes everything that is left. Nothing happens if it does not. -/
private def tryTac (mkStx : TacticM (TSyntax `tactic)) : TacticM Bool := do
  let s ← saveState
  let messages ← Core.getMessageLog
  try
    evalTactic (← mkStx)
    -- What Lean says about the tactic is not about the sentence.
    Core.setMessageLog messages
    if (← getGoals).isEmpty then return true
    restoreState s; return false
  catch _ => restoreState s; return false

/-- Close an equation by putting equal things in place of each other, as one of the facts says. -/
private def rewriteWithFact? : TacticM (Option String) := withMainContext do
  for d in (← getLCtx).decls.toList.reverse.filterMap id do
    if !d.isImplementationDetail && !d.userName.hasMacroScopes && d.type.isAppOfArity ``Eq 3 then
      let hId := mkIdent d.userName
      if ← tryTac `(tactic| rw [$hId:ident]) then return s!"rw [{d.userName}]"
      if ← tryTac `(tactic| rw [← $hId:ident]) then return s!"rw [← {d.userName}]"
      if ← tryTac `(tactic| (rw [$hId:ident]; assumption)) then
        return s!"rw [{d.userName}]; assumption"
  return none

private def runConcreteCloser : TacticM String := do
  if ← tryTac `(tactic| assumption) then return "assumption"
  if ← tryTac `(tactic| rfl) then return "rfl"
  if ← tryTac `(tactic| (left; assumption)) then return "left; assumption"
  if ← tryTac `(tactic| (right; assumption)) then return "right; assumption"
  if ← tryTac `(tactic| (constructor <;> assumption)) then return "constructor <;> assumption"
  if !distill.directReasons.get (← getOptions) then
    if ← tryTac `(tactic| (exfalso; assumption)) then return "exfalso; assumption"
  else if ← withoutModifyingState (tryTac `(tactic| (exfalso; assumption))) then refusals.modify (· + 1)
  if let some line ← rewriteWithFact? then return line
  throwError "this does not follow in one step"

private def clearAdmittedHyps (mvarId : MVarId) : MetaM MVarId := do
  let admMap := (← getGoalTracking).admittedFVars
  if admMap.isEmpty then return mvarId
  let mut g := mvarId
  for d in (← mvarId.withContext getLCtx).decls.toList.reverse.filterMap id do
    if !d.isImplementationDetail && admMap.contains d.fvarId then
      try g ← g.clear d.fvarId catch _ => pure ()
  return g

/-- Layer 2: Unfold an explicitly cited definition or apply/rewrite an explicitly cited theorem. -/
private partial def applyCitedReason (allFactExprs : Array Expr) (reason : ResolvedReason) :
    TacticM (Array String × Array Name) := do
  let env ← getEnv
  match reason with
  | .none | .method .. | .nameOf .. => return (#[], #[])
  | .choice options =>
    for option in options do
      let s ← saveState
      let done ← applyCitedReason allFactExprs option
      if !done.1.isEmpty then return done
      restoreState s
    return (#[], #[])
  | .several parts =>
    -- Unfold the definitions first, so that a theorem can be applied to what they mean.
    let mut done := (#[], #[])
    for part in parts.filter (· matches .definition ..) ++ parts.filter (· matches .theoremRef ..) do
      if (← getGoals).isEmpty then break
      let (steps, defs) ← applyCitedReason allFactExprs part
      done := (done.1 ++ steps, done.2 ++ defs)
    return done
  | .definition _ declName _ =>
    -- "By the definition of a field, a · b = b · a": the definition consists of laws, and this is one of them.
    if isStructure env declName then
      let goal ← getMainGoal
      let found? ← goal.withContext do
        let target ← instantiateMVars (← goal.getType)
        let some (found, law) ← byLaw? declName target | return none
        let some text ← textOfProof? found target | return none
        return some (found, law, text)
      if let some (found, law, text) := found? then
        goal.assign found
        replaceMainGoal []
        return (#[s!"exact {text}"], #[law])
    let unfoldNames := expandUnfoldNames env declName
    let mut didUnfold := false
    try
      let mut simpThms : SimpTheorems := {}
      for u in unfoldNames do try simpThms ← simpThms.addDeclToUnfold u catch _ => pure ()
      let ctx ← Simp.mkContext (config := {}) (simpTheorems := #[simpThms])
        (congrTheorems := ← getSimpCongrTheorems)
      let cur ← getMainGoal
      let (tgt', _) ← cur.withContext (Meta.dsimp (← cur.getType) ctx)
      let mut cur' ← cur.replaceTargetDefEq tgt'
      for decl in (← cur'.withContext getLCtx).decls.toList.filterMap id do
        if !decl.isImplementationDetail then
          let (ty', _) ← cur'.withContext (Meta.dsimp decl.type ctx)
          try cur' ← cur'.replaceLocalDeclDefEq decl.fvarId ty' catch _ => pure ()
      let tgtWhnf ← cur'.withContext (whnf (← cur'.getType))
      if tgtWhnf.isAppOfArity ``And 2 || tgtWhnf.isAppOfArity ``Or 2 ||
         tgtWhnf.isAppOfArity ``Exists 2 || tgtWhnf.isForall || tgtWhnf.isConstOf ``False then
        cur' ← cur'.replaceTargetDefEq tgtWhnf
      replaceMainGoal [cur']
      didUnfold := true
    catch _ =>
      for u in unfoldNames do
        try replaceMainGoal [← unfoldTarget (← getMainGoal) u]; didUnfold := true catch _ => pure ()
        try
          let mut cur' ← getMainGoal
          for decl in (← cur'.withContext getLCtx).decls.toList.filterMap id do
            if !decl.isImplementationDetail then
              try cur' ← unfoldLocalDecl cur' decl.fvarId u; didUnfold := true catch _ => pure ()
          replaceMainGoal [cur']
        catch _ => pure ()
    if didUnfold then
      let uList := String.intercalate ", " (unfoldNames.map toString)
      return (#[s!"dsimp only [{uList}] at *"], unfoldNames.toArray)
    return (#[], #[])
  | .theoremRef _ declName =>
    let s ← saveState
    try
      let subgoals ← (← getMainGoal).apply (← mkConstWithFreshMVarLevels declName)
      if subgoals.isEmpty then setGoals []; return (#[s!"exact {declName}"], #[declName])
      let mut closers : Array String := #[]
      for sg in subgoals do
        setGoals [sg]
        if ← tryDirectMatch allFactExprs .none sg then
          if !closers.contains "assumption" then closers := closers.push "assumption"
        else
          let c ← try runConcreteCloser catch e =>
            let some run ← runUncitedMethod? (allFactExprs.filterMap (·.fvarId?)) | throw e
            let lean ← run.print
            let needed ← sg.withContext do (← Formula.of (← sg.getType)).asClaim
            recordImplicitDetail .justification
              (say "This needs that {claim}, which holds by {method}." [("claim", needed), ("method", run.method.name)]) lean
            pure lean
          if !closers.contains c then closers := closers.push c
      setGoals []
      let chain := if closers.isEmpty then "assumption"
        else if closers.size == 1 then closers[0]!
        else "first | " ++ String.intercalate " | " closers.toList
      return (#[s!"apply {declName} <;> {chain}"], #[declName])
    catch _ => restoreState s
    -- "By Lemma 1, a ^ 2 is odd and b ^ 2 is odd": it is used once for each.
    if (← (← getMainGoal).getType').isAppOfArity ``And 2 then
      try
        let parts ← (← getMainGoal).apply (mkConst ``And.intro)
        let mut steps := #["constructor"]
        for part in parts do
          setGoals [part]
          let (more, _) ← applyCitedReason allFactExprs reason
          if more.isEmpty || !(← getGoals).isEmpty then throwError "this part does not follow from it"
          steps := steps.push s!"· {("\n".intercalate more.toList).replace "\n" "\n  "}"
        setGoals []
        return (steps, #[declName])
      catch _ => restoreState s
    let dnId := mkIdent declName
    for (rev, tacStr) in [(false, s!"rw [{declName}]"), (true, s!"rw [← {declName}]")] do
      let sRw ← saveState
      try
        if rev then
          evalTactic (← `(tactic| rw [← $dnId:ident]))
        else
          evalTactic (← `(tactic| rw [$dnId:ident]))
        let rwCloser? ← if (← getGoals).isEmpty then pure none else some <$> runConcreteCloser
        if (← getGoals).isEmpty then
          let full := match rwCloser? with | none => tacStr | some c => s!"{tacStr}; {c}"
          return (#[full], #[declName])
        restoreState sRw
      catch _ => restoreState sRw
    return (#[], #[])

/-- A proof, and how it was found. -/
private structure Justified where
  pf : Expr
  /-- The tactics that find it again, before the method if there is one. -/
  script : Array String := #[]
  defs : Array Name := #[]
  method? : Option MethodRun := none

/-- Prove a goal with the method that the reason names. -/
private def justifyByMethod (factExprs : Array Expr) (reason : ResolvedReason) (mvarId : MVarId) :
    TacticM (Option Justified) := do
  let some (stx, phrase, methods) := reason.method? | return none
  setGoals [mvarId]
  let definitions := reason.parts.filter (· matches .definition ..)
  let (script, defs) ← applyCitedReason factExprs (.several definitions)
  -- "n^2 = (2k)^2 by arithmetic" puts equal things in place of each other before anything else.
  if definitions.isEmpty && !reason.parts.any (· matches .theoremRef ..) && !methods.any (·.unfolds) &&
      (← mvarId.withContext do return (← instantiateMVars (← mvarId.getType)).isAppOfArity ``Eq 3) then
    if let some line ← rewriteWithFact? then
      return some { pf := ← instantiateMVars (.mvar mvarId), script := #[line] }
  for method in methods do
    if let some search := searchOf? method then
      -- "Since b is even, 8 divides a^3 by divisibility of powers" is wrong if a is the even one. So the facts have to be enough without those that no step uses.
      if let some run ← withOptions (distill.numberFacts.set · "cited") (fromNeededFacts search mvarId) then
        return some { pf := ← instantiateMVars (.mvar mvarId), script, defs, method? := run }
      continue
    if let some run ← runMethod? method (factExprs.filterMap (·.fvarId?)) reason.theorems then
      return some { pf := ← instantiateMVars (.mvar mvarId), script, defs, method? := run }
  -- "By definition" does not say of what, so it can be any that the claim and the facts are about.
  if methods.any (·.unfolds) then
    let facts ← mvarId.withContext do factExprs.filterMapM fun f => do
      if f.isFVar then return some (f, toString (← f.fvarId!.getUserName)) else return none
    if let some (found, used) ← mvarId.withContext do Logic.follows? (← mvarId.getType) facts then
      return some { pf := found.pf, script := script.push s!"exact {found.lean}", defs := defs ++ used }
    if let some run ← runRoutine? mvarId then
      return some { pf := ← instantiateMVars (.mvar mvarId), script, defs, method? := run }
  let claim ← mvarId.withContext do inWords (← mvarId.getType)
  throwErrorAt stx "it does not follow by {phrase} from the facts given here that {claim}. Say which \
    facts it needs with \"since\", or add a step before it."

/-- How a proof about sets begins, for a claim that needs one: nobody can look that up while a sentence is not accepted. -/
private def howToShow? (claim : Expr) : MetaM (Option MessageData) := do
  let claim ← instantiateMVars claim
  let isSet (e : Expr) : MetaM Bool := return (← instantiateMVars (← inferType e)).isAppOf `Distill.Set
  -- The author has not used a name of Lean's, such as `Image f A` for "f(A)", and does not know it.
  let isPlain (s : String) : Bool := ((s.splitToList (!·.isAlphanum)).all (·.length ≤ 1))
  let lctx ← getLCtx
  let x := ([`x, `y, `z, `u, `v, `w].find? (!lctx.usesUserName ·)).getD `x
  if let some (_, a, b) := claim.eq? then
    if ← isSet a then
      let (P, A, B) := (← ppExprOneLine claim, ← ppExprOneLine a, ← ppExprOneLine b)
      return if isPlain P then
        m!"Two sets are equal if each has the elements of the other: 'We show that {P}. Let {x} ∈ {A}. …', and then 'Conversely, let {x} ∈ {B}. …'"
      else m!"Two sets are equal if each has the elements of the other. Take any element of the one and show that it is in the other, and then do the same the other way round"
  if claim.isAppOfArity ``HasSubset.Subset 4 then
    if ← isSet claim.appArg! then
      let (P, A, B) := (← ppExprOneLine claim, ← ppExprOneLine claim.appFn!.appArg!, ← ppExprOneLine claim.appArg!)
      return if isPlain P then m!"To show it, take any element: 'We show that {P}. Let {x} ∈ {A}. …', up to '{x} ∈ {B}'"
      else m!"To show it, take any element of the first set, and show that it is in the second"
  if claim.isAppOfArity `Distill.Set.ProperSubset 3 then
    let (A, B) := (← ppExprOneLine claim.appFn!.appArg!, ← ppExprOneLine claim.appArg!)
    if isPlain A && isPlain B then return m!"A proper subset has two parts: 'We show that {A} ⊆ {B}. …', and then 'We show that {A} ≠ {B}. …'"
  return none

/-- `g` with only the facts of the last two sentences, or `g` itself at the beginning of a proof -/
private def withoutOldFacts (g : MVarId) : TacticM MVarId := do
  let [_, _, above] := (← getGoalTracking).knownBefore | return g
  let old ← g.withContext do
    (← getLCtx).decls.toArray.filterMap id |>.filterMapM fun d => do
      return if !d.isImplementationDetail && above.contains d.fvarId && (← isProp d.type) then some d.fvarId else none
  g.tryClearMany old

/-- A routine step. If it takes many facts apart, look whether those of the last two sentences are enough: "This is a contradiction" is about what
was just said, and neither the Lean for it nor its reader should have to go through everything above. -/
private def runBriefRoutine? (g : MVarId) (heartbeats : Nat := 30000) : TacticM (Option MethodRun) := do
  let before ← saveState
  -- In a long proof, a step is nearly always about what was said just before, and everything else that is known makes the search long.
  let facts ← g.withContext do
    (← getLCtx).decls.toArray.filterMap id |>.filterM fun d => return !d.isImplementationDetail && (← isProp d.type)
  if facts.size > 9 then
    let recent ← withoutOldFacts g
    if recent != g then
      setGoals [recent]
      if let some run ← runRoutine? recent heartbeats then return some run
      restoreState before
  let some run ← runRoutine? g heartbeats | return none
  let lines (run : MethodRun) : TacticM Nat := return ((← run.print).splitOn "\n").length
  let [_, _, _] := (← getGoalTracking).knownBefore | return some run
  if (← lines run) < 4 then return some run
  let found ← saveState
  restoreState before
  let recent ← withoutOldFacts g
  setGoals [recent]
  if let some shorter ← runRoutine? recent heartbeats then
    if (← lines shorter) < (← lines run) then return some shorter
  restoreState found
  return some run

/-- What `goal` says at the end: `Q` of "for every x, if P, then Q", and both sides of "P if and only if Q". What it is about is any object. -/
private partial def conclusionsOf (goal : Expr) : MetaM (Array Expr) := do
  let goal := (← instantiateMVars goal).consumeMData
  if (negated goal).isSome then return #[goal]
  if goal.isForall then
    let (_, _, conclusion) ← forallMetaTelescope goal
    return ← conclusionsOf conclusion
  if let some (p, q) := goal.and? <|> goal.iff? then return (← conclusionsOf p) ++ (← conclusionsOf q)
  return #[goal]
where
  negated (e : Expr) : Option Expr := if e.isAppOf ``Not || e.isAppOf ``Ne then some e else none

/-- "Hence x^2 is congruent to 3 modulo 4, which is impossible": what was just concluded is false for every number, whatever else is known. -/
private def impossibleForAll? (g : MVarId) : TacticM (Option MethodRun) := do
  let some last := (← getGoalTracking).lastClaim? | return none
  let others ← g.withContext do
    unless (← getLCtx).contains last do return none
    some <$> ((← getLCtx).decls.toArray.filterMap id).filterMapM fun d => do
      return if !d.isImplementationDetail && d.fvarId != last && (← isProp d.type) then some d.fvarId else none
  let some others := others | return none
  let before ← saveState
  let g' ← g.tryClearMany others
  setGoals [g']
  if let some run ← runRemainders? g' then return some run
  restoreState before
  return none

/-- Whether a claim is what the proof has to show, or says it in other words -/
private inductive Shows where
  | nothing
  | inOtherWords
  | it
  deriving BEq

/-- Whether nothing more than a routine step is between `claim` and something that the proof has to show: "2 divides b" for "b is even". What everybody knows
about divisibility can be used on the way to something, but what is to be shown is not taken for known, in whatever words. -/
private def saysWhatIsToShow (claim : Expr) : TacticM Shows := withMainContext do
  if (← whnfR claim).isConstOf ``False then return .nothing
  let gt ← getGoalTracking
  let mut goals := #[]
  for g in gt.goalOfClaim?.toArray ++ gt.generalGoals.reverse ++ gt.rootGoal?.toArray do
    let some decl := (← getMCtx).findDecl? g | continue
    let type ← instantiateMVars decl.type
    unless (collectFVars {} type).fvarIds.all (← getLCtx).contains || goals.contains type do continue
    goals := goals.push type
  let saved ← saveState
  let facts := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail)
  let allFacts := (← facts.filterM fun d => isProp d.type).size
  let facts ← facts.filterMapM fun d => do
    unless ← isProp d.type do return none
    -- "Let c = b. Then c is even.": what is only another name for something says so.
    if let some (_, a, b) := (← instantiateMVars d.type).eq? then if a.isFVar || b.isFVar then return none
    return some d.fvarId
  let lets ← (← getLCtx).decls.toArray.filterMap id |>.filterMapM fun d => return if d.isLet && !d.isImplementationDetail then some d.fvarId else none
  let follows (said? : Option Expr) (wanted : Expr) : TacticM Bool := do
    let target ← match said? with
      | some said => mkArrow said wanted
      | none => pure wanted
    let target ← zetaDeltaFVars target lets
    let g ← (← mkFreshExprSyntheticOpaqueMVar target).mvarId!.tryClearMany facts
    let g ← if said?.isSome then pure (← g.intro `said).2 else pure g
    let found ← isArithmetic g
    saved.restore
    return found
  for goal in goals do
    for wanted in ← conclusionsOf goal do
      if wanted.isConstOf ``False then continue
      let parts ← conclusionsOf claim
      for said in parts do
        if ← withReducible (isDefEq said wanted) then saved.restore; return .it
        if said.hasExprMVar || wanted.hasExprMVar then continue
        let about (e : Expr) : MetaM FVarIdSet := return (collectFVars {} (← zetaDeltaFVars e lets)).fvarSet
        let (inSaid, inWanted) := (← about said, ← about wanted)
        unless inSaid.toList.any inWanted.contains || facts.size < allFacts do continue
        if (← follows (some said) wanted) && !(← follows none wanted) then return .inOtherWords
  saved.restore
  return .nothing

/-- P, Q and R of "P and Q and R" -/
partial def partsOf (fact : Expr) : Array Expr :=
  let fact := fact.consumeMData
  match fact.and? with
  | some (p, q) => partsOf p ++ partsOf q
  | none => #[fact]

/-- The only definition that a reason names -/
private def definitionOf? (reason : ResolvedReason) : Option Name := match reason.parts with
  | #[.definition _ decl none] => some decl
  | _ => none

/-- What a message calls the claim that does not follow: "this", or the only part of "P and Q" or of a calculation that is not clear. -/
private def whichFails (claim : Expr) : TacticM String := withMainContext do
  let parts := partsOf claim
  if parts.size > 1 then
    let facts := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail) |>.map fun d => (d.toExpr, toString d.userName)
    let unclear ← parts.filterM fun part => return (← Logic.follows? part facts).isNone
    if unclear.size == 1 then return ← inWords unclear[0]!
  if distill.namesClaim.get (← getOptions) then inWords claim else return "this"

/-- Three-layer justification engine on a single metavariable `mvarId`. -/
private def justifyGoalCore (factExprs : Array Expr) (reason : ResolvedReason)
    (mvarId : MVarId) : TacticM Justified := do
  let savedGoals ← getGoals
  setGoals [mvarId]
  try
    if let some byMethod ← justifyByMethod factExprs reason mvarId then
      -- Whoever asked looks at the goal, also if the proof was found without it.
      unless ← mvarId.isAssigned do mvarId.assign byMethod.pf
      setGoals savedGoals
      return byMethod
    -- Layer 1a: Direct match using cited facts
    if ← tryDirectMatch factExprs reason mvarId then
      let pf ← instantiateMVars (.mvar mvarId)
      if !pf.hasExprMVar && !pf.hasSorry then setGoals savedGoals; return { pf }
    -- Collect ambient Prop hypotheses (non-admitted first)
    let admMap := (← getGoalTracking).admittedFVars
    let ambient := (← mvarId.withContext getLCtx).decls.toList.reverse.filterMap id
      |>.filter (!·.isImplementationDetail)
    let mut allFactExprs := factExprs
    let groups := [
      ambient.filter (!admMap.contains ·.fvarId),
      ambient.filter (admMap.contains ·.fvarId)
    ]
    for group in groups do
      for decl in group do
        if ← mvarId.withContext (isProp decl.type) then
          let fv := mkFVar decl.fvarId
          if !allFactExprs.contains fv then allFactExprs := allFactExprs.push fv
    -- Layer 1b: Direct match using cited + ambient facts
    if ← tryDirectMatch allFactExprs reason mvarId then
      let pf ← instantiateMVars (.mvar mvarId)
      if !pf.hasExprMVar && !pf.hasSorry then setGoals savedGoals; return { pf }
    -- Layer 1c: Direct registered @[distill_ext] closure for Eq goals
    let goal ← mvarId.withContext (whnf (← mvarId.getType))
    if goal.isAppOfArity ``Eq 3 then
      for extName in ← mvarId.withContext (extLemmasFor goal) do
        let sExt ← saveState
        try
          let sgs ← mvarId.apply (← mkConstWithFreshMVarLevels extName)
          let mut allClosed := true
          for sg in sgs do
            if !(← tryDirectMatch allFactExprs .none sg) then allClosed := false; break
          if allClosed then
            let pf ← instantiateMVars (.mvar mvarId)
            if !pf.hasExprMVar && !pf.hasSorry then
              setGoals savedGoals
              return { pf, defs := #[extName] }
          restoreState sExt
        catch _ => restoreState sExt
    -- Layer 1d: common knowledge that a library brings, if what it asks for is known
    for fact in ← mvarId.withContext (mvarId.getType >>= (factsFor ·)) do
      let before ← saveState
      try
        for asked in ← mvarId.apply (← mkConstWithFreshMVarLevels fact) do
          unless ← tryDirectMatch allFactExprs .none asked do throwError "this is not known"
        let pf ← instantiateMVars (.mvar mvarId)
        if !pf.hasExprMVar && !pf.hasSorry then
          setGoals savedGoals
          return { pf, defs := #[fact] }
      catch _ => pure ()
      restoreState before
    -- "By the definition of a triple, a^2 + b^2 = c^2" is a part of what a fact says, or puts such parts together.
    if let some decl := definitionOf? reason then
      let found? ← mvarId.withContext do
        let facts ← allFactExprs.filterMapM fun f => do
          unless f.isFVar do return none
          return some (f, toString (← f.fvarId!.getUserName))
        let some (found, used) ← Logic.follows? (← mvarId.getType) facts | return none
        let types ← (usedDecls (← getLCtx) found.pf).mapM fun d => instantiateMVars d.type
        let isAbout := (types.push (← instantiateMVars (← mvarId.getType))).any fun type => (partsOf type).any (·.isAppOf decl)
        return if isAbout then some (found, used) else none
      if let some (found, used) := found? then
        mvarId.assign found.pf
        setGoals savedGoals
        return { pf := ← instantiateMVars found.pf, script := #[s!"exact {found.lean}"], defs := used.push decl }
    -- Layer 2: Explicitly cited definition unfolding or theorem application
    setGoals [mvarId]
    let (rec0, defs0) ← applyCitedReason allFactExprs reason
    let mut recordedParts := rec0
    let mut usedDefs := defs0
    let mut method? : Option MethodRun := none
    -- Layer 3: Bounded closer
    if !(← getGoals).isEmpty then
      let byLogic? ← if recordedParts.isEmpty then (← getMainGoal).withContext do
          let facts ← allFactExprs.filterMapM fun f => do
            unless f.isFVar do return none
            return some (f, toString (← f.fvarId!.getUserName))
          -- "Since n = 4, it suffices to show that 2 < 4": there is a proof without the second, and that is not the one that was meant.
          let isStrict := distill.usesAllCited.get (← getOptions)
          let found? ← Logic.follows? (← (← getMainGoal).getType) facts
          return found?.filter fun (found, _) => !isStrict || factExprs.all fun f => !f.isFVar || found.pf.containsFVar f.fvarId!
        else pure none
      if ← tryDirectMatch factExprs .none (← getMainGoal) then
        recordedParts := #[]
      else if let some (found, used) := byLogic? then
        (← getMainGoal).assign found.pf
        recordedParts := #[s!"exact {found.lean}"]
        usedDefs := usedDefs ++ used
      else
        let mut closed := false
        -- 3a: Registry-tracked dsimp + concrete closer
        let s ← saveState
        try
          let (curD, usedUnfolds) ← dsimpGoalWithRegistryTracked (← getMainGoal)
          replaceMainGoal [curD]
          let closedBy ← runConcreteCloser
          -- Lean may see through the definitions by itself.
          let done ← saveState
          restoreState s
          let .ok closer := Parser.runParserCategory (← getEnv) `tactic (asOneTactic (closedBy.replace "; " "\n"))
            | throwError "not a tactic"
          let isPlain ← try evalTactic closer; pure (← getGoals).isEmpty catch _ => pure false
          restoreState done
          if !usedUnfolds.isEmpty && !isPlain then
            let uList := String.intercalate ", " (usedUnfolds.toList.map toString)
            let dsimpStr := s!"dsimp only [{uList}] at *"
            if !recordedParts.contains dsimpStr then recordedParts := recordedParts.push dsimpStr
            usedDefs := usedDefs ++ usedUnfolds
          recordedParts := recordedParts.push closedBy
          closed := true
        catch _ => restoreState s
        -- 3b: Universally quantified local lemma hypothesis
        if !closed then
          let cur ← getMainGoal
          for decl in (← cur.withContext getLCtx).decls.toList.reverse.filterMap id do
            if closed then break
            if !decl.isImplementationDetail then
              let isUniv ← cur.withContext do
                pure ((← isProp decl.type) && (← whnf decl.type).isForall)
              if isUniv then
                let sLoc ← saveState
                try
                  let sgs ← cur.apply (mkFVar decl.fvarId)
                  for sg in sgs do
                    setGoals [sg]
                    if !(← tryDirectMatch allFactExprs .none sg) then
                      let (sgD, _) ← dsimpGoalWithRegistryTracked sg
                      replaceMainGoal [sgD]
                      let _ ← runConcreteCloser
                  setGoals []
                  recordedParts := recordedParts.push <| if sgs.isEmpty then s!"apply {decl.userName}" else
                    s!"apply {decl.userName} <;> first | assumption | rfl | (and_intros <;> assumption) | simp_all"
                  closed := true
                catch _ => restoreState sLoc
        -- 3c: Registered @[distill_ext] fallback (only when subgoals already hold in context)
        if !closed then
          let cur ← getMainGoal
          for extName in ← cur.withContext (cur.getType >>= (extLemmasFor ·)) do
            if !closed then
              let sExt ← saveState
              try
                let sgs ← (← getMainGoal).apply (← mkConstWithFreshMVarLevels extName)
                let mut usedFallback := false
                for sg in sgs do
                  setGoals [sg]
                  if !(← tryDirectMatch allFactExprs .none sg) then
                    usedFallback := true
                    evalTactic (← `(tactic| first | assumption | rfl))
                setGoals []
                let extTac := if usedFallback then s!"apply {extName} <;> first | assumption | rfl"
                  else s!"apply {extName} <;> assumption"
                recordedParts := recordedParts.push extTac
                usedDefs := usedDefs.push extName
                recordImplicitDetail .split "We apply extensionality." s!"apply {extName}"
                closed := true
              catch _ => restoreState sExt
        -- 4: a method that a library brings
        if !closed then
          let run? ← runUncitedMethod? (allFactExprs.filterMap (·.fvarId?))
          method? := run?
          closed := run?.isSome
        -- 5: definitions, objects that are known to exist, and algebra
        let isAboutPowers ← if closed then pure false else isAboutPowers (← getMainGoal)
        let mut mode ← getNumberFacts
        let mut shows : Shows := .nothing
        if isAboutPowers && mode == .free then
          shows ← saysWhatIsToShow (← (← getMainGoal).getType)
          if shows != .nothing then mode := .asked
        -- Of a contradiction, only the last step is left out: whatever is known about numbers could be used for all of the proof.
        let numberFacts : List (MVarId → TacticM (Option MethodRun)) :=
          if ← mvarId.withContext do return (← whnfR (← mvarId.getType)).isConstOf ``False then [runCommonDivisor?, impossibleForAll?] else [runDivisibilityStep?, runRemainders?]
        -- With powers in it, what divides what is found at once or not at all.
        if !closed && distill.uncitedMethods.get (← getOptions) then
          let mut free := if isAboutPowers && mode == .free then numberFacts else if shows == .inOtherWords then [runMultiples?] else []
          -- A step is about what was just said, if that is enough. Only then is it worth looking through everything that is known.
          let ofRecentFacts (search : MVarId → TacticM (Option MethodRun)) (g : MVarId) : TacticM (Option MethodRun) := do
            let before ← saveState
            let recent ← withoutOldFacts g
            if recent == g then return none
            setGoals [recent]
            if let some run ← search recent then return some run
            restoreState before
            return none
          free := free.map fromNeededFacts
          let recent := free.map ofRecentFacts
          -- Two facts that contradict each other are found by logic and arithmetic, unless they are about a common divisor.
          let isPlainContradiction ← (← getMainGoal).withContext do
            return (← whnfR (← getMainTarget)).isConstOf ``False && !(← (← getLCtx).anyM fun d => return ((← instantiateMVars d.type).find? fun e => e.isAppOfArity ``Int.gcd 2 || e.isAppOfArity ``Nat.gcd 2 || e.isAppOfArity ``Nat.Coprime 2).isSome)
          -- "Since squares are 0 or 1 modulo 3" is the way that the author means, and not whatever else would do.
          -- Without a reason, `factExprs` is everything that is known, and what was said further above is no reason of this sentence.
          let saysHow ← mvarId.withContext do factExprs.anyM fun h => do
            let isCited ← match h.fvarId? with
              | some x => pure ((← x.getUserName).toString.startsWith "_distill_cite_")
              | none => pure true
            return isCited && (← instantiateMVars (← inferType h)).isForall
          -- "a is odd, so a^2 = 4k + 1 for some k" is a calculation, and nothing that one has to know about powers.
          let isCalculation ← mvarId.withContext do
            let types := ((← (← getLCtx).decls.toArray.filterMap id |>.filterM fun d => return !d.isImplementationDetail && (← isProp d.type)).map (·.type)).push (← mvarId.getType)
            return !(← types.anyM fun type => return ((← instantiateMVars type).find? fun e =>
              e.isAppOfArity ``Int.gcd 2 || e.isAppOfArity ``Nat.gcd 2 || e.isAppOfArity ``Nat.Coprime 2 || (e.isAppOfArity ``HPow.hPow 6 && e.appArg!.nat?.isNone && !e.appArg!.hasLooseBVars)).isSome)
          -- "b is odd, so b^2 is odd" is a short one. "9 divides 3b^2, so 3 divides b^2" is none, and looking for one would go through everything that is known. So
          -- what says what divides something has little time for it at first.
          let searches ← if isPlainContradiction || saysHow then pure (runBriefRoutine? :: recent ++ free)
            else if !isCalculation then pure (recent ++ free ++ [runBriefRoutine?])
            else if ← saysWhatDivides (← getMainGoal) then
              pure (ofRecentFacts (runBriefRoutine? · 4000) :: recent ++ (runBriefRoutine? · 4000) :: free ++ [runBriefRoutine?])
            else pure (runBriefRoutine? :: recent ++ free)
          for search in runPowers? :: searches do
            if closed then break
            let run? ← search (← getMainGoal)
            method? := run?
            closed := run?.isSome
        if !closed then
          -- "n^2 is even, so n is even", where that is all there is to show
          if isAboutPowers && mode == .asked then
            for search in numberFacts do
              if let some run ← search (← getMainGoal) then
                throwError m!"this is what is to be shown, so Distill asks why it follows. A sentence can give the reason, as in 'by {run.method.name}'"
          let found? ← try mvarId.withContext do falseFor? (← mvarId.getType) catch _ => pure none
          let ofSets? ← mvarId.withContext do howToShow? (← mvarId.getType)
          let hint := (found? <|> ofSets?).getD m!"Say which facts it follows from with 'since', or add a step before it"
          let which ← mvarId.withContext do whichFails (← mvarId.getType)
          throwError m!"Distill cannot see that {which} follows from what is known so far. {hint}"
    let pf ← instantiateMVars (.mvar mvarId)
    if pf.hasExprMVar || pf.hasSorry then throwError "this step leaves something to show"
    setGoals savedGoals
    return { pf, script := recordedParts, defs := usedDefs, method? }
  catch e =>
    setGoals savedGoals
    throw e

/-- Lean often sees through a definition that a sentence cites. The Lean for the step then does not have to unfold it. -/
private def Justified.withoutUnfolding (just : Justified) (claim : Expr) : TacticM Justified := do
  let some first := just.script[0]? | return just
  unless first.startsWith "dsimp only [" do return just
  let rest := just.script.drop 1
  let last ← just.method?.mapM (·.print)
  let text := asOneTactic ("\n".intercalate (rest ++ last.toArray).toList)
  let saved ← saveState
  let g ← mkFreshExprSyntheticOpaqueMVar claim
  let isEnough ← try closes g.mvarId! text catch _ => pure false
  restoreState saved
  return if isEnough then { just with script := rest } else just

/-- Prefer non-admitted hypotheses first; fall back to admitted hypotheses only when needed. -/
private def justifyGoal (factExprs : Array Expr) (reason : ResolvedReason)
    (mvarId : MVarId) : TacticM Justified := do
  let short (just : Justified) : TacticM Justified := mvarId.withContext do just.withoutUnfolding (← mvarId.getType)
  let admMap := (← getGoalTracking).admittedFVars
  let citedUsesAdm := factExprs.any fun fe =>
    let fvs := exprFVarIds fe
    admMap.toList.any fun (fv, _) => fvs.contains fv
  if !admMap.isEmpty && !citedUsesAdm then
    let saved ← saveState
    try
      return ← short (← justifyGoalCore factExprs reason (← clearAdmittedHyps mvarId))
    catch _ => restoreState saved
  short (← justifyGoalCore factExprs reason mvarId)

/-! ## 3. Public Entrypoints (`proveClaimWithAudit` & `resolveCitedFact`) -/

/-- What a reader calls it: "union" for `Distill.Set.Union`. -/
private def named (declName : Name) : CoreM String :=
  return ((findByDecl? (← getEnv) declName).map (·.phrase)).getD (toString declName)

def auditReason (claimType : Expr) (reason : ResolvedReason) (pf : Expr) :
    TacticM Unit := do
  for part in reason.parts do match part with
  | .theoremRef rStx declName =>
    if !pf.getUsedConstants.contains declName then
      Elab.pushInfoLeaf (.ofCustomInfo { stx := rStx, value := Dynamic.mk CitationWarning.mk })
      let claimPp ← inWords claimType
      logWarningAt rStx m!"This gives '{← named declName}' as the reason that {claimPp}, but it is not needed for that."
  | .nameOf rStx name facts =>
    let used := exprFVarIds pf
    if !facts.isEmpty && !facts.any used.contains then
      Elab.pushInfoLeaf (.ofCustomInfo { stx := rStx, value := Dynamic.mk CitationWarning.mk })
      logWarningAt rStx m!"This gives the definition of {name} as the reason that {← inWords claimType}, but it is not needed for that."
  | .definition rStx declName about? =>
    if let some fact := about? then
      if !(exprFVarIds pf).contains fact then
        Elab.pushInfoLeaf (.ofCustomInfo { stx := rStx, value := Dynamic.mk CitationWarning.mk })
        logWarningAt rStx m!"This gives as a reason that {← inWords (← fact.getType)}, but that is not needed to see that {← inWords claimType}."
        continue
    if !(← isDefUsedInProof declName pf claimType) then
      Elab.pushInfoLeaf (.ofCustomInfo { stx := rStx, value := Dynamic.mk CitationWarning.mk })
      let claimPp ← inWords claimType
      logWarningAt rStx m!"This gives the definition of {← named declName} as the reason that {claimPp}, but it is not needed for that."
  | _ => pure ()

/-- The Lean text for a proof. `facts` are the ones that the sentence cites: the proof was found
with other names for them, and those that are not in scope as they are said have to be stated. -/
private def Justified.lean (just : Justified) (facts : Array (FVarId × Name × ResolvedFact) := #[]) :
    TacticM (Sum String String) := do
  if just.method?.isNone then if let some text ← shortProof? just.pf then return .inl text
  let cites (i : Nat) := just.script.any fun line => (line.splitOn s!"_distill_cite_{i}").length > 1
  if just.method?.isNone && !((List.range facts.size).any cites) then
    let script? := if just.script.isEmpty then none else some ("\n".intercalate just.script.toList)
    let found ← match ← finalizeRecordedProof just.pf script? with
      | .inr tac => pure (if tac.startsWith "exact " && !tac.contains '\n' then .inl ((tac.drop 6).toString) else .inr tac)
      | found => pure found
    -- `assumption` in a script can mean a fact that the sentence says first, and that nothing else states.
    unless found matches .inr _ && !just.script.isEmpty && facts.any (·.2.2.pf.fvarId?.isNone) do return found
  let mut rename : List (Name × Name) := []
  let mut stated : Array String := #[]
  let mut avoid : Array Name := #[]
  -- The script can have names of its own.
  let isUsed (name : String) := just.script.any (hasName name) || just.method?.any fun m =>
    (m.tactic.find? fun s => s.isIdent && s.getId == .mkSimple name).isSome
  for (name, fact) in facts.map (·.2) do
    let known? ← fact.pf.fvarId?.mapM (·.getUserName)
    -- If the script takes both the fact and its copy apart, it needs both.
    let known? := known?.filter (!isUsed ·.toString)
    if let some known := known? then rename := (name, known) :: rename
    else
      let mut i := 1
      while (← getLCtx).usesUserName (.mkSimple s!"h{i}") || avoid.contains (.mkSimple s!"h{i}") || isUsed s!"h{i}" do
        i := i + 1
      let new := Name.mkSimple s!"h{i}"
      avoid := avoid.push new
      rename := (name, new) :: rename
      stated := stated.push <| writeLean (← getEnv) `claim [("name", toString new),
        ("type", ← ppExprOneLine fact.prop), ("proof", ← fact.lean?.getDM (formatCleanProofTerm fact.pf))]
  let script := just.script.map fun line => rename.foldl (init := line) fun line (old, new) =>
    line.replace (toString old) (toString new)
  let last ← just.method?.mapM (·.print rename)
  if let (#[], #[line], none) := (stated, script, last) then if line.startsWith "exact " then return .inl (line.drop 6).toString
  return .inr <| "\n".intercalate (stated ++ script ++ last.toArray).toList
where
  hasName (name line : String) : Bool :=
    (line.split fun c => !isIdRest c).toStringList.contains name

/-- What a detail gives as the reason for a proof, and whether it is "the definition of" that. -/
private def Justified.reason? (just : Justified) (cited : ResolvedReason) (exprs : Array Expr)
    (claimType : Expr) : MetaM (Option (String × Bool)) := do
  let env ← getEnv
  let some run := just.method? | inferUsedReason? cited exprs claimType just.pf
  let some (_, phrase, _) := cited.method? | return some (run.method.name, false)
  let names := (cited.parts.filterMap fun
    | .definition _ n _ => (findByDecl? env n).map (·.phrase, true)
    | .theoremRef _ n => (findByDecl? env n).map (·.phrase, false)
    | _ => none).push (phrase, false)
  -- "By definition" does not say of what, and the reader can want to know.
  if names.size == 1 && phrase == "definition" then
    let headsOf (e : Expr) := (partsOf e).filterMap fun part => do
      let part := if part.isAppOfArity ``Not 1 then part.appArg! else part
      let entry ← findByDecl? env (← part.getAppFn.constName?)
      if entry.kind.isTheorem then none else some entry.phrase
    let inClaim := (headsOf claimType).toList.eraseDups
    let heads := if inClaim.isEmpty then (exprs.flatMap headsOf).toList.eraseDups else inClaim
    if let [name] := heads then return some (name, true)
  let words := names.mapIdx fun i (name, isDef) => if isDef && i > 0 then s!"the definition of {name}" else name
  return some (" and ".intercalate words.toList, names[0]!.2)

/-- How much a step may leave unsaid. -/
inductive StepSize where
  /-- A step has to name what it uses, as in a first course on proofs. What the sentence before it said is still in the reader's
  mind, and a calculation explains itself. -/
  | small
  /-- Facts that are known can be left out, but not theorems, and nothing is left to the reader. -/
  | medium
  /-- Distill fills in what it can, and shows it as a detail. -/
  | large
  deriving BEq

register_option distill.stepSize : String := {
  defValue := "large"
  descr := "How much a step may leave unsaid. \"small\": what the last sentence said, and calculations. \"medium\": also facts \
    from further above. \"large\": also theorems and routine steps. What is left unsaid is always shown as a detail."
}

def getStepSize : CoreM StepSize := do
  match distill.stepSize.get (← getOptions) with
  | "small" => return .small
  | "medium" => return .medium
  | "large" => return .large
  | other => throwError "distill.stepSize is \"{other}\", but it can only be \"small\", \"medium\" or \"large\""

/-- "f x = 2 * x for every x" and "x R y if and only if P" say what `f` and `R` are. -/
private partial def saysWhatItIs (fact : Expr) : Bool := match fact.consumeMData with
  | .forallE _ _ b _ => saysWhatItIs b
  | e => (e.eq?.map (·.2.1) <|> e.iff?.map (·.1)).any fun l => l.isApp && l.getAppFn.isFVar

/-- A sentence was read: what it adds is what the next one can use without saying so. -/
def beginSentence : TacticM Unit := do
  if (← getGoals).isEmpty then return
  withMainContext do
    let now ← getLCtx
    modifyGoalTracking fun gt =>
      let last := gt.knownBefore.headD {}
      if now.any fun d => !last.contains d.fvarId then { gt with knownBefore := (now :: gt.knownBefore).take 3 } else gt

/-- What `pf` uses that was said before the last two sentences, and that the step does not name. In a calculation, the reader
sees which value of a variable was put in its place. -/
private def factsFromAbove (pf : Expr) (named : FVarIdSet) (isCalculation : Bool) : TacticM (Array Expr) := do
  -- Before the first sentences, there is only the statement.
  let [now, _, before] := (← getGoalTracking).knownBefore | return #[]
  let mut found := #[]
  for d in usedDecls (← getLCtx) pf do
    if d.isImplementationDetail || named.contains d.fvarId || !(← isProp d.type) then continue
    let type ← instantiateMVars d.type
    if isCalculation && (type.eq?.any fun (_, l, r) => l.isFVar || r.isFVar) then continue
    if !before.contains d.fvarId || !now.contains d.fvarId || saysWhatItIs type then continue
    found := found.push d.type
  return found

/-- "This is a contradiction", from two facts that nobody can still have in mind: if the steps should be small, the sentence has to name them. -/
def warnOfFactsFromAbove (pf : Expr) : TacticM Unit := do
  if (← getStepSize) != .small || (← getGoalTracking).inDetailValidation then return
  let above ← factsFromAbove (← instantiateMVars pf) {} false
  if above.isEmpty then return
  logWarningAt (← getRef) m!"This step uses that {", and that ".intercalate (← above.toList.mapM (inWords ·))}, which was said further above."

/-- Whether a routine step is more than to use definitions and logic, and to compare numbers. If the step names all that it uses, the
reader knows what to look at. -/
private def isLeap (run : MethodRun) (pf : Expr) (named : FVarIdSet) : MetaM Bool := do
  let script := toString run.tactic
  unless ["grind", "grobner", "mul_pos", "mul_nonneg", "mul_emod"].any fun t => (script.splitOn t).length > 1 do return false
  for d in usedDecls (← getLCtx) pf do
    if !d.isImplementationDetail && !named.contains d.fvarId && (← isProp d.type) then return true
  return named.isEmpty

/-- Whether `claim` is "… and `fact` and …". -/
private partial def saysPart (claim fact : Expr) : MetaM Bool := do
  if let some (p, q) := claim.and? then return (← saysPart p fact) || (← saysPart q fact)
  withReducible (withoutModifyingState (isDefEq claim fact))

/-- Whether `pf` only puts together or takes apart what is known. -/
private partial def isSaidAgain (pf : Expr) : Bool :=
  let pf := pf.consumeMData
  match pf.getAppFn, pf.getAppArgs with
  | .fvar _, #[] => true
  | .const ``And.intro _, #[_, _, p, q] => isSaidAgain p && isSaidAgain q
  | .const ``And.left _, #[_, _, p] | .const ``And.right _, #[_, _, p] => isSaidAgain p
  | .proj ``And _ p, #[] => isSaidAgain p
  | _, _ => false

/-- Say how a fact about divisibility follows, step by step. Returns whether there was something to say. -/
private partial def recordNumberSteps (kind : StepKind) (run : MethodRun) (facts : Array Expr) (claim : Expr) (said : Array Expr)
    (start : Tactic.SavedState) : TacticM Bool := do
  if (← getGoalTracking).inDetailValidation then return false
  let saved ← saveState
  let steps ← numberSteps facts claim
  -- What the sentence says itself is no news.
  let steps := steps.filter fun step => !step.claims.all said.contains
  -- One step of plain arithmetic is what the sentence itself says.
  let isArithmetic := run.method.tactics.any (·.isOfKind ``routineTactic)
  if steps.size < (if isArithmetic && !steps.any (·.claims.size > 1) then 2 else 1) then return false
  let sentences ← sentencesFor (nested steps)
  restoreState saved
  recordPassage kind sentences start
where
  sentencesFor (steps : Array NumberStep) : TacticM (Array Explained) := do
  let mut before : Array Expr := #[]
  let mut last : Array Expr := #[]
  let mut sentences := #[]
  for step in steps do
    let isNext := step.facts.any last.contains && step.facts.all before.contains
    let facts ← if isNext then pure #[] else step.facts.mapM (Formula.of ·)
    let claims ← step.claims.mapM (Formula.of ·)
    let isConditional := step.facts.isEmpty && step.reason.isEmpty && step.claims.all (·.isArrow)
    let method? := (allMethods (← getEnv)).find? (·.names.contains step.reason) |>.map ({ · with names := #[step.reason] })
    let move : Move Formula Reason := .claim claims facts { method? } (if isNext then .next else if isConditional then .stated else .plain) (closes := !step.facts.isEmpty)
    let sentence := Phrase.oneLine (← withOptions (distill.saysDivides.set · true) move.say)
    sentences := sentences.push { sentence, why := ← sentencesFor step.why }
    last := step.claims
    before := before ++ step.claims
  return sentences

/-- What was said for the reader of a step -/
private inductive SaidOfStep where
  /-- One sentence, with the reason in it -/
  | sentence (detail? : Option Phrase) (reason? : Option (String × Bool))
  /-- One step after another -/
  | passage

/-- Show what a proof used that the sentence does not say, as a detail of the step. -/
private def sayUnsaid (kind : StepKind) (just : Justified) (cited : ResolvedReason) (claimType : Expr) (stateBefore : Tactic.SavedState)
    (lean : Sum String String) (said : Array Expr) : TacticM SaidOfStep := do
  let used ← usedFacts just.pf
  let mentioned := used.size
  let facts ← if just.method?.isSome then neededFacts used claimType else pure used
  let reason? ← just.reason? cited ((facts.map (·.expr)).push claimType) claimType
  let derivation ← match just.method?, lean with
    | some _, .inr tactic => byBlock <$> leaner claimType tactic
    | none, .inl term => pure term
    | _, _ => try formatCleanProofTerm just.pf catch _ => pure "assumption"
  -- A document with small steps is told what a sentence could say, and that is one sentence.
  if let (some run, true) := (just.method?, (← getStepSize) != .small) then
    if ← recordNumberSteps .detail run (facts.map (·.expr)) claimType said stateBefore then return .passage
  -- `Render` can say more of a justification, from the proof. What was left out here would come back.
  let kind := if facts.size < mentioned then .detail else kind
  return .sentence (← recordDetail kind facts claimType reason? derivation stateBefore (needsReason := just.method?.isSome)) reason?

/-- `sayUnsaid`, and point it out if the steps of this document should be smaller. Only then does the check need to know what the sentence could say. -/
private def recordUnsaid (kind : StepKind) (just : Justified) (cited : ResolvedReason) (named : FVarIdSet)
    (claimType : Expr) (stateBefore : Tactic.SavedState) (lean : Sum String String) (said : Array Expr := #[]) :
    TacticM Unit := do
  if (← getGoalTracking).inDetailValidation then return
  let size ← getStepSize
  if size == .large then
    -- What is known already has no reason to open.
    if cited matches .none then if let .fvar h := (← instantiateMVars just.pf).consumeMData then
      if (← instantiateMVars (← h.getType)) == claimType then return
    return ← sayOnDemand (about? := some (claimType, (← usedFacts just.pf).map (·.expr))) <| discard <| sayUnsaid kind just cited claimType stateBefore lean said
  let .sentence detail? reason? ← sayUnsaid kind just cited claimType stateBefore lean said
    | if let some run := just.method? then if run.method.tactics.any (·.isOfKind ``routineTactic) then if ← isLeap run just.pf named then
        logWarningAt (← getRef) m!"This leaves to the reader why {← inWords claimType}. Say it in more detail"
      return
  let ref ← getRef
  if let some run := just.method? then
    if run.method.tactics.any (·.isOfKind ``routineTactic) then
      if ← isLeap run just.pf named then
        logWarningAt ref m!"This leaves to the reader why {← inWords claimType}. Say it in more detail"
        return
  -- "But n is odd" says again what is known, and reminds the reader of it.
  for d in usedDecls (← getLCtx) just.pf do
    if ← saysPart claimType (← instantiateMVars d.type) then
      modifyGoalTracking fun gt => { gt with knownBefore := gt.knownBefore.map (·.erase d.fvarId) }
  if isSaidAgain just.pf then return
  let unsaid? := if !cited.parts.isEmpty || just.method?.isSome then none else
    reason?.bind fun (name, isDef) => if isDef then none else some name
  let above ← if size == .small then factsFromAbove just.pf named just.method?.isSome else pure #[]
  -- "By the definition of a Pythagorean triple" says which fact is meant.
  let isOf (declName : Name) (type : Expr) := (partsOf type).any (·.isAppOf declName)
  let known ← (← getLCtx).decls.toArray.filterMap id |>.mapM fun d => instantiateMVars d.type
  let above ← above.filterM fun fact => return !(← saysPart claimType fact)
  -- "Since a, b, and c are even" says that a and b are, too.
  let said ← said.flatMapM fun fact => return partsOf (← instantiateMVars fact)
  let above ← above.filterM fun fact => return !(← (partsOf fact).allM fun part => said.anyM (withoutModifyingState <| withReducible <| isDefEq part ·))
  let vars := (collectFVars {} claimType).fvarIds
  let isAboutThis (fact : Expr) := vars.all fact.containsFVar
  let above := above.filter fun fact => !cited.parts.any fun
    | .definition _ declName _ => isOf declName fact &&
      ((known.filter (isOf declName)).size == 1 || (known.filter fun other => isOf declName other && isAboutThis other).size == 1)
    | _ => false
  if unsaid?.isNone && above.isEmpty then return
  let facts := ", and that ".intercalate (← above.toList.mapM (inWords ·))
  let what : MessageData := match unsaid? with
    | some name => name
    | none => m!"that {facts}, which was said further above"
  let mut message := m!"This step uses {what}."
  if let some detail := detail? then
    message := m!"This step uses {what}. It could say:\n  {detail.source}"
    offerReading ref detail.source
  logWarningAt ref message

/-- What facts such as `P ↔ Q` add to the others: `Q` if `P` is one of them, and `Q → P`. -/
private partial def throughEquivalences (facts : Array Expr) : MetaM (Array Expr) := do
  let mut found := #[]
  let mut ways := #[]
  for h in facts do
    let some (p, q) := (← instantiateMVars (← inferType h)).iff? | continue
    for (way, needed) in [(← mkAppM ``Iff.mp #[h], p), (← mkAppM ``Iff.mpr #[h], q)] do
      ways := ways.push way
      if let some pf ← known? needed then found := found.push (mkApp way pf)
  return found ++ ways
where
  /-- `needed` as one of the facts, or as "P and Q" from two of them. -/
  known? (needed : Expr) : MetaM (Option Expr) := do
    for fact in facts do
      if ← withReducible (isDefEq (← inferType fact) needed) then return some fact
    let some (p, q) := needed.and? | return none
    let some hp ← known? p | return none
    let some hq ← known? q | return none
    return some (← mkAppM ``And.intro #[hp, hq])

/-- The theorem that says `prop`, applied to the objects in it: "x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B" is
`Set.mem_union x A B`. Nothing is left to show, so `prop` is an instance of what the theorem says. -/
def statedInLibrary? (prop : Expr) : MetaM (Option Expr) := do
  let saved ← saveState
  try
    let goal ← mkFreshExprSyntheticOpaqueMVar prop
    -- `a = a` is not worth a theorem.
    if ← withReducible <| (observing? goal.mvarId!.refl) <&> (·.isSome) then
      saved.restore
      return none
    let whole (goals : List MVarId) : MetaM (List MVarId) := do
      unless goals.isEmpty do throwError "the theorem says something else"
      return []
    if (← LibrarySearch.librarySearch goal.mvarId! whole (includeStar := false)).isNone then
      let pf ← instantiateMVars goal
      if !pf.hasExprMVar && !pf.hasSorry then return some pf
  catch _ => pure ()
  saved.restore
  return none

/-- Whether `claim` says `p` or something else. -/
private partial def isOneOf (p claim : Expr) : Bool :=
  let sides := if claim.consumeMData.isAppOfArity ``Or 2 then claim.consumeMData.getAppArgs else #[]
  sides.any fun side => side == p || isOneOf p side

/-- Show the goal from these facts, also through an "if and only if" among them. -/
private def justifyThrough (facts : Array Expr) (reason : ResolvedReason) (g : MVarId) : TacticM Justified := do
  let saved ← saveState
  try justifyGoal facts reason g catch e =>
    let more ← g.withContext (throughEquivalences facts)
    if more.isEmpty then throw e
    restoreState saved
    justifyGoal (more ++ facts) reason g

/-- Whether a cited fact is a right reason, although the proof does not use it. "Since b is even" is one where the proof has used that 4 divides b, and "since n ≥ 2"
where it has used that n > 2. Such a reason is right if the step follows from what the sentence names, and not without this fact. Where the sentence leaves something
out, what says the same or more is taken away, and the step has to fail without the cited fact and to work with it. This
can take as long as the step itself, and is only asked before somebody is told that a reason is wrong. -/
private partial def isRightReason (claim : Expr) (reason : ResolvedReason) (cited : Expr) (others : Array Expr) (used : Array FVarId) : TacticM Bool := do
  -- "Since n is even, n is even or n is odd": this is why, also where Lean knows already that one of them holds.
  if isOneOf (← instantiateMVars cited) (← instantiateMVars claim) then return true
  let start ← saveState
  let goals ← getGoals
  let attempt {α} (act : TacticM (Option α)) : TacticM (Option α) := do
    let found? ← tryCatchRuntimeEx (withTimeLimit 30000 act) fun _ => return none
    start.restore
    return found?
  -- The goal `target` without the facts in `gone`
  let goalWithout (target : Expr) (gone : Array FVarId) : TacticM MVarId := do
    (← mkFreshExprSyntheticOpaqueMVar target).mvarId!.tryClearMany gone
  let factsIn (lctx : LocalContext) : MetaM (Array FVarId) :=
    lctx.decls.toArray.filterMap id |>.filterMapM fun d => return if !d.isImplementationDetail && (← isProp d.type) then some d.fvarId else none
  let all ← factsIn (← getLCtx)
  let saysAsMuch (h : FVarId) : TacticM Bool := do
    let some d := (← getLCtx).find? h | return false
    unless ← isProp d.type do return false
    let g ← goalWithout cited (all.filter (· != h))
    return (← attempt do setGoals [g]; return (← runRoutine? g).map fun _ => ()).isSome
  -- The facts that a proof from what is left uses
  let shownBy (target : Expr) (gone : Array FVarId) : TacticM (Option (Array FVarId)) := do
    -- Without a name, no tactic could be given it.
    let g ← goalWithout target gone
    let g ← if target.isArrow then (·.2) <$> g.intro ((← getLCtx).getUnusedName `cited) else pure g
    attempt <| g.withContext do
      let facts ← factsIn (← getLCtx)
      let just ← justifyThrough (facts.reverse.map mkFVar) reason g
      return some (exprFVarIds just.pf).toArray
  -- What the sentence names is enough by itself, and is not without this.
  let followsFrom (props : Array Expr) : TacticM Bool := do
    let g ← goalWithout (← props.foldrM (fun p target => mkArrow p target) claim) all
    let names ← (List.range props.size).mapM fun i => return (← getLCtx).getUnusedName (.mkSimple s!"cited{i}")
    let (_, g) ← g.introN props.size names
    return (← attempt <| g.withContext do return some (← justifyThrough ((← factsIn (← getLCtx)).reverse.map mkFVar) reason g)).isSome
  let rec go (gone used : Array FVarId) : TacticM Bool := do
    let more ← used.filterM fun h => return !gone.contains h && (← saysAsMuch h)
    if more.isEmpty then return false
    let gone := gone ++ more
    match ← shownBy claim gone with
    | some used => go gone used
    | none => return (← shownBy (← mkArrow cited claim) gone).isSome
  try ((followsFrom (others.push cited) <&&> (not <$> followsFrom others)) <||> go #[] used) finally
    start.restore
    setGoals goals

/-- The Lean of a sentence in a detail. That of a whole step is made shorter where it is shown, and nobody does that for a detail. -/
private def shorterInDetail (claim : Expr) (lean : Sum String String) : TacticM (Sum String String) := do
  let gt ← getGoalTracking
  match lean with
  | .inr tactics => if gt.inDetailValidation && gt.captured?.isSome then .inr <$> leaner claim tactics else return lean
  | .inl _ => return lean

/-- Synthesize a proof of `claimType` from `facts` and `reason`, enforcing `must_use` warnings,
admitted-dependency tracking, validated detail recording, and derived Lean recording. -/
private def proveReading (claimType : Expr) (facts : Array ResolvedFact) (reason : ResolvedReason) :
    TacticM JustificationResult := withMainContext do
  let stateBefore ← saveState
  if facts.isEmpty then
    let mvar ← mkFreshExprSyntheticOpaqueMVar claimType
    let mut ctxFacts : Array Expr := #[]
    for d in (← getLCtx).decls.toList.reverse.filterMap id do
      if !d.isImplementationDetail && (← isProp d.type) then
        ctxFacts := ctxFacts.push (mkFVar d.fvarId)
    let just ← justifyGoal ctxFacts reason mvar.mvarId!
    let pf := just.pf
    auditReason claimType reason pf
    recordAdmittedDependency pf
    let recordedLean ← shorterInDetail claimType (← just.lean)
    let usesFacts := !(← usedFacts pf).isEmpty
    if usesFacts || (just.method?.isSome && reason.method?.isNone) then
      recordUnsaid .justification just reason {} claimType stateBefore recordedLean
    return { pf := pf, usedFVars := exprFVarIds pf, usedDefs := just.defs, recordedLean }
  let wrappedType := facts.reverse.foldl (init := claimType) fun acc f =>
    mkForall `_distill_cite .default f.prop acc
  let outerMVar ← mkFreshExprSyntheticOpaqueMVar wrappedType
  let mut curGoal := outerMVar.mvarId!
  let mut freshIds : Array FVarId := #[]
  let mut freshNames : Array Name := #[]
  for i in [:facts.size] do
    let name := Name.mkSimple s!"_distill_cite_{i}"
    let (fid, nextGoal) ← curGoal.intro name
    freshIds := freshIds.push fid
    freshNames := freshNames.push name
    curGoal := nextGoal
  let freshExprs := freshIds.map mkFVar
  let just ← do
    let saved ← saveState
    try
      justifyGoal freshExprs reason (← clearUncited curGoal freshIds)
    catch _ =>
      restoreState saved
      justifyThrough freshExprs reason curGoal
  let usedInner := exprFVarIds just.pf
  for i in [:facts.size] do
    let f := facts[i]!
    let fid := freshIds[i]!
    let usedOrig := f.pf.isFVar && usedInner.contains f.pf.fvarId!
    -- "Since P and Q" also cites a fact that says both.
    let usedInConjunction ← usedInner.toArray.anyM fun fv => do
      -- Facts that were only introduced for this proof are not in context here.
      let some d := (← getLCtx).find? fv | return false
      return ((← Formula.of d.type).conjuncts).contains (← instantiateMVars f.prop)
    -- "Since a and b are even" can be known one by one as well, and then the proof uses those. "Since a and d are even" is wrong if only a matters.
    let parts := (← Formula.of f.prop).conjuncts
    let usedInParts ← if parts.size < 2 then pure false else do
      let known ← usedInner.toArray.filterMapM fun fv => do return (← (← getLCtx).find? fv |>.mapM fun d => instantiateMVars d.type)
      let parts ← parts.mapM instantiateMVars
      pure <| parts.all known.contains
    -- "Since x ∈ A and y ∈ B, x ∈ A" says where that is from, if "x ∈ A and y ∈ B" is one fact.
    let saysWhereFrom ← do
      let claim ← instantiateMVars claimType
      let cited ← facts.mapM fun g => instantiateMVars g.prop
      let isFrom (d : LocalDecl) : TacticM Bool := do
        let whole := (← Formula.of (← instantiateMVars d.type)).conjuncts
        return whole.size > 1 && whole.contains claim && whole.contains (← instantiateMVars f.prop) && whole.all cited.contains
      (← getLCtx).anyM fun d => if d.isImplementationDetail then return false else isFrom d
    let isUsed := usedInner.contains fid || usedOrig || usedInConjunction || usedInParts || saysWhereFrom
    -- What a library says is no claim of the writer, and Lean may know it in another way.
    if isUsed then continue
    -- "Since 3b^n = 4c^n - 2a^n is even" is one reason, and the step can use either part of it.
    let isSameReason (j : Nat) : Bool :=
      let g := facts[j]!
      let (p, q) := (f.prop.consumeMData, g.prop.consumeMData)
      let saysMoreOf (eq other : Expr) := eq.isAppOfArity ``Eq 3 && (other.find? (· == eq.getArg! 1)).isSome
      j != i && f.stx.getPos?.isSome && f.stx.getPos? == g.stx.getPos? && (saysMoreOf p q || saysMoreOf q p) && (usedInner.contains freshIds[j]! || g.pf.isFVar && usedInner.contains g.pf.fvarId!)
    if (List.range facts.size).any isSameReason then continue
    let isTheorem ← if f.fvarIds.isEmpty && !f.pf.isFVar then pure (← statedInLibrary? f.prop).isSome else pure false
    if !isTheorem && !(← isRightReason claimType reason f.prop ((facts.eraseIdxIfInBounds i).map (·.prop)) (usedInner.toArray.filter (!freshIds.contains ·))) then
      Elab.pushInfoLeaf (.ofCustomInfo { stx := f.stx, value := Dynamic.mk CitationWarning.mk })
      let factPp ← inWords f.prop
      let claimPp ← inWords claimType
      logWarningAt f.stx m!"This gives as a reason that {factPp}, but that is not needed to see that {claimPp}."
  let finalPf ← instantiateMVars (mkAppN (← instantiateMVars outerMVar) (facts.map (·.pf)))
  if finalPf.hasExprMVar || finalPf.hasSorry then throwError "this step leaves something to show"
  let cited := (freshIds.zip (freshNames.zip facts)).filter (usedInner.contains ·.1)
  let just := { just with pf := finalPf }
  auditReason claimType reason finalPf
  recordAdmittedDependency finalPf
  let citedFvs : FVarIdSet := facts.foldl (init := {}) fun acc f =>
    let a := f.fvarIds.foldl (init := acc) (·.insert ·)
    if f.pf.isFVar then a.insert f.pf.fvarId! else a
  let usedFinal := exprFVarIds finalPf
  let mut hasUncitedHyp := false
  for ld in usedDecls (← getLCtx) finalPf do
    if !ld.isImplementationDetail && !citedFvs.contains ld.fvarId then
      if ← isProp ld.type then hasUncitedHyp := true
  let recordedLean ← shorterInDetail claimType (← just.lean cited)
  if hasUncitedHyp || (just.method?.isSome && reason.method?.isNone) then
    recordUnsaid .justification just reason citedFvs claimType stateBefore recordedLean (said := facts.map (·.prop))
  return { pf := finalPf, usedFVars := usedFinal, usedDefs := just.defs, recordedLean }

/-- `proveReading`, with a warning if the claim follows only because the facts contradict each other. -/
private def proveDirectly (claimType : Expr) (facts : Array ResolvedFact) (reason : ResolvedReason) :
    TacticM JustificationResult := do
  let saved ← saveState
  let before ← refusals.get
  try
    withOptions (distill.directReasons.set · true) <|
      proveReading claimType facts reason
  catch e =>
    -- Without this, everything would be tried a second time for each claim that does not follow.
    if (← refusals.get) == before then throw e
    let failed ← saveState
    restoreState saved
    let some proved ← observing? (proveReading claimType facts reason) | failed.restore; throw e
    logWarning "This follows only because the facts so far contradict each other, and from those everything \
      follows. Say which facts it comes from with \"since\", or say that this is a contradiction."
    return proved

@[inherit_doc proveReading]
partial def proveClaimWithAudit (claimType : Expr) (facts : Array ResolvedFact) (reason : ResolvedReason) :
    TacticM JustificationResult := do
  -- That nothing smaller is a solution is said to be used where it is used. Everywhere else, a search would only try it for all numbers there are.
  if let some (h, _) ← withMainContext smallest? then
    let isCited := facts.any (·.pf.containsFVar h.fvarId) || reason.parts.any fun | .nameOf _ _ facts => facts.contains h.fvarId | _ => false
    unless isCited do
      let goals ← getGoals
      let g ← getMainGoal
      let here ← g.withContext do mkFreshExprSyntheticOpaqueMVar (← g.getType)
      let without ← here.mvarId!.tryClear h.fvarId
      if without != here.mvarId! then
        setGoals [without]
        try return ← withMainContext (proveClaimWithAudit claimType facts reason)
        finally setGoals goals
  let readings := reason.readings
  if let #[reading] := readings then return ← proveDirectly claimType facts reading
  let mut failure? : Option Exception := none
  for reading in readings do
    let s ← saveState
    try
      let proved ← proveDirectly claimType facts reading
      if reading.theorems.all proved.pf.getUsedConstants.contains then
        for part in reading.parts do if let .theoremRef stx declName := part then addConstInfo stx declName
        return proved
      restoreState s
    catch e =>
      restoreState s
      failure? := some e
  throw (failure?.getD (.error .missing "none of the theorems with this name proves this step"))

/-- Resolve a cited fact in the current local context (direct match, conjunction/projection,
or bounded closer). -/
def resolveCitedFact (stx : Syntax) : TacticM ResolvedFact := withMainContext do
  let stateBefore ← saveState
  let prop ← Term.withoutErrToSorry <| Term.elabTermEnsuringType (← distillPropToTerm stx) (some (mkSort Level.zero))
  if prop.hasSorry then return { stx, prop, pf := ← mkSorry prop true, fvarIds := #[] }
  modifyGoalTracking fun gt => { gt with cited := gt.cited.push prop }
  let mut matched? ← findLocalMatch prop
  if matched?.isNone then
    let s ← saveState
    try
      let propWhnf ← whnf prop
      if propWhnf.isAppOfArity ``And 2 then
        if let some (pfL, fvsL, _) ← findLocalMatch propWhnf.appFn!.appArg! then
          if let some (pfR, fvsR, _) ← findLocalMatch propWhnf.appArg! then
            let conj ← mkAppM ``And.intro #[pfL, pfR]
            if ← isDefEq (← inferType conj) prop then
              matched? := some (conj, fvsL ++ fvsR, none)
    catch _ => restoreState s
  Term.synthesizeSyntheticMVarsNoPostponing
  let prop ← instantiateMVars prop
  if let some (pf, fvs, projSrc?) := matched? then
    let pf ← instantiateMVars pf
    if let some srcTy := projSrc? then
      -- "P and Q" already says `P`. Only a part that a definition hides is worth a detail.
      let source ← Formula.of srcTy
      unless source.conjuncts.contains prop do recordDerivation .projection #[source] prop pf .none stateBefore
    return { stx, prop, pf := pf, fvarIds := fvs }
  let s ← saveState
  try
    let m ← mkFreshExprSyntheticOpaqueMVar prop
    -- "Since squares are 0 or 1 modulo 3": what holds for all numbers is a fact that the author knows, and nothing that this proof should have shown.
    let isGeneral := prop.isForall && !prop.hasFVar
    -- What is known of the numbers here has nothing to do with it.
    let m ← if !isGeneral then pure m else do
      let known ← (← getLCtx).decls.toArray.filterMap id |>.filterMapM fun d => return if !d.isImplementationDetail && (← isProp d.type) then some d.fvarId else none
      pure (.mvar (← m.mvarId!.tryClearMany known))
    let just ← withOptions (fun o => if isGeneral then distill.numberFacts.set o "free" else o) (justifyGoal #[] .none m.mvarId!)
    let pf ← instantiateMVars just.pf
    if !pf.hasExprMVar && !pf.hasSorry then
      let lean ← just.lean
      unless isSaidAgain pf do recordUnsaid .inferredFact { just with pf } .none {} prop stateBefore lean
      return { stx, prop, pf := pf, fvarIds := #[], lean? := match lean with | .inr tac => some (if tac.contains '\n' then byBlock tac else s!"(by {tac})") | .inl term => some (if term.startsWith "by " then s!"({term})" else term) }
    restoreState s
  catch _ => restoreState s
  if let some pf ← statedInLibrary? prop then
    recordAdmittedDependency pf
    return { stx, prop, pf, fvarIds := #[] }
  throwErrorAt stx "it has not been shown that {← inWords prop}"

end Distill.English
