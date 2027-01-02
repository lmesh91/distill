import Distill.Informalize.Eliminations
import Distill.Informalize.GivenCase
import Distill.Informalize.PlannedStep
import Distill.Informalize.Trace

/-!
# Explaining proof terms

A proof term is taken apart into steps: `fun x hx => …` introduces, `⟨a, h⟩` shows parts, `match`
considers cases, and what is left is a claim with the facts and theorems that it uses.
-/

namespace Distill.Informalize

open Lean Meta Elab Distill.Core

def collectAdmittedDepsFor
    (admittedFVars : Std.HashMap FVarId (Array Nat)) (e : Expr) : Array Nat :=
  (Lean.collectFVars {} e).fvarIds.foldl (init := #[]) fun acc fv =>
    match admittedFVars[fv]? with
    | some ds => mergeNatDeps acc ds
    | none => acc

/-- Detect `Or.elim` / `Or.casesOn` / `Or.rec` applied to a disjunction scrutinee,
returning `(leftProp, rightProp, scrutinee, some (leftBranch, rightBranch))` when branches are
present. -/
partial def findOrElimInfo? (e : Expr) :
    Option (Expr × Expr × Expr × Option (Expr × Expr)) :=
  let e := e.consumeMData.headBeta
  let fn := e.getAppFn
  let args := e.getAppArgs
  if (fn.isConstOf ``Or.elim || fn.isConstOf ``Or.casesOn || fn.isConstOf ``Or.rec) &&
     args.size >= 4 then
    let branches? := if args.size >= 6 then some (args[4]!, args[5]!) else none
    some (args[0]!, args[1]!, args[3]!, branches?)
  else
    match e with
    | .letE _ _ _ b _ => findOrElimInfo? b
    | _ => none

/-- Whether `proof` shows y = x from x = y. Nobody says that as a step. -/
private def isTurnedAround (claim proof : Expr) : MetaM Bool := do
  let some (_, x, y) := claim.eq? | return false
  -- The tactics in it can have more to say.
  let env ← getEnv
  if isOpaqueProof env proof && (methodOfProof? env proof).isNone then return false
  let #[fact] ← (← supportOf proof true).filterM fun e => pure !e.isMVar <&&> isProof e | return false
  unless fact.isFVar do return false
  let some (_, a, b) := (← instantiateMVars (← inferType fact)).eq? | return false
  return x == b && y == a

mutual

/-- Walk a compound proof term `Expr` and unfold nontrivial proof subterms into folded child steps
under a structural `We show that P.` goal step; returns `none` for simple single-sentence proofs. -/
partial def planCompoundClose (env : Environment) (declName : Name)
    (lctxBefore : LocalContext) (span : RpcSpan) (goalType val : Expr)
    (idx : Nat := 0) (isGen : Bool := false)
    (admittedDeps : Array Nat := #[]) : MetaM (Option PlannedStep) := do
  let val ← instantiateMVars val
  if (methodOfProof? env val).isSome then return none
  let valClean := val.consumeMData
  if !valClean.isApp || isReflProof valClean then return none
  let origin := if isGen then .generated else .authored
  let trace (claim proof : Expr) : MetaM (Array (Move Formula Reason)) := do
    if (methodOfProof? env proof).isNone then return #[]
    try traceProof { declName, claim, proof } catch _ => return #[]
  let calcSteps := calcSteps goalType valClean
  if calcSteps.size ≥ 2 then
    let some chain ← calcChain declName calcSteps | return none
    -- A step that needs a proof of its own has it inside.
    let mut children := #[]
    let mut traces := #[]
    for (claim, proof) in calcSteps do
      traces := traces ++ (← trace claim proof)
      if let some inside ← planCompoundClose env declName lctxBefore span claim proof children.size true then
        children := children.push inside
      else if isOpaqueProof env proof && !isReflProof proof then
        children := children.push (← planPart env declName span claim proof children.size)
    -- What a step inside says of every n does not have to be said twice.
    let isInside (f : Formula) := children.any fun c => c.concludes?.any (· == f.expr)
    let chain := match chain with
      | .calculate start links => .calculate start <| links.map fun l =>
        if isInside l.claim then { l with facts := l.facts.filter (!·.isLong) } else l
      | m => m
    let step := mkLeanStep idx (.move chain) span (.exact (← Formula.of valClean)) children
      (origin := origin) (admittedDeps := admittedDeps) (concludes? := some goalType)
    return some { step with trace := traces }
  if isRewriting valClean then
    if isUnsupportedTerm env valClean then return none
    let chain ← calculation declName goalType valClean
    let #[.calculate start links] := chain | return none
    if goalType.eq?.isNone || links.size < 2 then return none
    return some <| mkLeanStep idx (.move (.calculate start links)) span (.exact (← Formula.of valClean))
      (origin := origin) (folded := isGen) (admittedDeps := admittedDeps) (concludes? := some goalType)
  -- "x ∈ A and f x = y" is two facts, not a step. What a theorem that is never mentioned makes of
  -- `fun x => …` is only another way to write it.
  let rec partsOf (a aTy : Expr) : MetaM (Array (Expr × Expr)) := do
    let some c := a.consumeMData.getAppFn.constName? | return #[(a, aTy)]
    if (methodOfProof? env a).isSome || !(c == ``And.intro || c == ``id || isObvious env c) then return #[(a, aTy)]
    let inside ← (← collectDirectProofArgs a).flatMapM fun (a, aTy) => partsOf a aTy
    let isSame := match inside with
      | #[(inner, _)] => inner.consumeMData.isLambda
      | _ => false
    return if c == ``And.intro || isSame then inside else #[(a, aTy)]
  let proofArgs ← collectDirectProofArgs valClean
  -- "P, Q, and R" has three parts, however Lean pairs them.
  let rec conjuncts (a aTy : Expr) : MetaM (Array (Expr × Expr)) := do
    if !a.consumeMData.isAppOfArity ``And.intro 4 then return #[(a, aTy)]
    (← collectDirectProofArgs a.consumeMData).flatMapM fun (a, aTy) => conjuncts a aTy
  let proofArgs ← if valClean.isAppOf ``And.intro then proofArgs.flatMapM fun (a, aTy) => conjuncts a aTy else
    proofArgs.flatMapM fun (a, aTy) => partsOf a aTy
  -- "f x = f x" goes without saying, unless it is a part of what we show.
  let proofArgs := if valClean.isAppOf ``And.intro then proofArgs else proofArgs.filter fun (_, aTy) =>
    !(aTy.eq?.any fun (_, x, y) => x == y) && !(aTy.heq?.any fun (_, x, _, y) => x == y)
  -- A reader sees a part of "P and Q" in the fact.
  let steps ← proofArgs.filterM fun (a, aTy) => return !(← isTrivialProofArg a) && !(← isVisiblePart a) && !(← isTurnedAround aTy a)
  if steps.isEmpty then return none
  -- What is left uses the claims of these steps, which stand for their proofs.
  let claimed ← steps.mapM fun (a, aTy) => return (a, ← mkFreshExprMVar aTy)
  let rest := valClean.getAppArgs.map (·.replace fun a => (claimed.find? (·.1 == a)).map (·.2))
  let outer := mkAppN valClean.getAppFn rest
  if isUnsupportedTerm env outer then return none
  let goal ← Formula.of goalType
  let mut children : Array PlannedStep := #[]
  let mut prevShape? : Option (Option Name × Array Name × Nat) := none
  for (a, aTy) in steps do
    let nested? ← planCompoundClose env declName lctxBefore span aTy a children.size true
    if let some nested := nested? then
      children := children.push nested
      prevShape? := none
    -- `have h : p := …; …` has steps too.
    else if isUnsupportedTerm env a || a.consumeMData.isLet then
      children := children.push (← planPart env declName span aTy a children.size)
      prevShape? := none
    else
      let (cited, reason) ← analyzeProofTerm declName lctxBefore aTy a
      let shape := (reason.definition?.map (·.declName), reason.theorems.map (·.declName), cited.size)
      let isSimilar := prevShape? == some shape && !reason.isNone
      prevShape? := some shape
      let claim ← Formula.of aTy
      let action := .move <| .claim #[claim] (← cited.mapM (Formula.of ·)) reason
        (if isSimilar then .similarly else .plain) (closes := false)
      let step := mkLeanStep children.size action span (.have "_" claim (← Formula.of a))
        (origin := .generated) (folded := true) (concludes? := some aTy)
      children := children.push { step with trace := ← trace aTy a }
  let (cited, outerReason) ← analyzeProofTerm declName lctxBefore goalType outer
  let manner := if isProjectionProof valClean && outerReason.isNone then .inParticular else .plain
  let conclude := .move <| closingMove goal (← cited.mapM (Formula.of ·)) outerReason manner
  let source := .exact (← Formula.of valClean)
  children := children.push <| mkLeanStep children.size conclude span source
    (origin := .generated) (folded := true) (concludes? := some goalType)
  let (_, allReasons) ← analyzeProofTerm declName lctxBefore goalType valClean
  -- A preview of the reasons inside, if there are few.
  let preview := if allReasons.theorems.size ≤ 3 then allReasons.theorems else #[]
  return some <| mkLeanStep idx (.move (.prove goal { theorems := preview })) span source
    (children := children) (origin := origin)
    -- A part without an explanation is never out of sight.
    (folded := isGen && children.all (·.folded))
    (admittedDeps := admittedDeps) (concludes? := some goalType)

/-- A part that needs a proof of its own, of several steps, such as `fun x hx => ⟨f x, …⟩`. -/
partial def planPart (env : Environment) (declName : Name) (span : RpcSpan) (claim proof : Expr) (idx : Nat) :
    MetaM PlannedStep := do
  let term := StepSource.term (← Formula.of proof)
  let inside ← planExprProof env declName span claim proof
  let said ← Formula.of claim
  if !inside.any fun p => p.block?.isSome || !(p.action matches .opaque .. | .move (.introduce _)) then
    let action := match inside with
      | #[{ action := .opaque _ _ facts reason, .. }] => .opaque true said facts reason
      | _ => .opaque true said
    return mkLeanStep idx action span term (origin := .generated)
  return mkLeanStep idx (.move (.prove said {})) span term inside (origin := .generated)
    (concludes? := some claim) (isAdmitted := inside.any (·.isAdmitted))

/-- The steps of a proof term. Where tactics made it and it has no explanation, a step with `block?` says
which goal they were for. -/
partial def planExprProof (env : Environment) (declName : Name) (span : RpcSpan)
    (goalType proof : Expr) (startIdx : Nat := 0)
    (admittedFVars : Std.HashMap FVarId (Array Nat) := {}) : MetaM (Array PlannedStep) := do
  let steps ← planUnmarked env declName span goalType proof startIdx admittedFVars
  let some goal := goalOfProof? proof | return steps
  if steps.all (·.isExplained) then return steps
  return #[{ mkLeanStep startIdx (.opaque true (← Formula.of goalType)) span (.written "") steps with block? := goal }]

/-- Decompose a term-mode proof (lambdas, `have`/`let`, `sorry`, applications) into structured
`PlannedStep`s, falling back conservatively on unsupported constructs (induction, tactics) to
`.opaque`. -/
partial def planUnmarked (env : Environment) (declName : Name) (span : RpcSpan)
    (goalType proofTerm : Expr) (startIdx : Nat := 0)
    (admittedFVars : Std.HashMap FVarId (Array Nat) := {}) : MetaM (Array PlannedStep) := do
  let proofTerm ← instantiateMVars proofTerm
  let goalType ← instantiateMVars goalType
  let proofTerm := if (methodOfProof? env proofTerm).isNone then proofTerm.consumeMData else proofTerm
  let term := StepSource.term (← Formula.of proofTerm)
  if proofTerm.isLambda then
    return ← lambdaTelescope proofTerm fun fvars body => do withLCtx (← namedByGoal fvars goalType) (← getLocalInstances) do
      let decls ← fvars.mapM (·.fvarId!.getDecl)
      let lctxClean ← withReadableNames (← getLCtx)
      withLCtx lctxClean (← getLocalInstances) do
        let cleanDecls := decls.map fun d => lctxClean.get! d.fvarId
        let introNames := (cleanDecls.filter (!·.type.isSort)).map (·.userName.eraseMacroScopes)
        let mut expectedBodyTy := goalType
        for fv in fvars do
          let tyWhnf ← whnf expectedBodyTy
          if tyWhnf.isForall then
            expectedBodyTy := tyWhnf.bindingBody!.instantiate1 fv
          else
            expectedBodyTy ← inferType body
            break
        let intros ← introMoves cleanDecls (towardsFalse := expectedBodyTy.consumeMData.isFalse)
        let intros := intros.mapIdx fun i m =>
          mkLeanStep (startIdx + i) (.move m) span (if i == 0 then .intro introNames else .written "")
        return intros ++ (← planExprProof env declName span expectedBodyTy body (startIdx + intros.size) admittedFVars)
  if let .letE n t v b _ := proofTerm then
    if !(← isProp t) then
      return ← planExprProof env declName span goalType (b.instantiate1 v) startIdx admittedFVars
    let lctxBefore ← getLCtx
    let claim ← Formula.of t
    let nm := cleanBinderName n true 0
    let vHasSorry := hasSorryExpr v
    let vDeps := collectAdmittedDepsFor admittedFVars v
    let source := StepSource.have nm claim (← Formula.of v)
    let derive (cited : Array Formula) (reason : Reason) : PlannedAction :=
      .move (.claim #[claim] cited reason .plain (closes := false))
    let vStep : PlannedStep ←
      if vHasSorry then
        let gapChild := mkLeanStep 0 (.move .omit) span (.written "sorry") (isAdmitted := true)
        pure <| mkLeanStep startIdx (derive #[] {}) span source
          (children := #[gapChild]) (concludes? := some t) (isAdmitted := true)
      else if isOpaqueProof env v then
        let inside ← planExprProof env declName span t v
        pure <| mkLeanStep startIdx (if inside.size ≥ 2 || inside.any (·.block?.isSome) then .move (.prove claim {}) else derive #[] {}) span source
          (children := inside) (admittedDeps := vDeps) (concludes? := some t)
      else
        let (cited, reason) ← analyzeProofTerm declName lctxBefore t v
        pure <| mkLeanStep startIdx (derive (← cited.mapM (Formula.of ·)) reason) span source
          (admittedDeps := vDeps) (concludes? := some t)
    return ← withLetDecl (Name.mkSimple nm) t v fun fv => do
      let admitted' :=
        if vHasSorry then admittedFVars.insert fv.fvarId! #[startIdx + 1]
        else if !vDeps.isEmpty then admittedFVars.insert fv.fvarId! vDeps
        else admittedFVars
      let tail ←
        planExprProof env declName span goalType (b.instantiate1 fv) (startIdx + 1) admitted'
      return #[vStep] ++ tail
  if hasSorryExpr proofTerm then
    return #[mkLeanStep startIdx (.move .omit) span term (isAdmitted := true)]
  let leafDeps := collectAdmittedDepsFor admittedFVars proofTerm
  let goal ← Formula.of goalType
  if let some parts := contradicting? proofTerm then
    return #[mkLeanStep startIdx (.move (← contradictionBy declName parts)) span term (admittedDeps := leafDeps)]
  if let some elimination ← elimination? proofTerm then
    -- `fin_cases` takes apart a fact that a method knows, "i is 0 or 1", and the cases follow a list.
    if let #[target] := elimination.targets then if let some method := methodOfProof? env target then
      let (cited, _) ← analyzeProofTerm declName (← getLCtx) goalType proofTerm method
      return #[mkLeanStep startIdx (← concludeWith goal cited { method? := method } false false) span term
        (admittedDeps := leafDeps) (concludes? := some goalType)]
    if let some steps ← planElimination env declName span goal elimination term startIdx admittedFVars then
      return steps.map fun s => { s with admittedDeps := leafDeps }
  if let (``Exists.intro, #[_, p, value, proof]) := proofTerm.consumeMData.getAppFnArgs then
    if (← whnfR goalType).isAppOf ``Exists then
      return ← planWitness env declName span p value proof startIdx admittedFVars
  if let (``Iff.intro, #[p, q, there, back]) := proofTerm.consumeMData.getAppFnArgs then
    let direction (idx : Nat) (a b proof : Expr) : MetaM PlannedStep := do
      let goal ← mkArrow a b
      let kids ← planExprProof env declName span goal proof 0 admittedFVars
      return mkLeanStep idx (.branch (← Formula.of goal)) span term (children := kids)
        (admittedDeps := leafDeps) (isAdmitted := kids.any (·.isAdmitted))
    let first ← direction (startIdx + 1) p q there
    let second ← direction (startIdx + 2) q p back
    let parts := #[← Formula.of (← mkArrow p q), ← Formula.of (← mkArrow q p)]
    return #[mkLeanStep startIdx (.move (.split parts .directions {})) span term
      (admittedDeps := leafDeps), first, second]
  let comp? ←
    planCompoundClose env declName (← getLCtx) span goalType proofTerm startIdx false leafDeps
  if let some comp := comp? then
    return #[comp]
  if isOpaqueProof env proofTerm then
    if let some steps ← planOuter env declName span goalType proofTerm startIdx admittedFVars then
      return steps.map fun s => { s with admittedDeps := leafDeps }
    let (facts, reason) ← usesOf declName (← getLCtx) goalType proofTerm
    return #[mkLeanStep startIdx (.opaque true goal facts reason) span term (admittedDeps := leafDeps)]
  let (cited, reason) ← analyzeProofTerm declName (← getLCtx) goalType proofTerm
  let isAssump := proofTerm.consumeMData.isFVar
  let action ← concludeWith goal cited reason isAssump (isProjectionProof proofTerm)
  return #[mkLeanStep startIdx action span term (admittedDeps := leafDeps)
    (concludes? := some goalType) (isTrivialConclude := isAssump && reason.isNone)]

/-- The fields of a structure, which its definition asks for: `{ map_add := …, map_zero := … }`. -/
partial def planStructure (env : Environment) (declName : Name) (span : RpcSpan) (goalType proof : Expr)
    (startIdx : Nat) (admittedFVars : Std.HashMap FVarId (Array Nat)) : MetaM (Option (Array PlannedStep)) := do
  let some (.ctorInfo info) := proof.getAppFn.constName?.bind env.find? | return none
  let fields := proof.getAppArgs.extract info.numParams
  unless isStructure env info.induct && fields.size == info.numFields && fields.size > 0 do return none
  if !(← fields.allM isProof) then return none
  let claims ← fields.mapM fun p => return (← instantiateMVars (← inferType p)).headBeta
  let reason : Reason := { definition? := ← try resolveOverload? goalType catch _ => pure none }
  if let (#[field], #[claim]) := (fields, claims) then
    let start := mkLeanStep startIdx (.move (.reduce (← Formula.of claim) reason)) span (.written "")
    return some (#[start] ++ (← planExprProof env declName span claim field (startIdx + 1) admittedFVars))
  let parts ← claims.mapM (Formula.of ·)
  let mut steps := #[mkLeanStep startIdx (.move (.split parts .parts reason)) span (.written "")]
  for field in fields, claim in claims, part in parts do
    let kids ← planExprProof env declName span claim field 0 admittedFVars
    steps := steps.push <| mkLeanStep (startIdx + steps.size) (.branch part) span (.term (← Formula.of field))
      (children := kids) (isAdmitted := kids.any (·.isAdmitted))
  return some steps

/-- The first step of a proof that is too long for one sentence, when what comes after it is a proof of
its own: a contradiction, or a goal that is rewritten. -/
partial def planOuter (env : Environment) (declName : Name) (span : RpcSpan) (goalType proof : Expr)
    (startIdx : Nat) (admittedFVars : Std.HashMap FVarId (Array Nat)) : MetaM (Option (Array PlannedStep)) := do
  let proof := proof.consumeMData
  if let (some c, some refutation) := (proof.getAppFn.constName?, proof.getAppArgs.back?) then
    if contradictions.contains c && refutation.isLambda then
      return some (← planExprProof env declName span (← inferType refutation) refutation startIdx admittedFVars)
  if let some steps ← planStructure env declName span goalType proof startIdx admittedFVars then return some steps
  let some inner := rewrittenProof? proof | return none
  let innerGoal := (← instantiateMVars (← inferType inner)).headBeta
  let stands ← mkFreshExprMVar innerGoal
  let outer := proof.replace fun e => if e == inner then some stands else none
  if isUnsupportedTerm env outer then return none
  let (cited, reason) ← analyzeProofTerm declName (← getLCtx) goalType outer
  if reason.theorems.size > 3 then return none
  let facts ← (cited.filter (· != innerGoal)).mapM (Formula.of ·)
  let reduce := mkLeanStep startIdx (.move (.reduce (← Formula.of innerGoal) reason facts)) span (.written "")
  let start := if ← readsTheSame innerGoal goalType then #[] else #[reduce]
  return some (start ++ (← planExprProof env declName span innerGoal inner (startIdx + start.size) admittedFVars))

/-- "Take x = a", and that this has the property that is asked for. -/
partial def planWitness (env : Environment) (declName : Name) (span : RpcSpan)
    (property value proof : Expr) (startIdx : Nat) (admittedFVars : Std.HashMap FVarId (Array Nat)) :
    MetaM (Array PlannedStep) := do
  let goal := (mkApp property value).headBeta
  -- If nothing else is used, there is nothing more to say.
  let isClear := (methodOfProof? env proof).isSome || reflProofs.any proof.consumeMData.isAppOf
  let works := isClear && (← supportOf proof).all fun e => !e.isFVar
  let witness ← witnessMove property value works
  let source := StepSource.term (← Formula.of value)
  let step := mkLeanStep startIdx (.move witness) span source (concludes? := none)
  if works then return #[step]
  return #[step] ++ (← planExprProof env declName span goal proof (startIdx + 1) admittedFVars)

/-- A variable that the proof does not name has the name that the goal gives it, if the goal is
written with one. -/
partial def namedByGoal (xs : Array Expr) (goal : Expr) : MetaM LocalContext := do
  let mut (lctx, goal) := (← getLCtx, goal)
  for x in xs do
    let .forallE n _ b _ := goal.consumeMData | break
    if hasMadeUpName (lctx.get! x.fvarId!) && !n.hasMacroScopes then lctx := lctx.setUserName x.fvarId! n
    goal := b.instantiate1 x
  return lctx

/-- The cases of a `match`, a recursor, or a theorem such as `Or.elim`. -/
partial def planElimination (env : Environment) (declName : Name) (span : RpcSpan) (goal : Formula)
    (elimination : Elimination) (source : StepSource) (startIdx : Nat)
    (admittedFVars : Std.HashMap FVarId (Array Nat)) : MetaM (Option (Array PlannedStep)) := do
  let { targets, alternatives } := elimination
  let types ← targets.mapM fun t => do instantiateMVars (← inferType t)
  let areFacts ← types.allM isProp
  let count := alternatives.size
  if count == 0 then
    return some #[mkLeanStep startIdx (.move (← contradictionBy declName targets)) span source]
  -- A `match` in which the theorem is used for something smaller is an induction.
  let recursive (a : Alternative) : MetaM (Array Expr) := a.enter fun _ body => do
    (← supportOf body).filterM isRecursiveCall
  let isRecursive ← if areFacts || targets.size != 1 then pure false else
    alternatives.anyM fun a => return !(← recursive a).isEmpty
  let isInduction := elimination.isInduction || isRecursive
  -- What one alternative gives, and the steps in it.
  let plan (a : Alternative) (idx : Nat) : MetaM (GivenCase × Array PlannedStep) := do
    a.enter fun xs body => do
      let lctx ← withReadableNames (← getLCtx)
      withLCtx lctx (← getLocalInstances) do
        let given ← readCase targets a (xs.map (lctx.get! ·.fvarId!))
        let calls ← if isRecursive then (← supportOf body).filterM isRecursiveCall else pure #[]
        let given := { given with
          isAboutObject := calls.all fun c => given.objects.any fun x => c.getAppArgs.contains x.expr
          hypotheses := given.hypotheses ++ (← calls.mapM fun c => do Formula.of (← inferType c)) }
        let bodyGoal ← if areFacts then pure goal.expr else instantiateMVars (a.goal.beta xs)
        return (given, ← planExprProof env declName span bodyGoal body idx admittedFVars)
  let isAdmitted (kids : Array PlannedStep) := kids.any (·.isAdmitted)
  if let #[only] := alternatives then
    if isInduction then return none
    let some opening ← only.enter fun xs _ => do
        withLCtx (← withReadableNames (← getLCtx)) (← getLocalInstances) do
          let decls ← xs.mapM (·.fvarId!.getDecl)
          openTargets declName targets types (← readCase targets only decls)
      | return none
    let opening := opening.mapIdx fun i m => mkLeanStep (startIdx + i) (.move m) span (if i == 0 then source else .written "")
    let (_, rest) ← plan only (startIdx + opening.size)
    return some (opening ++ rest)
  let mut steps := (← beforeCases declName targets types isInduction count).mapIdx fun i m =>
    mkLeanStep (startIdx + i) (.move m) span source
  for a in alternatives do
    let (given, kids) ← plan a 0
    if given.isEmpty && !isInduction then return none
    let (action, start) := given.asBranch isInduction goal
    let start := start.map fun m => mkLeanStep 0 (.move m) span (.written "")
    let kids := (start ++ kids).mapIdx fun i s => { s with idx := i }
    steps := steps.push <| mkLeanStep (startIdx + steps.size) action span source (children := kids)
      (isAdmitted := isAdmitted kids)
  return some steps

end

end Distill.Informalize
