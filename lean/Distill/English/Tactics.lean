import Distill.English.Resume
import Distill.English.Automation
import Distill.English.ForGranted
import Distill.English.Sentences

/-!
# The steps of an English proof

Runs the steps that `Syntax` has framed: a sentence, a remark, a line that cannot be read, a block of indented steps,
and the check at the end. What a sentence does is in the modules that this one imports.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

/-- Parse `"by " distillProofBlock` directly into Lean's native `Term.byTactic` syntax node
(without an intermediate macro wrapper) so `MutualDef.mkTacTask` recognizes the `by` block
and preserves Lean's snapshot-based incremental tactic reuse. -/
@[scoped term_parser high]
def distillByTactic : Lean.Parser.Parser :=
  Lean.Parser.leadingNode ``Lean.Parser.Term.byTactic Lean.Parser.leadPrec
    (Lean.Parser.ppAllowUngrouped >> Lean.Parser.symbol "by " >> distillProofBlock)

/-- Whether a sentence is about the goal as it is stated, with what it assumes. -/
private def needsWholeGoal (env : Environment) (body : Syntax) : Bool :=
  match readMove? env (clauseOf env (mainClause body)) with
  | some (.introduce #[.fact _]) | some (.contrapose _) => true
  | _ => false

/-- The part of a sentence that an error is about, or else the whole sentence. -/
private def partOf (sentence part : Syntax) : Syntax :=
  match sentence.getRange?, part.getRange? (canonicalOnly := true) with
  | some whole, some range =>
    if whole.start ≤ range.start && range.stop ≤ whole.stop then part else sentence
  | _, _ => sentence

/-- At the start of a proof, introduce what the goal assumes, unless the sentence is about that. -/
def introduceForSentence (body : Syntax) : TacticM Unit := do
  if ← syncGoalTrackingDecl then
    introLeadingAmbientBinders body
    if !needsWholeGoal (← getEnv) body then introLeadingPropArrows

/-- The names that a sentence gives to objects: `A` in "Let A be a subset of X" -/
private partial def namesGivenBy (env : Environment) (body : Syntax) : Array Name :=
  let rec inPhrases (stx : Syntax) : Array Name := (if stx.isOfKind dnpDescribed then namesOf stx else #[]) ++ stx.getArgs.flatMap inPhrases
  inPhrases body ++ match readMove? env (clauseOf env (mainClause body)) with
    | some (.introduce items) => items.flatMap fun
      | .object x _ => #[x.getId]
      | .described names _ => names.map (·.getId)
      | .member fact => if fact[0].isIdent then #[fact[0].getId] else #[]
      | .fact fact => (extractFactList (mainReading fact)).flatMap fun f => ((saysWhatKind? (mainReading f)).elim #[] (·.1)).map (·.getId)
    | _ => #[]

/-- For the first sentence of a proof: only what it takes for granted is introduced before it. "Let A be a subset of X" is about the `X` of the goal, and
introduces the `A` itself, by this name or by another one. -/
private def introduceOnlyForGranted (body : Syntax) : TacticM Unit := do
  discard syncGoalTrackingDecl
  let given := namesGivenBy (← getEnv) body
  introLeadingAmbientBinders body fun x => !given.contains x && (body.find? (·.getId == x)).isSome

/-- Whether a sentence can be about the part of the proof that the sentence before it has completed: a plain claim, what it follows from, a calculation
or a name for something. Every other sentence can begin the next part or be about the whole: "Case 2", "Conversely", "Let x ∈ A", "If A = {1}, then …",
"So, in both cases, …". This says what may stay, and not what has to leave, so a sentence of a new kind leaves. What the claim says is `isPlain`. -/
private def canStay (env : Environment) (body : Syntax) : Bool :=
  let inner := unwrapChoice body (some ``dsbPrefixed)
  let isHeader (d : Syntax) := ![``ddAdverb, ``ddByReason, ``ddByDefinition, ``ddAlgebra, ``ddLetting].contains (unwrapChoice d).getKind
  let supposes (s : Syntax) := [dpIf, dpImplies, dpWhenever, dpUnless, dpIff, dpForEvery, dpOr, dpSaysOf, dpNeither, dpPrevious].contains s.getKind ||
    (s.isOfKind dpFor && Claim.of s matches .forEvery ..)
  !(inner.isOfKind ``dsbPrefixed && inner[0].getArgs.any isHeader) && (body.find? supposes).isNone && !hasWord body ["case", "cases", "way", "always", "either"] &&
  match readMove? env (clauseOf env (mainClause body)) with
  | some (.claim ..) | some (.calculate ..) | some (.obtain ..) | some (.define ..) | some (.apply ..) => true
  | _ => false

/-- Whether a sentence says that something is supposed in it or after it, or that it is about another case: "Suppose …", "Case 2", "Otherwise", "Similarly" -/
private def supposesSomething (env : Environment) (body : Syntax) : Bool :=
  let inner := unwrapChoice body (some ``dsbPrefixed)
  let isHeader (d : Syntax) := [``ddOtherwise, ``ddCaseHeader].contains (unwrapChoice d).getKind
  inner.isOfKind ``dsbIfThen || (inner.isOfKind ``dsbPrefixed && inner[0].getArgs.any isHeader) || hasWord body ["similarly", "likewise", "conversely"] ||
  match readMove? env (clauseOf env (mainClause body)) with
  | some (.introduce items) => items.any (· matches .fact _)
  | some (.suppose _) | some (.supposeFor ..) | some (.case ..) | some (.cases ..) | some (.sameCase _) | some (.wlog _) => true
  | _ => false

/-- What Lean has understood supposes nothing and leaves nothing open, however it is written: no `→`, `∀`, `∨` or `↔`. -/
private partial def isPlain (claim : Expr) : Bool :=
  match claim.consumeMData with
  | .forallE .. => false
  | e => match e.getAppFnArgs with
    | (``And, #[p, q]) => isPlain p && isPlain q
    | (``Exists, #[_, p]) => isPlain p.getLambdaBody
    | (``Or, _) | (``Iff, _) => false
    | _ => true

/-- Whether what is known at the goal `last` is known for all of the proof of `root`: on the way there, the proof only introduces what `root` itself is
about, says what follows, and names what exists. This reads the proof, so it does not matter which sentence or step of Lean has made it. A case, a
supposition for a contradiction, "without loss of generality" and whatever is not known here are parts of a proof. -/
private partial def isWholeProof (root last : MVarId) : MetaM Bool := go (.mvar root)
where
  go (e : Expr) : MetaM Bool := do
    match e.consumeMData with
    | .mvar g =>
      if g == last then return true
      if let some value ← getExprMVarAssignment? g then return ← go value
      if let some later ← getDelayedMVarAssignment? g then return ← go (.mvar later.mvarIdPending)
      return false
    | .lam _ _ body _ | .letE _ _ _ body _ => go body
    | e@(.app ..) =>
      match e.getAppFn.consumeMData with
      | .const c _ =>
        let isStep := [``id, ``Eq.mpr, ``Exists.elim, ``And.elim].contains c
        let hasOneCase := match definedAs? (← getEnv) (if c.isStr && c.getString! == "casesOn" then c.getPrefix else .anonymous) with
          | some (.inductInfo info) => info.ctors.length == 1
          | _ => false
        if isStep || hasOneCase then e.getAppArgs.anyM go else return false
      | f => go f
    | _ => return false

/-- The claims that a sentence makes, in its first clause -/
private def claimsOf (env : Environment) (body : Syntax) : Array Syntax := match readMove? env (clauseOf env (mainClause body)) with
  | some (.claim claims ..) => claims
  | some (.apply _ claim _) => #[claim]
  | _ => #[]

/-- The writer goes on in a part of the proof that is complete already, since the goal was said in other words. If the proof has no other part, everything
that follows is about it. Otherwise, what was introduced there is known to nothing else, and where a sentence stands says what it is about, and not where
it could be read. Returns whether that was so, or what is wrong with the sentence there. The Lean of the proof has ended before it, so none is recorded. -/
private def inClosedPart (sentence body : Syntax) (run : TacticM Unit) : TacticM (Except Exception Bool) := do
  let gt ← getGoalTracking
  let some closed := gt.lastClosedGoal? | return .ok false
  let some was := (← getMCtx).findDecl? closed | return .ok false
  let leave : TacticM (Except Exception Bool) := do
    modifyGoalTracking fun gt => { gt with isPartOver := true }
    return .ok false
  if gt.isPartOver then return .ok false
  -- "In both cases" is not about the last one alone.
  if gt.isAboutAllCases then return ← leave
  let env ← getEnv
  let goals ← getGoals
  -- What was supposed for a contradiction is not true.
  if (← withReducible (whnf (← instantiateMVars was.type))).isConstOf ``False then return ← leave
  let isAlone ← pure goals.isEmpty <&&> (gt.rootGoal?.elim (return false) (isWholeProof · closed))
  -- After the last part, a new line can be the conclusion from all of them.
  if !isAlone && (!canStay env body || (goals.isEmpty && startsLine (← getFileMap).source sentence)) then return ← leave
  -- The base case is finished, and the step of the induction begins with what is supposed in it, or with its name. A claim before that still belongs to the base case.
  let isStepAhead := goals.head?.any fun next => gt.inductionGoals.any fun (g, isStep, objects) => g == next && isStep && !objects.isEmpty
  -- That is so after any number of claims, also if they have shown the base case again.
  let isOver ← match gt.afterClosed? with
    | none => pure true
    | some g => pure ((← getMCtx).findDecl? g).isNone <||> g.isAssigned
  if isOver && isStepAhead then
    let type ← closed.getType
    let next ← closed.withContext do mkFreshExprSyntheticOpaqueMVar type
    let (_, next) ← (← next.mvarId!.assert (← closed.withContext <| mkPropHypName type) type (.mvar closed)).intro1P
    modifyGoalTracking fun gt => { gt with afterClosed? := some next }
  let some g := (← getGoalTracking).afterClosed? | return .ok false
  if ((← getMCtx).findDecl? g).isNone || (← g.isAssigned) then return .ok false
  unless isAlone do
    if let some next := goals.head? then
      let known := (← next.getDecl).lctx
      if !isStepAhead && was.lctx.all fun d => d.isImplementationDetail || known.contains d.fvarId then return .ok false
    -- "Then Q", which is the next goal itself, and "Hence A = B", which is what all of this is for
    let isAboutMore (claim : Syntax) : TacticM Bool := do
      let isGoal (g : MVarId) : TacticM Bool := do
        if ((← getMCtx).findDecl? g).isNone then return false
        withoutModifyingState <| g.withContext do
          -- A goal that is closed is none to read a sentence for.
          setGoals [(← mkFreshExprSyntheticOpaqueMVar (mkConst ``True)).mvarId!]
          try isDefEq (← elabDistillProp claim) (← g.getType) catch _ => pure false
      if ← (goals.head?.toArray ++ gt.generalGoals ++ gt.rootGoal?.toArray).anyM isGoal then return true
      let isPlainHere ← withoutModifyingState <| g.withContext do
        setGoals [g]
        try return isPlain (← instantiateMVars (← elabDistillProp claim)) catch _ => pure true
      return !isPlainHere
    if ← (claimsOf env body).anyM isAboutMore then return ← if goals.isEmpty then leave else return .ok false
  let saved ← saveState
  try
    setGoals [g]
    modifyGoalTracking fun gt => { gt with suppressTacticRecording := true }
    run
    if (← Core.getMessageLog).hasErrors then throwError "this cannot be read"
    let isLeft := !(← getGoals).isEmpty
    if let next :: _ ← getGoals then modifyGoalTracking fun gt => { gt with afterClosed? := some next }
    setGoals goals
    -- What was closed again is the same part.
    modifyGoalTracking fun now => { now with
      suppressTacticRecording := false, lastClosedGoal? := gt.lastClosedGoal?
      afterClosed? := if isLeft then now.afterClosed? else now.afterClosed? <|> some g }
    return .ok true
  catch e =>
    saved.restore
    -- Or the writer has begun the step without a word, and this is about it.
    if isStepAhead then return ← leave
    return .error e
where
  startsLine (source : String) (sentence : Syntax) : Bool := match sentence.getPos? with
    | some p => ((String.Pos.Raw.extract source 0 p).splitOn "\n").getLast?.any (·.trimAscii.isEmpty)
    | none => false

/-- Remember the claims of a sentence that does nothing else: see `OnlyClaims`. -/
private def noteClaims (body : Syntax) : TacticM Unit := do
  if onlyClaims (← getEnv) body then
    Elab.pushInfoLeaf (.ofCustomInfo { stx := ← getRef, value := Dynamic.mk ({ claims := (← getGoalTracking).claims } : OnlyClaims) })

private partial def carryOut (refStx body : Syntax) : TacticM Unit := withCurrHeartbeats <| forAuthor do
  modifyGoalTracking fun gt => { gt with claims := #[], cited := #[] }
  let there ← inClosedPart refStx body do
    let before ← getObjects
    inOwnTime (withRef refStx (elabSentBody body))
    noteNewObjects before
  if there matches .ok true then return
  let untouched ← saveState
  let goalBefore? := (← getGoals).head?
  introduceForSentence body
  let hasIntroduced := goalBefore? != (← getGoals).head?
  if let (true, some before, some now) := (hasIntroduced, goalBefore?, (← getGoals).head?) then
    modifyGoalTracking fun gt => if gt.awaitedCases.contains before then { gt with awaitedCases := (gt.awaitedCases.erase before).insert now } else gt
  modifyGoalTracking fun gt => { gt with currentStepIdx := gt.currentStepIdx + 1 }
  let saved ← saveState
  let before ← getObjects
  let next? := (← getGoals).head?
  let ahead? ← next?.bindM stepNotBegun?
  -- Each sentence has its own time limit, so a long proof is not cut off part way.
  try
    inOwnTime (withRef refStx (elabSentBody body))
    if ← (match ahead?, next? with
        | some step, some next => missesStep step next
        | _, _ => onlyRepeats next?) then
      undo saved
      missingCase refStx
      return
    noteNewObjects before
    noteClaims body
  catch e =>
    restoreState saved
    -- Distill has introduced what the goal is about, and the author does it here.
    if hasIntroduced then
      let failed ← saveState
      -- Also what was recorded about the attempt before: its Lean introduces something else.
      untouched.restore (restoreInfo := true)
      try
        introduceOnlyForGranted body
        modifyGoalTracking fun gt => { gt with currentStepIdx := gt.currentStepIdx + 1 }
        inOwnTime (withRef refStx (elabSentBody body))
        noteNewObjects before
        return
      catch _ => failed.restore (restoreInfo := true)
    let some e ← if e matches .error .. then withRef refStx (againForGranted body (elabSentBody body) e) else pure (some e) | return
    let e := if let .error there := there then there else e
    let isAfterEnd := (← e.toMessageData.toString).toLower.startsWith "no goals"
    let e := if isAfterEnd then .error refStx "the proof is complete before this sentence" else e
    logStepErrorAt (partOf refStx e.getRef) e.toMessageData
    recoverAfterSentenceError body
where
  /-- "Suppose x ∈ A. Then x ∈ C. Hence x ∈ C.": the last sentence has closed the next case, which nobody has begun. Only a sentence that supposes something
  begins a case, also if what it supposes is known there, or a contradiction right before it. Every other claim leaves it as it was. -/
  onlyRepeats (next? : Option MVarId) : TacticM Bool := do
    let some next := next? | return false
    let gt ← getGoalTracking
    unless gt.awaitedCases.contains next do return false
    let begin_ : TacticM Bool := do
      modifyGoalTracking fun gt => { gt with awaitedCases := gt.awaitedCases.erase next }
      return false
    if supposesSomething (← getEnv) body || gt.afterContradiction? == some next then return ← begin_
    if ← saysWhichCase next then return ← begin_
    if (← getGoals).contains next then return false
    let left := (← getMVars (← instantiateMVars (.mvar next)))
    if left.isEmpty then return true
    modifyGoalTracking fun gt => { gt with awaitedCases := left.foldl (·.insert ·) (gt.awaitedCases.erase next) }
    return false
  /-- After a base case: whether the sentence goes on as if the step were shown, where nobody has begun it. "Thus the claim holds for every n" and "If 1 = 1, then the claim
  holds" do, and so does every sentence that finishes the step and says nothing about its number. What else it says is there to be seen: see `stepNotBegun?`. -/
  missesStep (step next : MVarId) : TacticM Bool := do
    -- It can have begun the step by its name, or by naming its number.
    let some (_, objects) := (← getGoalTracking).stepsAhead.find? (·.1 == step) | return false
    let goal ← instantiateMVars (← next.getType)
    -- "The claim" and "1 = 1 and the claim holds" are about the number of the step, and do not say so. So what the sentence names counts, and not what is in its claims.
    let isAbout ← names objects <||> (← getGoalTracking).claims.anyM (fun claim => do saysStep next (← instantiateMVars claim) goal objects) <||> citesHypothesis next objects
    if isAbout then noteBegun step; return false
    if (body.find? (·.isOfKind ``goalWordTerm)).isSome then return true
    return (← getMVars (← instantiateMVars (.mvar next))).isEmpty
  /-- Whether the sentence names one of these, as Lean has read it: the `k` in `fun k => k` is another one. -/
  names (objects : Array FVarId) : TacticM Bool := do
    let some range := body.getRange? | return false
    -- Inside a tactic, the trees do not have everything around them yet that `InfoTree.foldInfo` asks for.
    return (← getInfoTrees).any (isIn objects range)
  isIn (objects : Array FVarId) (range : Syntax.Range) : InfoTree → Bool
    | .context _ tree => isIn objects range tree
    | .node info inside => isOne objects range info || inside.any (isIn objects range)
    | .hole _ => false
  isOne (objects : Array FVarId) (range : Syntax.Range) : Info → Bool
    | .ofTermInfo { stx, expr := .fvar x, isBinder := false, .. } => objects.contains x && stx.getRange?.any fun r => range.start ≤ r.start && r.stop ≤ range.stop
    | _ => false
  /-- "By the inductive hypothesis, the claim holds": a reason that the step has given. -/
  citesHypothesis (next : MVarId) (objects : Array FVarId) : TacticM Bool := next.withContext do
    let given := (← (← getLCtx).foldlM (init := #[]) fun out d => do
      if d.isImplementationDetail then return out else return out.push (← instantiateMVars d.type)).filter fun type => objects.any type.containsFVar
    return (← (← getGoalTracking).cited.mapM (instantiateMVars ·)).any fun fact => (conjunctsOf fact).any given.contains
  /-- "For every m, if 4 divides 5^m - 1, then 4 divides 5^(m+1) - 1" is the step, said of every number. "For every m, 4 divides 5^m - 1" is not: it is the goal for m = k + 1. -/
  saysStep (next : MVarId) (claim goal : Expr) (objects : Array FVarId) : TacticM Bool := next.withContext <| withoutModifyingState do
    let (xs, _, body) ← forallMetaTelescope claim
    unless xs.size > 0 && (← observing? (withReducible (isDefEq body goal))) == some true do return false
    xs.anyM fun x => return (← instantiateMVars x).fvarId?.any objects.contains
  /-- "Suppose n ≤ 0. …. Now n ≥ 1, so …" and "If n ≥ 1, then …": the claim, or its condition, is what the next case supposes, in other words. -/
  saysWhichCase (next : MVarId) : TacticM Bool := do
    let some claim := claimOf? (← getEnv) (mainClause body) | return false
    let reading := mainReading claim
    let claim := if reading.isOfKind dpIf then (mkNode dpProp #[reading[1]]).raw else claim
    withoutModifyingState <| next.withContext do
      -- The case can be closed by now, and it is asked what was known in it.
      let here ← mkFreshExprSyntheticOpaqueMVar (← next.getType)
      setGoals [here.mvarId!]
      let some claim ← observing? (Term.withoutErrToSorry (elabDistillProp claim)) | return false
      if ← isDefEq claim (← next.getType) then return false
      let some supposed := (← getLCtx).lastDecl | return false
      unless ← isProp supposed.type do return false
      if ← withReducible (isDefEq claim supposed.type) then return true
      -- With everything else that is known, they say the same, and nothing else says it. "n ≤ 2" is no way to say "n = 2".
      let follows (type : Expr) : TacticM Bool := do isArithmetic (← (← mkFreshExprSyntheticOpaqueMVar type).mvarId!.tryClear supposed.fvarId)
      if ← follows claim then return false
      return (← follows (← mkArrow supposed.type claim)) && (← follows (← mkArrow claim supposed.type))
  missingCase (refStx : Syntax) : TacticM Unit := do
    let g ← getMainGoal
    let gt ← getGoalTracking
    -- After "We have 1 = 1", the goal is another one, and the sentence that began only one case is the same.
    let supposed? ← gt.supposedCases.findM? fun (h, _) => return h == g || (← getMVars (← instantiateMVars (.mvar h))).contains g
    match supposed? with
    | some (_, item, message) => logStepErrorAt item message
    | none =>
      let left ← g.withContext do
        let goal ← inWords (← g.getType)
        let known ← (← getLCtx).lastDecl.mapM fun d => inWords d.type
        return s!"{goal}{known.elim "" (", where " ++ ·)}"
      logStepErrorAt refStx m!"One case is still missing: it is left to show that {left}"
    g.admit
    recordLeanTactic "sorry"
    setGoals ((← getGoals).filter (· != g))
  forAuthor (run : TacticM Unit) : TacticM Unit := do
    let before ← Core.getMessageLog
    Core.resetMessageLog
    try run finally Core.setMessageLog (before ++ (← messagesForAuthor (← Core.getMessageLog)))
  getObjects : TacticM LocalContext := do
    if (← getGoals).isEmpty then return {} else withMainContext getLCtx
  /-- The sentence gives these their names, so what has the name there is known, as it is where Lean introduces something. -/
  noteNewObjects (before : LocalContext) : TacticM Unit := do
    if (← getGoals).isEmpty then return
    withMainContext do
      for d in ← getLCtx do
        if d.isImplementationDetail || (before.find? d.fvarId).any (·.userName == d.userName) then continue
        noteName body d.userName d.toExpr (isNew := true)

private def elabSentWithRecovery (refStx body : Syntax) : TacticM Unit := do
  carryOut refStx body
  modifyGoalTracking fun gt => { gt with lastSentence? := some refStx }

/-- At the end of a proof: what a counterexample has to do, or that an object is the only one, is left to the
reader if it is routine, and shown as a detail. -/
private def settleOwed (ref : Syntax) : TacticM Unit := do
  let [g] ← getGoals | return ()
  g.withContext do
    let target ← instantiateMVars (← g.getType)
    unless ← (← getGoalTracking).owed.anyM fun e => withReducible (isDefEq e target) do return ()
    let saved ← saveState
    try
      let found ← proveClaimWithAudit target #[] .none
      let shown ← (← Formula.of target).asClaim
      withRef ref do
        applyOrAssertClaim target found
        let what := if target.isForall then "This is the only one, since {claim}."
          else "This is a counterexample, since {claim}."
        recordImplicitDetail .detail (say what [("claim", shown)]) "-- routine"
    catch _ => undo saved

/-- A name that a proof does not know is a mistake. In an `example`, Lean would add a variable of this name to the
statement and start again. -/
private def withoutNewVariables (x : TacticM α) : TacticM α :=
  withTheReader Term.Context ({ · with autoBoundImplicitContext := none }) x

/-- Run a step of a block. If a Lean tactic fails, report it there and go on with the next step, as
after an English sentence that fails. -/
def evalStep (step : Syntax) : TacticM Unit := withoutNewVariables <| resuming step do
  let goals ← getGoals
  let saved ← saveState
  -- `try` in `TacticM` would also undo the errors that the tactic has reported.
  let failure? : Option Exception ← fun ctx state => do
    try evalTactic step ctx state; return none catch e => return some e
  let some failure := failure? | return ()
  match failure with
  | .internal id _ =>
    unless isAbortExceptionId id do throw failure
    setGoals goals
    modifyGoalTracking fun gt => { gt with stepErrors := gt.stepErrors + 1 }
  | .error .. =>
    restoreState saved
    logStepErrorAt step failure.toMessageData

/-- What `act` does comes after the steps that are indented under a sentence, so the Lean for it does too. -/
def atBlockEnd (act : TacticM α) : TacticM α := do
  let isInner := (← getGoalTracking).isAtBlockEnd
  modifyGoalTracking ({ · with isAtBlockEnd := true })
  let result ← act
  modifyGoalTracking ({ · with isAtBlockEnd := isInner })
  return result

/-- Run the steps of an indented block, returning whether they closed its goal. -/
def runBlockOrAdmit (headerRef : Syntax) (prefixMsg : String) (childTacs : Array Syntax) :
    TacticM Bool := do
  let errorsBefore := (← getGoalTracking).stepErrors
  let before ← if (← getGoals).isEmpty then getLCtx else withMainContext getLCtx
  modifyGoalTracking fun gt => { gt with lastClaim? := none }
  modifyGoalTracking fun gt => { gt with caseNumbers := 0 :: gt.caseNumbers }
  for child in childTacs do evalStep child
  modifyGoalTracking fun gt => { gt with caseNumbers := gt.caseNumbers.drop 1 }
  -- The steps have used up the time of the sentence above them.
  atBlockEnd <| withCurrHeartbeats <| finish errorsBefore before
where
  finish (errorsBefore : Nat) (before : LocalContext) : TacticM Bool := do
    leaveFlatCase
    if !(← getGoalTracking).leftCases.isEmpty then
      withRef headerRef (recordLeanTactic "all_goals sorry" (place := .last))
      admitLeftCases
    settleOpenCases headerRef
    if (← getGoals).isEmpty then return true
    unless ← isStepNotBegun do
      finishFromParts headerRef before
      if ← endsWithClaim then withRef headerRef finishKnownGoal
      if (← getGoals).isEmpty then return true
      settleOwed headerRef
      settleBothDirections headerRef before
      settleInOtherWords headerRef
      if (← getGoals).isEmpty then return true
    for _ in ← getGoals do
      withRef headerRef (recordLeanTactic "sorry" (place := .last))
    admitUnfinishedGoals headerRef prefixMsg errorsBefore
    return false

/-- Elaborate an indented goal section (`We show that P.` followed by indented child steps),
either focusing a matching open goal or asserting `have h : P := by ...`. -/
def elabIndentedSection (headerRef propStx : Syntax) (childTacs : Array Syntax) :
    TacticM Unit := do
  if ← syncGoalTrackingDecl then introLeadingBindersAndArrows
  let pTy ← (← getMainGoal).withContext (elabDistillProp propStx)
  let goals ← getGoals
  let mut matchIdx? : Option Nat := none
  -- What says the same as a goal only after unfolding definitions is another claim: from
  -- `x ∈ A and x ∈ B` the author still concludes `x ∈ A ∩ B`.
  for i in [:goals.length] do
    let isThis ← goals[i]!.withContext <| withReducibleAndInstances do
      let goal ← goals[i]!.getType
      return (← isDefEq goal pTy) || (← goalWithinClaim? pTy goal).isSome
    if isThis then matchIdx? := some i; break
  let runBlock := runBlockOrAdmit headerRef "This part is not finished" childTacs
  match matchIdx? with
  | some idx =>
    let focused := goals[idx]!
    let rest := goals.take idx ++ goals.drop (idx + 1)
    setGoals [focused]
    let announced := (← getGoalTracking).announced
    modifyGoalTracking fun gt => { gt with announced := gt.announced.push focused }
    let isDone ← runBlock
    modifyGoalTracking fun gt => { gt with announced }
    if isDone then recordGoalClosed focused
    setGoals rest
    withRef headerRef (recordSectionWrapper .cdot)
  | none =>
    if goals.isEmpty then
      logWarningAt headerRef "The proof is complete before this part."
      return ()
    let gOuter ← getMainGoal
    let subMVar ← gOuter.withContext (mkFreshExprSyntheticOpaqueMVar pTy)
    setGoals [subMVar.mvarId!]
    let announced := (← getGoalTracking).announced
    modifyGoalTracking fun gt => { gt with announced := gt.announced.push subMVar.mvarId! }
    let _ ← runBlock
    modifyGoalTracking fun gt => { gt with announced }
    let pf ← instantiateMVars subMVar
    setGoals goals
    let hypName ← gOuter.withContext (mkPropHypName pTy "h")
    let pStr ← gOuter.withContext (ppExprOneLine pTy)
    let g1 ← gOuter.assert hypName pTy pf
    let (h, g2) ← g1.intro1P
    replaceMainGoal [g2]
    modifyGoalTracking fun gt => { gt with lastClaim? := some h }
    withRef headerRef (recordSectionWrapper (.haveDecl (toString hypName) pStr))

@[tactic dtRemark] def elabDtRemark : Tactic := fun stx => do
  let raw := (stx.reprint.getD "").trimAscii.toString
  if !raw.isEmpty then recordLeanTactic s!"-- {raw}"

/-- Trailing check appended to English proof blocks, so an unfinished (or empty) proof warns in
English on its last step instead of leaking `unsolved goals` onto the theorem header. -/
@[tactic dtEndOfProofCheck] def elabDtEndOfProofCheck : Tactic := fun stx => withCurrHeartbeats do
  if (← getGoals).isEmpty then return ()
  let _ ← syncGoalTrackingDecl
  leaveFlatCase
  admitLeftCases
  settleOpenCases stx
  if (← getGoals).isEmpty then return ()
  -- "Then f 0 = 4. We show that f is surjective. …": the other part is known by now.
  let goals ← getGoals
  if goals.length > 1 && (← getGoalTracking).lastClaim?.isSome then
    let mut left := []
    for g in goals do
      setGoals [g]
      withRef stx finishKnownGoal
      unless (← getGoals).isEmpty do
        withRef stx (recordLeanTactic "rotate_left")
        left := left ++ [g]
    setGoals left
  -- What is known does not finish the step of an induction, if no sentence is about it.
  unless ← isStepNotBegun do
    if ← endsWithClaim then withRef stx finishKnownGoal
    if (← getGoals).isEmpty then return ()
    settleOwed stx
    if ← endsWithClaim then settleBothDirections stx {}
    settleInOtherWords stx
    if ← endsWithClaim then finishFromParts stx (← withMainContext getLCtx)
    if (← getGoals).isEmpty then return ()
  admitUnfinishedGoals stx "This proof is not finished" (errorsBefore := 0)

@[distill_indented_section Move.prove]
def elabSectionHeaderBlock : IndentedBlockElab := fun headerSent childTacs => do
  let some goal := readHeader? (← getEnv) headerSent (fun
    | .prove goal _ => some goal
    | _ => none) | return ()
  elabIndentedSection headerSent goal childTacs

/-- Steps that are indented under a sentence that has no use for them. They are what comes after it, and the indentation says that
they belong to it: under "(⇒) Suppose P." is the proof for that case. So they have to finish the goal that they are in. If they
do not, what comes below could use what was only supposed here, so the first one is reported. -/
def elabStrayIndent (headerSent : Syntax) (childTacs : Array Syntax)
    (message := "This line is indented as if it were part of the step above. " ++
      "Align it with the other steps.") : TacticM Unit := do
  let otherGoals := (← getGoals).drop 1
  withTacticInfoContext headerSent (elabSentWithRecovery headerSent headerSent[0])
  let isOpening := (headerSent.find? (·.isOfKind ``ddCaseHeader)).isSome || match readMove? (← getEnv) (clauseOf (← getEnv) (mainClause headerSent[0])) with
    | some (.introduce _) | some (.suppose _) | some (.supposeFor ..) => true
    -- "We show both inclusions." says what the steps under it are.
    | some (.split ..) | some (.cases ..) | some (.induct ..) | some (.contrapose _) => true
    | _ => false
  -- What the steps under "We prove the contrapositive." show can say the goal in other words, as at the end of any block.
  if childTacs.size > 0 then
    if let some (.contrapose _) := readMove? (← getEnv) (clauseOf (← getEnv) (mainClause headerSent[0])) then
      if let mine :: _ ← getGoals then
        let rest := (← getGoals).drop 1
        setGoals [mine]
        let _ ← runBlockOrAdmit headerSent "This part is not finished" childTacs
        withRef headerSent (recordSectionWrapper .cdot)
        setGoals ((← getGoals) ++ rest)
        return
  let isSplit := match readMove? (← getEnv) (clauseOf (← getEnv) (mainClause headerSent[0])) with
    | some (.split ..) | some (.induct ..) => true
    | _ => false
  -- What the sentence itself has split belongs to the steps under it.
  let goalsNow ← getGoals
  let others : List MVarId := if isSplit == true then otherGoals else goalsNow.drop 1
  let errorsBefore := (← getThe Core.State).messages.hasErrors
  let some first := childTacs[0]? | return
  unless isOpening do logStepErrorAt first message
  if isOpening then
    if let [g] := (← getGoals).filter (!others.contains ·) then
      setGoals [g]
      for child in childTacs do resuming child (evalTactic child)
      -- What is known by now finishes the goal, as at the end of a proof.
      unless (← getGoals).isEmpty do
        let atEnd := mkNode ``dtEndOfProofCheck #[]
        withTacticInfoContext atEnd (withRef atEnd (finishKnownGoal (byParts := true)))
      setGoals ((← getGoals) ++ others)
    else for child in childTacs do resuming child (evalTactic child)
  else for child in childTacs do resuming child (evalTactic child)
  if isSplit == true then
    let mine := (← getGoals).filter (!others.contains ·)
    unless mine.isEmpty do
      setGoals mine
      admitUnfinishedGoals headerSent "This part is not finished" (errorsBefore := 0)
      setGoals others
  let isFinished := (← getGoals).all others.contains
  if isOpening && !isFinished && errorsBefore == (← getThe Core.State).messages.hasErrors then logStepErrorAt first message

/-- `We have that P.` with an indented proof. The steps say why it holds, so the sentence does not. -/
@[distill_indented_section Move.claim, distill_indented_section dscBareClaim]
def elabClaimSection : IndentedBlockElab := fun headerSent childTacs => do
  let env ← getEnv
  let body := unwrapChoice headerSent[0] (some ``dsbPrefixed)
  let isPrefixed := body.isOfKind ``dsbPrefixed
  let clause := clauseOf env (mainClause body)
  let some claim := claimOf? env clause | throwErrorAt headerSent "unsupported Distill proof clause"
  let hasReason := match readMove? env clause with
    | some (.claim _ facts reason _ _) => !facts.isEmpty || reason.given?.isSome || !reason.notes.isEmpty
    | _ => clause.isOfKind ``dscBareClaim && (clause[3].getNumArgs > 0 || clause[4].getNumArgs > 0)
  let hasReason := hasReason ||
    (isPrefixed && body[0].getArgs.any fun d => (unwrapChoice d).isOfKind ``ddByReason)
  let goesOn := if isPrefixed then body[2].getNumArgs > 0 else body[1].getNumArgs > 0
  if hasReason || goesOn then
    elabStrayIndent headerSent childTacs <| "This line is indented as if it proved the step above, " ++
      "which already says why it holds. Align it with the other steps, or leave out the reason above."
  else elabIndentedSection headerSent claim childTacs

private def runSectionHandler (headerSent : Syntax) (handler : IndentedBlockElab)
    (childTacs : Array Syntax) : TacticM Unit := do
  let saved ← saveState
  let run := handler headerSent childTacs
  let failure? ← withTacticInfoContext headerSent do
    try run; return none catch e =>
      restoreState saved
      return ← withRef headerSent (againForGranted headerSent[0] run e)
  if let some e := failure? then logStepErrorAt headerSent e.toMessageData

/-- What comes after the first clause of a sentence, and the sentence without it. -/
private def splitSentence (sentence : Syntax) : Syntax × Array Syntax :=
  let body := unwrapChoice sentence[0] (some ``dsbPrefixed)
  let place := if body.isOfKind ``dsbPrefixed then 2 else 1
  if !body.isOfKind ``dsbPrefixed && !body.isOfKind ``dsbPlain then (sentence, #[]) else
    (sentence.setArg 0 (body.setArg place (body[place].setArgs #[])), body[place].getArgs)

/-- A sentence with steps that are indented under it. Every part of the sentence is carried out: "Inductive step: Suppose that P."
has the steps under "Suppose that P.", and that is the first step of the case. If a sentence goes on in another way, such as
"…, so Q", the steps come after all of it. -/
private partial def elabSentenceWithSteps (sentence : Syntax) (steps : Array Syntax) : TacticM Unit := do
  let (first, others) := splitSentence sentence
  if others.isEmpty then
    -- This is no step, so nothing else is recorded for it.
    let isName ← tryCatch (onlyNamesCase (mainClause sentence[0]))
      fun e => do logStepErrorAt sentence e.toMessageData; return true
    if isName then for step in steps do resuming step (evalTactic step)
    else match findIndentedSectionHandler? (← getEnv) sentence[0] with
      | some (_, handler) => runSectionHandler sentence handler steps
      | none => elabStrayIndent sentence steps
  else match findIndentedSectionHandler? (← getEnv) first[0], others[0]![0].getKind with
    | some (key, handler), ``dlColon =>
      -- A claim says itself what is wrong with steps under it.
      if key == ``Move.claim || key == ``dscBareClaim then runSectionHandler sentence handler steps else
        let rest := mkNode ``dsbPrefixed #[mkNullNode, others[0]![1],
          mkNullNode (others.extract 1 others.size)]
        let rest := mkNode ``dsSentence #[rest, sentence[1]]
        runSectionHandler first handler #[mkNode ``dtSentence #[rest, mkNullNode steps]]
    | some (key, handler), _ =>
      if key == ``Move.claim || key == ``dscBareClaim then runSectionHandler sentence handler steps else
        elabStrayIndent sentence steps
    | none, _ => elabStrayIndent sentence steps

/-- Each sentence has a limit of its own, and none for all of them together: a long proof is not one that takes too long. What a sentence has used is given
back, since Lean goes on to count it for the whole declaration. A step in Lean counts as in any other proof. -/
private def withOwnTime (run : TacticM Unit) : TacticM Unit := do
  let start ← IO.getNumHeartbeats
  let errors := (← getGoalTracking).stepErrors
  -- What did not work takes the longest, and there can be many such sentences while a proof is written. Lean's limit is for those.
  try run finally if (← getGoalTracking).stepErrors == errors then IO.setNumHeartbeats start

/-- "If P, then (1, 2) is a solution" can also be read as a claim that something is "a solution". What the words after "then" do for a proof counts, unless they
only claim something. -/
private def settleReading (env : Environment) (stx : Syntax) : Syntax :=
  let choose (body : Syntax) : Syntax := if !body.isOfKind choiceKind then body else
    let (doing, others) := body.getArgs.partition (·.isOfKind ``dsbIfThen)
    let doing? := doing.find? fun b => (claimOf? env b[5]).isNone && !(readMove? env (clauseOf env b[5]) matches some (.calculate ..))
    match doing? with
    | some b => b
    | none => match others with
      | #[] => body
      | #[one] => one
      | _ => body.setArgs others
  if stx[0].isOfKind ``dsSentence then stx.setArg 0 (stx[0].setArg 0 (choose stx[0][0])) else stx.setArg 0 (choose stx[0])

/-- "In both cases, n > 0." -/
private def saysAllCases (sentence : Syntax) : Bool :=
  let text := " ".intercalate (((sentence.reprint.getD "").toLower.split Char.isWhitespace).toStringList.filter (!·.isEmpty))
  ["in both cases", "in either case", "in all cases", "in each case", "in every case", "in any case", "in all three cases"].any fun words => (text.splitOn words).length > 1

/-- Tactic elaborator for a single English sentence (or any registered indented section). -/
@[tactic dtSentence] def elabDtSentence : Tactic := fun stx => withoutNewVariables <| withOwnTime do
  let kinds ← match ← getGoals with
    | [] => pure []
    | g :: _ => pure (kindsOfNumbersIn (← instantiateMVars (← g.getType)))
  let known ← match ← getGoals with
    | [] => pure 1
    | g :: _ => pure ((← g.getDecl).lctx.numIndices + 1)
  let stx := settleReading (← getEnv) stx
  around (fun a => { a with isInProof := true, kindsInGoal := kinds.toArray, knownBefore := known }) do
  beginSentence
  noteAbove (isAboutAllCases := saysAllCases stx[0])
  if stx.getNumArgs == 2 && stx[0].isOfKind ``dsSentence then
    modifyGoalTracking fun gt => { gt with isPartOver := true }
    return ← inBlock (elabSentenceWithSteps stx[0] stx[1].getArgs)
  let sent := stx[0]
  let body := if sent.isOfKind ``dsSentence then sent[0] else sent
  -- A block header with nothing under it yet (`Case P holds.`) is an unfinished block, unless the
  -- sentence also means something on its own: `We show that P.` names the goal.
  let env ← getEnv
  if let some (key, handler) := findIndentedSectionHandler? env body then
    if (distillClauseAttr.getValues env key).isEmpty then
      runSectionHandler sent handler #[]
      return ()
  elabSentWithRecovery stx body

@[tactic dtUnparseableLine] def elabDtUnparseableLine : Tactic := fun stx => do
  elabSentWithRecovery stx stx[0]

end Distill.English
