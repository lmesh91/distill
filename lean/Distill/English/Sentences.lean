import Distill.English.Automation
import Distill.English.Otherwise
import Distill.English.Openings
import Distill.English.Recovery
import Distill.English.Subjects

/-!
# Whole sentences

A sentence is a main clause with an opening before it and more clauses after it: "If P, then Q, so R". Here its
clauses run one after another, under an assumption if that is how the sentence is meant.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

private def runLinkedPairs (first : Syntax) (linkedPairs : Array Syntax) (prevGoal? : Option MVarId)
    (prevGoalCount : Nat) : TacticM Unit := do
  let mut lastGoal? := prevGoal?
  let mut lastCount := prevGoalCount
  let mut previous := first
  for pair in linkedPairs do
    if pair.getNumArgs >= 2 then
      if ← onlyNamesCase pair[1] then continue
      let isPredicate := pair[1].isOfKind ``dscPredicate
      let sub ← if isPredicate then claimOfLastSubject previous pair[1] else inBaseCase (← resolveIt (some previous) pair[1])
      if !isPredicate then previous := sub
      let curGoals ← getGoals
      if curGoals.length < lastCount then
        -- "x ∈ A, as required" and "..., which is a contradiction" are about the goal that is closed.
        let env ← getEnv
        if readMove? env (clauseOf env sub) matches some .done | some (.contradiction #[] _) then
          continue
        let closedG? := (← (return (← getGoalTracking).lastClosedGoal?)) <|> lastGoal?
        if let (some closedG, some propStx) := (closedG?, claimOf? (← getEnv) sub) then
          let ok ← closedG.withContext do
            try
              let term ← distillPropToTerm propStx
              let claim ← instantiateMVars (← Tactic.elabTermEnsuringType term (mkSort Level.zero))
              isDefEq claim (← closedG.getType)
            catch _ => pure false
          if ok then continue
      lastGoal? := curGoals.head?; lastCount := curGoals.length
      elabClause sub .none
      finishBothSides sub

private def tryElabLocalLemma (mainClause : Syntax) (linkedPairs : Array Syntax)
    (reason : ResolvedReason) : TacticM Bool := do
  if linkedPairs.isEmpty || linkedPairs[0]!.getNumArgs < 2 ||
     !linkedPairs[0]![0].isOfKind ``dlColon then
    return false
  let some propStx := claimOf? (← getEnv) mainClause | return false
  if (← getGoals).isEmpty then return false
  let savedOuter ← saveState
  let claimType ← elabDistillProp propStx
  let outerGoals ← getGoals
  let gOuter ← getMainGoal
  let lemMVar ← gOuter.withContext (mkFreshExprSyntheticOpaqueMVar claimType)
  setGoals [lemMVar.mvarId!]
  let prevSuppress := (← getGoalTracking).suppressTacticRecording
  modifyGoalTracking fun gt => { gt with suppressTacticRecording := true }
  try
    let autoVars ← do
      if (mainReading propStx).isOfKind dpForEvery then pure ((← namesIntroduced propStx).map (·.getId))
      else pure #[]
    if !autoVars.isEmpty then
      let (_, g1) ← (← getMainGoal).introNP autoVars.size
      replaceMainGoal [g1]
    elabClause linkedPairs[0]![1] reason
    runLinkedPairs linkedPairs[0]![1] (linkedPairs.extract 1 linkedPairs.size) (some lemMVar.mvarId!) 1
    if !(← getGoals).isEmpty then throwError "local lemma proof left open subgoals"
    let pf ← instantiateMVars lemMVar
    if pf.hasExprMVar || pf.hasSorry then throwError "local lemma proof is incomplete"
    setGoals outerGoals
    let g ← getMainGoal
    let hypName ← g.withContext (mkFreshHypName "hlem")
    let tyStr ← g.withContext (ppExprOneLine claimType)
    let g1 ← g.assert hypName claimType pf
    let (lemFv, g2) ← g1.intro1P
    replaceMainGoal [g2]; recordLocalLemma lemFv
    modifyGoalTracking fun gt => { gt with suppressTacticRecording := prevSuppress }
    let pfStr ← g.withContext (formatCleanProofTerm pf)
    recordLeanTactic s!"have {hypName} : {tyStr} := {pfStr}"
    let rawSub := (linkedPairs[0]![1].reprint.getD "").trimAscii.toString
    if !rawSub.isEmpty then
      let claim ← g.withContext do (← Formula.of claimType).phrase
      recordImplicitDetail .lemma (say "Prove the helper claim {claim}." [("claim", claim.oneLine)])
        s!"have {hypName} : {tyStr} := {pfStr}" (depth := 0)
      for pair in linkedPairs do
        if pair.getNumArgs >= 2 then
          let subStr := (pair[1].reprint.getD "").trimAscii.toString
          if !subStr.isEmpty then
            let said := { text := markFormulas (← getEnv) (← getFileMap).source pair[1], source := subStr }
            recordImplicitDetail .substep (said ++ ".") s!"-- {subStr}" (depth := 1)
    return true
  catch e => restoreState savedOuter; throw e

/-- "If P, then Q" as the condition `P`, which can be about new objects, and the sentence without it. -/
private def splitConditional? (mainClause : Syntax) : TacticM (Option (Expr × Syntax)) := do
  let some claim := claimOf? (← getEnv) mainClause | return none
  let condition := mainReading (← withMainContext (chooseReading claim))
  unless condition.isOfKind dpIf do return none
  let opening ← mainClause.replaceM fun s =>
    return if s == claim then some (mkNode dpProp #[condition[3]]) else none
  let general ← elabDistillProp (mkNode dpProp #[condition.setArg 3 (mkNode dpTerm #[← `(True), mkNullNode])])
  if general.hasSorry || general.hasExprMVar then return none
  return some (general, opening)

/-- "If P, then n = 2 * k for some k, so Q", when what comes after it goes on with `k`: the case where `P` holds. -/
private def inCaseOf (mainClause : Syntax) (linkedPairs : Array Syntax) (reason : ResolvedReason) : TacticM Bool := do
  if (← getGoals).isEmpty then return false
  let saved ← saveState
  try
    let some (.forallE _ P (.const ``True _) _, opening) ← splitConditional? mainClause | return false
    unless ← withMainContext (isProp P) do return false
    discard <| openCaseWhere P
    let goals ← getGoals
    elabClause opening reason
    runLinkedPairs opening linkedPairs goals.head? goals.length
    return true
  catch _ =>
    undo saved
    return false

/-- "If P, then Q, so R": all of this is said under the assumption `P`, if it is not true without it. It
is the claim "if P, then R" with its proof in one sentence. "If P, then Q, which is impossible" says that `P` is
false. Returns whether the sentence can be read like this. -/
private def underAssumption (mainClause : Syntax) (linkedPairs : Array Syntax) (reason : ResolvedReason) :
    TacticM Bool := do
  if linkedPairs.isEmpty || (← getGoals).isEmpty then return false
  let env ← getEnv
  if (claimOf? env mainClause).isNone then return false
  let last := linkedPairs.back![1]
  let isRefuted := readMove? env (clauseOf env last) matches some (.contradiction ..)
  unless isRefuted || last.isOfKind ``dscPredicate || (claimOf? env last).isSome do return false
  let some (general, opening) ← splitConditional? mainClause | return false
  let rec size : Expr → Nat
    | .forallE _ _ body _ => size body + 1
    | _ => 0
  let count := size general
  let goals ← getGoals
  let g ← getMainGoal
  let saved ← saveState
  -- Run the sentence on a goal of this type. Returns the proof, what was introduced, and the Lean.
  let run (type : Expr) : TacticM (Expr × Array FVarId × Array String) := do
    let whole ← g.withContext (mkFreshExprSyntheticOpaqueMVar type)
    let mut inner := whole.mvarId!
    let mut objects := #[]
    let mut names := #[]
    for _ in [0:count] do
      let name ← inner.withContext do
        let .forallE x T _ _ ← instantiateMVars (← inner.getType) | throwError "expected an assumption"
        if ← isProp T then mkPropHypName T else pure x.eraseMacroScopes
      let (x, next) ← inner.intro name
      objects := objects.push x
      names := names.push (toString name)
      inner := next
    setGoals [inner]
    let outer := (← getGoalTracking).captured?
    modifyGoalTracking fun gt => { gt with captured? := some #[s!"intro {" ".intercalate names.toList}"] }
    elabClause opening reason
    runLinkedPairs opening linkedPairs (some inner) 1
    let lines := (← getGoalTracking).captured?.getD #[]
    modifyGoalTracking fun gt => { gt with captured? := outer }
    return (whole, objects, lines)
  try
    let statement ← if isRefuted then
        let rec refuted : Expr → Expr
          | .forallE x T body info => .forallE x T (refuted body) info
          | _ => mkConst ``False
        pure (refuted general)
      else do
        let (_, objects, _) ← run general
        withMainContext do
          let some d := (← getLCtx).lastDecl | throwError "no claim"
          -- In "so n * n = 2 * k is even", only that `n * n` is even makes sense without this sentence.
          let outer := (← g.getDecl).lctx
          let isKnown (e : Expr) := (collectFVars {} e).fvarIds.all fun x => objects.contains x || outer.contains x
          let parts := (ConnTree.ofVisible ``And (← instantiateMVars d.type)).leaves
          let said ← if parts.all isKnown then instantiateMVars d.type else
            match parts.filter isKnown with
            | #[] => throwError "this mentions something new"
            | known => pure (mkAndN known.toList)
          mkForallFVars (objects.map mkFVar) said
    undo saved
    unless (collectFVars {} statement).fvarIds.all (← g.getDecl).lctx.contains do
      throwError "this mentions something new"
    let (pf, _, lines) ← run statement
    let mut lines := lines
    if let [inner] ← getGoals then
      if let some lean ← inner.withContext (partOfFacts? inner) then
        setGoals []
        lines := lines.push lean
    if !(← getGoals).isEmpty then throwError "this does not finish"
    let pf ← instantiateMVars pf
    if pf.hasExprMVar || pf.hasSorry then throwError "this is incomplete"
    setGoals goals
    g.withContext do
      let steps := lines.map fun l => "  " ++ l.replace "\n" "\n  "
      let statement := match statement with
        | .forallE _ P (.const ``False _) _ => mkNot P
        | e => e
      if count == 1 then
        let fact ← (← Formula.of general.bindingDomain!).asClaim
        recordImplicitDetail .detail
          (say "All of this sentence is under the assumption that {fact}." [("fact", fact)]) "-- assumption"
      let lean := "\n".intercalate (#["("] ++ steps ++ #[")"]).toList
      -- "If x were in A, then … So x ∉ A." says the conclusion after it, so this is a fact first.
      let h ← mkPropHypName statement
      let (h', g') ← (← g.assert h statement pf).intro1P
      replaceMainGoal [g']
      modifyGoalTracking fun gt => { gt with lastClaim? := some h' }
      recordLeanTactic s!"have {h} : {← ppExprOneLine statement} := by {lean}"
      -- "Conversely, if x ∈ B, then P, so x ∈ A" is the part of the goal that says `B ⊆ A`.
      if statement.isForall && (← getGoals).length > 1 then finishKnownGoal (asSaid := true)
    return true
  catch _ =>
    undo saved
    return false
where
  /-- Close `inner` with a part of a fact. -/
  partOfFacts? (inner : MVarId) : TacticM (Option String) := do
    let target ← instantiateMVars (← inner.getType)
    for (type, pf, lean) in (← factParts).reverse do
      if ← withReducible (isDefEq type target) then
        inner.assign pf
        return some s!"exact {lean}"
    return none

/-- Whether a sentence says "if P, then Q", where `P` is one of the cases of a fact. -/
private def isAboutCase (clause : Syntax) : TacticM Bool := do
  if (← getGoals).isEmpty then return false
  let some claim := claimOf? (← getEnv) clause | return false
  let reading := mainReading claim
  unless reading.isOfKind dpIf do return false
  withMainContext do
    let some P ← observing? (elabDistillProp (mkNode dpProp #[reading[1]])) | return false
    (← factParts).anyM fun (type, _) => do
      -- "x ∈ A ∪ B" is "x ∈ A or x ∈ B".
      let type ← if type.isAppOf ``Membership.mem then whnf type else pure type
      let tree := ConnTree.ofVisible ``Or type
      if tree matches .leaf _ then return false
      tree.leaves.anyM fun leaf => withReducible (isDefEq leaf P)

/-- Whether a sentence begins with "In both cases". -/
private def saysInAllCases (body : Syntax) : Bool :=
  let b := unwrapChoice body (some ``dsbPrefixed)
  b.isOfKind ``dsbPrefixed && b[0].getArgs.any fun d => (unwrapChoice d).isOfKind ``ddAdverb &&
    hasWord d ["case", "cases", "way"]

/-- "In both cases, P" finishes every case that is still open. -/
private def finishCases (clause : Syntax) (reason : ResolvedReason) : TacticM Bool := do
  leaveFlatCase
  let left := (← getGoalTracking).leftCases
  let goals ← getGoals
  unless !left.isEmpty && goals.all fun g => left.any (·.1 == g) do return false
  for _ in goals do
    let before := (← getGoals).length
    elabClause clause reason
    if (← getGoals).length ≥ before then
      throwErrorAt clause "this is not what was to be shown in each case"
  modifyGoalTracking fun gt => { gt with leftCases := #[] }
  return true

/-- "If n is even, then P. If n is odd, then P. In either case, P": that these are all the cases is left to the reader, so it has to
be a routine step. -/
private def showAllCases (ref clause : Syntax) : TacticM Unit := do
  if (← getGoals).isEmpty then return
  let some propStx := claimOf? (← getEnv) clause | return
  withMainContext do
    let some claim ← observing? (Term.withoutErrToSorry (elabDistillProp propStx)) | return
    let mut cases : Array Expr := #[]
    for d in (← getLCtx).decls.toArray.reverse.filterMap id do
      if d.isImplementationDetail then continue
      let some (P, Q) := (← instantiateMVars d.type).consumeMData.arrow? | break
      unless (← isProp P) && (← withReducible (isDefEq Q claim)) do break
      cases := cases.push P
    if cases.size < 2 then return
    let all := cases.pop.foldl (init := cases.back!) fun rest P => mkApp2 (mkConst ``Or) P rest
    for (type, _) in ← factParts do
      let known := (ConnTree.ofVisible ``Or type).leaves
      if known.size > 1 && (← known.allM fun P => cases.anyM fun Q => withReducible (isDefEq P Q)) then return
    let last? := (← getGoalTracking).lastClaim?
    let found ← try proveClaimWithAudit all #[] .none catch _ =>
      throwErrorAt ref m!"This needs that these are all the cases, so that {← inWords all}. Say why that is before it"
    applyOrAssertClaim all found
    modifyGoalTracking fun gt => { gt with lastClaim? := last? }

/-- "a = b" as "a is congruent to b modulo m", with the word that the library or the document has for that -/
private def asCongruences (m clause : Syntax) : TacticM Syntax := do
  let .ok sample := Parser.runParserCategory (← getEnv) `distill_prop "theleft is congruent to theright modulo themodulus" | return clause
  let wanted := mainReading sample
  return clause.replaceM (m := Id) fun s => do
    unless s.isOfKind dpTerm && s[0].isOfKind ``«term_=_» do return none
    let (left, right) := (s[0][0], s[0][2])
    return some <| wanted.replaceM (m := Id) fun t => return match t with
      | .ident _ _ x _ => if x == `theleft then some left else if x == `theright then some right else if x == `themodulus then some m else none
      | .atom _ word => some (.atom (.fromRef s) word)
      | _ => none

partial def elabSentBody (body : Syntax) : TacticM Unit := do
  let last? := (← getGoalTracking).lastClaim?
  run body
  -- "If P, then …. Otherwise, …."
  if let some claim := claimOf? (← getEnv) (mainClause body) then
    if (mainReading claim).isOfKind dpIf then rememberConditional (← getRef) last?
where
  run (body : Syntax) : TacticM Unit := do
  let b := unwrapChoice body (some ``dsbPrefixed)
  if b.isOfKind ``dsbError then
    let problem := b[0].isStrLit?.getD "parse error"
    let source := (← getFileMap).source
    let written := b.getRange?.elim "" fun r => String.Pos.Raw.extract source r.start r.stop
    let lctx ← getLCtx
    -- What has a name here is not a word that can be left out.
    let words := ((written.split fun c => !(c.isAlphanum || c == '_' || c == '\'')).toStringList.filter (!·.isEmpty)).eraseDups
    let isKnown ← words.filterM fun w => do
      return lctx.usesUserName (.mkSimple w) || !(← resolveGlobalName (.mkSimple w)).isEmpty
    if let .ok sentence := Parser.runParserCategory (← getEnv) `distill_sentence (written.trimAscii.toString ++ ".") then
      offerReading b (written.trimAscii.toString ++ ".")
      logStepErrorAt b "End this sentence with a full stop"
      -- It is clear what it says, so the rest is checked with it.
      return ← run <| sentence[0].rewriteBottomUp fun stx => stx.setInfo (.fromRef b)
    let (suggestions, claim?) := suggestReadings (← getEnv) written (isKnown.contains ·)
    let makesSense (claim : Syntax) : TacticM Bool := do
      -- After the end of a proof, nobody knows any more what `m` was. Words that nobody knows are still no suggestion.
      if (← getGoals).isEmpty then
        -- "Therefore, doen."
        let mut words := 0
        for part in claim.topDown (firstChoiceOnly := true) do if part.isAtom || part.isIdent then words := words + 1
        if words == 1 then return false
        return (claim.find? fun s => s.isOfKind dcUnknown || (s.isIdent && [`a, `an].contains s.getId && !lctx.usesUserName s.getId)).isNone
      let state ← saveState
      Core.resetMessageLog
      let read? ← observing? (Term.withoutErrToSorry (elabDistillProp claim))
      let ok := read?.any (!·.hasSorry) && !(← Core.getMessageLog).hasErrors
      state.restore
      return ok
    -- "So an even number." can be read, and says nothing. What is suggested has to be of use.
    let env ← getEnv
    let suggestions ← suggestions.filterM fun suggestion => do
      let claim? := claim? <|> do
        let read ← (Parser.runParserCategory env `distill_sentence suggestion).toOption
        claimOf? env (mainClause read[0])
      claim?.elim (pure true) makesSense
    match suggestions with
    | #[] => logStepErrorAt b problem
    | suggestions =>
      for suggestion in suggestions do offerReading b suggestion
      logStepErrorAt b m!"This sentence cannot be read. Did you mean this?\n{"\n".intercalate (suggestions.toList.map ("  " ++ ·))}"
    return ()
  if b.isOfKind ``dsbIfThen then
    for d in b[0].getArgs do
      if d.isOfKind ``ddOtherwise then openOtherwise d else discard <| elabDiscourse d
    withRef b[2] (elabClause (mkNode ``dcSuppose #[mkAtom "", b[2]]))
    return ← run (mkNode ``dsbPlain #[b[5], b[6]])
  rememberGoal
  if !(← getGoals).isEmpty then showSides body
  let (mainClause, linkedPairs, reason) ←
    if b.isOfKind ``dsbPrefixed then
      let mut r : ResolvedReason := .none
      for d in b[0].getArgs do
        if d.isOfKind ``ddOtherwise then openOtherwise d; continue
        let dr ← elabDiscourse d
        if !(dr matches .none) then r := dr
      pure (b[1], b[2].getArgs, r)
    else if b.isOfKind ``dsbPlain then pure (b[0], b[1].getArgs, .none)
    else return ()
  let modulo? := if b.isOfKind ``dsbPrefixed then b[0].getArgs.findSome? fun d => if d.isOfKind ``ddModulo then some d[1] else none else none
  -- "Modulo 3 we get a^2 ≡ 1 (mod 3)" says it twice.
  if let some m := modulo? then if !(← getGoals).isEmpty then withMainContext do discard <| Term.elabTerm m none
  let inside (clause : Syntax) : TacticM Syntax := modulo?.elim (pure clause) (asCongruences · clause)
  let mainClause ← inside mainClause
  let linkedPairs ← linkedPairs.mapM fun pair => return pair.setArg 1 (← inside pair[1])
  -- "P where c = a + b" uses the name before it says what it is for.
  let (names, linkedPairs) := linkedPairs.partition (·[0].isOfKind ``dlWhere)
  for pair in names do elabClause pair[1] .none
  if ← tryElabLocalLemma mainClause linkedPairs reason then return ()
  let env ← getEnv
  if saysInAllCases body && linkedPairs.isEmpty then if ← finishCases mainClause reason then return ()
  if saysInAllCases body then showAllCases body mainClause
  -- "In both cases, P", when each case showed it already
  if saysInAllCases body && (← getGoals).isEmpty then modifyGoalTracking fun gt => { gt with closedInOtherWords := true }
  let mainClause ← inBaseCase (← resolveIt none mainClause)
  if linkedPairs.back?.any fun pair => readMove? env (clauseOf env pair[1]) matches some (.contradiction ..) then
    if ← underAssumption mainClause linkedPairs reason then return ()
  -- After "x ∈ B or x ∈ C", what "If x ∈ B, then P, so Q" says of `Q` is only about that case.
  if ← isAboutCase mainClause then if ← underAssumption mainClause linkedPairs reason then return ()
  -- "P, so if Q were false, then R, which is impossible": `P`, and then a sentence of its own about what is false.
  if reason matches .none then if linkedPairs.back?.any fun pair => readMove? env (clauseOf env pair[1]) matches some (.contradiction ..) then
    let isConditional (pair : Syntax) := (claimOf? env pair[1]).any fun claim => (mainReading claim).isOfKind dpIf
    if let some i := linkedPairs.findIdx? isConditional then if i + 1 < linkedPairs.size then
      run (mkNode ``dsbPlain #[mainClause, mkNullNode (linkedPairs.extract 0 i)])
      return ← run (mkNode ``dsbPlain #[linkedPairs[i]![1], mkNullNode (linkedPairs.extract (i + 1) linkedPairs.size)])
  let before ← saveState
  let beforeGoals ← getGoals
  try
    elabClause mainClause reason
    finishBothSides mainClause
    runLinkedPairs mainClause linkedPairs beforeGoals.head? beforeGoals.length
  catch e =>
    let after ← saveState
    undo before
    if ← underAssumption mainClause linkedPairs reason then return ()
    if ← inCaseOf mainClause linkedPairs reason then return ()
    restoreState after
    throw e

end Distill.English
