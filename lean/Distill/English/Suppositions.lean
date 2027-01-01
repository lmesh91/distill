import Distill.English.Automation
import Distill.English.Splitting
import Distill.English.KnownGoals
import Distill.English.Construct

/-!
# Suppositions

"Let x ∈ A" and "Suppose that P": what the goal assumes, the same in other words, one side of `P ↔ Q`, or the
opposite of what is to be shown.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

def introMemCore (xId : Ident) (setTerm : TSyntax `term) : TacticM Unit := do
  introLeadingBindersAndArrows setTerm
  withMainContext do
    let g ← getMainGoal
    let target ← g.getType
    modifyGoalTracking fun gt => { gt with generalGoals := gt.generalGoals.push g }
    let (g, targetWhnf) ← unfoldEqViaExt g (← whnf target)
    if !targetWhnf.isForall then
      let tgtPp ← ppExpr target
      if let some (part, _) := targetWhnf.and? then
        throwError "'{tgtPp}' has two parts. Say which one you show, as in 'We show that {← ppExpr part}.'"
      throwError (
        m!"cannot introduce '{xId.getId} ∈ ...': current goal '{tgtPp}' " ++
        m!"is not a universal statement or subset inclusion"
      )
    if !target.isForall && !target.isAppOfArity ``Eq 3 then
      if let some concept ← resolveOverload? target then
        let goal ← Formula.of targetWhnf (inWords := true)
        let unfolded : Move Formula Reason := .reduce goal { definition? := concept }
        recordImplicitDetail .unfold (← unfolded.say).oneLine s!"dsimp [{concept.declName}]"
    let (_, g1) ← g.intro xId.getId
    g1.withContext do
      let t1 ← g1.getType
      let t1Whnf ← whnf t1
      let (g1, t1Whnf, extraSubgoals, didSplitIff) ←
        if t1Whnf.isAppOfArity ``Iff 2 then
          let sgs ← g1.apply (← mkConstWithFreshMVarLevels ``Iff.intro)
          recordImplicitDetail .split
            "We show both directions." "constructor"
          match sgs with
          | gFwd :: rest => pure (gFwd, ← gFwd.withContext (whnf (← gFwd.getType)), rest, true)
          | [] => pure (g1, t1Whnf, [], true)
        else pure (g1, t1Whnf, [], false)
      if !t1Whnf.isArrow then
        let t1Pp ← ppExpr t1
        throwError (
          m!"cannot assume membership: goal after introducing '{xId.getId}' is '{t1Pp}', " ++
          m!"not an implication"
        )
      let dom := t1Whnf.bindingDomain!
      let expectedSetTy? : Option Expr ←
        if dom.isAppOf ``Membership.mem && dom.getAppNumArgs >= 4 then
          try some <$> inferType dom.getAppArgs[3]! catch _ => pure none
        else pure none
      let expectedMem ←
        match expectedSetTy? with
        | some setTy =>
          let sExpr ← Tactic.elabTermEnsuringType setTerm setTy
          let xFVar ← Term.elabTerm xId none
          instantiateMVars (← mkAppM ``Membership.mem #[sExpr, xFVar])
        | none =>
          let setSrc := (setTerm.raw.reprint.getD "").trimAscii.toString
          let memSrc := s!"{xId.getId} ∈ {setSrc}"
          let memStx ← match Parser.runParserCategory (← getEnv) `term memSrc with
            | .ok st => pure st | .error _ => `($xId ∈ $setTerm)
          instantiateMVars (← Tactic.elabTermEnsuringType memStx (mkSort Level.zero))
      if !expectedMem.hasSorry && !dom.hasSorry && !(← isDefEq dom expectedMem) then
        let (dStr, eStr) ← withCleanLCtx do pure (← ppExprOneLine dom, ← ppExprOneLine expectedMem)
        throwError "expected membership assumption '{dStr}', but proof wrote '{eStr}'"
      let p1? := xId.raw.getPos? (canonicalOnly := true)
      let p2? := setTerm.raw.getTailPos? (canonicalOnly := true)
      if let (some p1, some p2) := (p1?, p2?) then
        let spanInfo := SourceInfo.original "".toRawSubstring p1 "".toRawSubstring p2
        let spanStx := Syntax.node spanInfo `term_mem_span #[]
        Elab.pushInfoLeaf (.ofTermInfo {
          elaborator := `Distill.mathSpan, lctx := ← getLCtx
          expectedType? := some (mkSort Level.zero), expr := expectedMem, stx := spanStx
        })
      let hypName ← mkPropHypName expectedMem s!"h{xId.getId}"
      let (_, g2) ← g1.intro hypName
      replaceMainGoal (g2 :: extraSubgoals)
      if didSplitIff then
        recordMove `intro [("names", toString xId.getId)]
        recordMove `split
        recordMove `intro [("names", toString hypName)]
      else recordMove `intro [("names", s!"{xId.getId} {hypName}")]

private def findContextHypId? (expected : Expr) : MetaM (Option FVarId) := do
  for d in (← getLCtx).decls.toList.reverse.filterMap id do
    if !d.isImplementationDetail then
      if ← isDefEq d.type expected then return some d.fvarId
      let tyW ← whnf d.type
      if tyW.isAppOfArity ``And 2 then
        if (← isDefEq tyW.appFn!.appArg! expected) || (← isDefEq tyW.appArg! expected) then
          return some d.fvarId
  return none

/-- What is known, for the author: "n is even and k > 0". -/
private def knownFacts : MetaM String := withCleanLCtx do
  let mut ps : Array String := #[]
  for d in (← getLCtx).decls.toList.filterMap id do
    if !d.isImplementationDetail && (← isProp d.type) then
      let s ← inWords d.type
      if !ps.contains s then ps := ps.push s
  return match ps.toList with
    | [] => ""
    | [p] => p
    | ps => s!"{", that ".intercalate ps.dropLast}, and that {ps.getLast!}"

/-- To show `P → Q`, it is enough to show `contrary → opposite P`, where `contrary` is the opposite
of `Q`. Returns a proof of `P → Q` from a proof `h` of that. -/
def fromContrapositive (P Q contrary h : Expr) : MetaM Expr :=
  withLocalDeclD `h P fun p => do withLocalDeclD `h contrary fun q => do
    let contradiction := match ← negated? P with
      | some _ => mkApp p (mkApp h q)
      | none => mkApp2 h q p
    let refute ← mkLambdaFVars #[q] contradiction
    mkLambdaFVars #[p] (← if (← negated? Q).isSome then pure refute
      else mkAppOptM ``Classical.byContradiction #[Q, refute])

/-- The Lean for `fromContrapositive`. -/
def fromContrapositiveLean (P Q : Expr) (h : Name) : MetaM String := do
  if (← negated? P).isNone && (← negated? Q).isNone then
    return s!"{← unresolveNameGlobal ``Distill.of_contrapositive} {h}"
  let refutation := if (← negated? P).isSome then s!"p ({h} q)" else s!"{h} q p"
  return if (← negated? Q).isSome then s!"fun p q => {refutation}"
    else s!"fun p => Classical.byContradiction fun q => {refutation}"

/-- Replace the goal `P → Q` by its contrapositive. -/
def contrapose (g : MVarId) (P Q : Expr) : TacticM MVarId := g.withContext do
  let contrary ← opposite Q
  let new ← mkArrow contrary (← opposite P)
  let rest ← mkFreshExprSyntheticOpaqueMVar new
  g.assign (← fromContrapositive P Q contrary rest)
  let h ← mkFreshHypName
  recordLeanTactic
    s!"suffices {h} : {← ppExprOneLine new} from {← fromContrapositiveLean P Q h}"
  return rest.mvarId!

/-- Suppose `contrary`, the opposite of what is to be shown, by contradiction. -/
def supposeContrary (g : MVarId) (contrary : Expr) : TacticM MVarId := g.withContext do
  -- "Hence x ∈ B" can come after the contradiction.
  modifyGoalTracking fun gt => { gt with generalGoals := gt.generalGoals.push g }
  let h ← mkPropHypName contrary
  let target ← g.getType
  if let some refuted ← negated? target then
    if ← isDefEq contrary refuted then
      recordLeanTactic s!"intro {h}" .above
      return (← g.intro h).2
  let rest ← mkFreshExprSyntheticOpaqueMVar (mkForall h .default contrary (mkConst ``False))
  g.assign (← mkAppOptM ``Classical.byContradiction #[target, rest])
  recordLeanTactic s!"refine Classical.byContradiction fun {h} => ?_" .above
  return (← rest.mvarId!.intro1P).2

/-- A proof of `claim` by arithmetic, from nothing else that is known than the facts `kept`. -/
private def arithmeticAlone? (claim : Expr) (kept : Array FVarId := #[]) : TacticM (Option Expr) := withMainContext do
  let saved ← saveState
  try
    let pf ← mkFreshExprSyntheticOpaqueMVar claim
    let goals ← getGoals
    let facts ← (← getLCtx).decls.toArray.filterMap id |>.filterM fun d => isProp d.type
    setGoals [← pf.mvarId!.tryClearMany (facts.map (·.fvarId) |>.filter (!kept.contains ·))]
    withEnableInfoTree false <| withoutRecover <| evalTactic (← `(tactic| (first | omega | (constructor <;> intro h <;> omega))))
    setGoals goals
    return some (← instantiateMVars pf)
  catch _ =>
    undo saved
    return none

/-- A proof that `fact` is the opposite of `target` in other words. It has to be about the same objects, mean the same whatever is known of them, and be
possible. If not, "Suppose that n + 1 = n" would be the opposite of everything that is true of `n`. What is known of them can only be how large they are:
"n ≥ 2" is the opposite of "n = 1" for a positive integer `n`. -/
private def oppositeInOtherWords? (target fact : Expr) : TacticM (Option Expr) := withMainContext do
  let objects (e : Expr) : Array FVarId := (collectFVars {} e).fvarIds
  if (objects fact).any (!(objects target).contains ·) || (objects target).any (!(objects fact).contains ·) then return none
  let opposite ← opposite target
  let bounds ← (← getLCtx).decls.toArray.filterMap id |>.filterM fun d => do
    if d.isImplementationDetail || !(← isProp d.type) then return false
    let type := (← instantiateMVars d.type).consumeMData
    return [``LT.lt, ``LE.le, ``GT.gt, ``GE.ge].any type.isAppOf && (objects type).all (objects fact).contains
  for kept in [#[], bounds.map (·.fvarId)] do
    if (← arithmeticAlone? (mkNot fact) kept).isSome then return none
    if let some same ← arithmeticAlone? (mkIff opposite fact) kept then return some same
    if bounds.isEmpty then break
  return none

/-- From the opposite of what is to be shown, `h`, to the same in the words of the author -/
private def sayInOtherWords (h same fact : Expr) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let name ← mkPropHypName fact
    let (_, g) ← (← g.assert name fact (← mkAppM ``Iff.mp #[same, h])).intro1P
    replaceMainGoal [g]
    recordLeanTactic s!"have {name} : {← ppExprOneLine fact} := by omega"

/-- "Suppose that P" when `P` is not what the goal assumes, but the opposite of what it says. Then
the author argues by contradiction, or by contraposition when the goal is an implication. -/
private def supposeOpposite? (g : MVarId) (fact : Expr) : TacticM Bool := g.withContext do
  let target ← instantiateMVars (← g.getType)
  if fact.hasSorry || target.hasSorry then return false
  if target.isArrow then
    let (P, Q) := (target.bindingDomain!, target.bindingBody!)
    let isWritten ← isDefEq fact (← opposite Q)
    let same? ← if isWritten then pure none else oppositeInOtherWords? Q fact
    if isWritten || same?.isSome then
      let h ← mkPropHypName (← opposite Q)
      let (contrary, rest) ← (← contrapose g P Q).intro h
      recordLeanTactic s!"intro {h}"
      let claim ← (← Formula.of (← mkArrow fact (← opposite P))).asClaim
      recordImplicitDetail .detail (say "Here we show the contrapositive: {claim}." [("claim", claim)]) "-- the contrapositive"
      replaceMainGoal [rest]
      if let some same := same? then sayInOtherWords (.fvar contrary) same fact
      return true
  if !(← isDefEq fact (mkNot target)) then return false
  replaceMainGoal [← supposeContrary g fact]
  return true

/-- "Suppose a ≤ 5 and b ≤ 5", when "a > 5 or b > 5" is to be shown: the opposite in other words. -/
private def supposeEquivalent? (fact : Expr) : TacticM Bool := withMainContext do
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  if fact.hasSorry || target.hasSorry || (← whnfR target).isConstOf ``False then return false
  let isKnown (e : Expr) : MetaM Bool := do
    return (← (← getLCtx).findDeclRevM? fun d => do
      return if !d.isImplementationDetail && (← withReducible (isDefEq d.type e)) then some d else none).isSome
  if ← isKnown fact then return false
  let opposite ← opposite target
  if ← withReducible (isDefEq fact opposite) then return false
  let some same ← oppositeInOtherWords? target fact | return false
  let saved ← saveState
  try
    let g ← supposeContrary g opposite
    g.withContext do
      let some h := (← getLCtx).lastDecl | throwError "nothing was supposed"
      replaceMainGoal [g]
      sayInOtherWords h.toExpr same fact
    return true
  catch _ =>
    undo saved
    return false

/-- If the goal is `P ↔ Q`, supposing `P` or `Q` begins the proof of that direction. The other is left for
later. Returns whether that is so. -/
private def supposeOneSide? (fact : Expr) : TacticM Bool := do
  let g ← getMainGoal
  let some (P, Q) := (← instantiateMVars (← whnfR (← g.getType))).iff? | return false
  let isForward ← withReducible (isDefEq fact P)
  unless isForward || (← withReducible (isDefEq fact Q)) do return false
  splitGoalExtOrIff
  if !isForward then goToGoal 1
  return true

/-- "Suppose P or Q, and suppose that R", when `(P ∨ Q) ∧ R` is what the goal assumes. -/
private def assumePartOf (dom fact : Expr) : TacticM Bool := withMainContext do
  let tree := ConnTree.ofVisible ``And (← instantiateMVars dom)
  if tree matches .leaf _ then return false
  unless ← tree.leaves.anyM fun part => withReducible (isDefEq part fact) do return false
  let mut names := #[]
  for part in tree.leaves do names := names.push (← mkPropHypName part "h" names)
  let lean := s!"intro ⟨{tree.pattern ", " "⟨" "⟩" names}⟩"
  let .ok tactic := Parser.runParserCategory (← getEnv) `tactic lean | return false
  withEnableInfoTree false <| withoutRecover <| evalTactic tactic
  recordLeanTactic lean
  for part in tree.leaves do
    unless ← withReducible (isDefEq part fact) do
      let said ← withMainContext do (← Formula.of part).asFact
      recordImplicitDetail .unpack (say "We also suppose that {fact}." [("fact", said)]) s!"-- {lean}"
  return true

/-- "Suppose n is odd", when the goal assumes that `n` is not even. Both have to say the same: each follows
from the other in a routine step. -/
private def assumeInOtherWords (ref : Syntax) (dom fact : Expr) : TacticM Bool := withMainContext do
  if dom.hasSorry || fact.hasSorry || dom.hasExprMVar || fact.hasExprMVar then return false
  let saved ← saveState
  let messages ← Core.getMessageLog
  try
    let follows (given claim : Expr) : TacticM (MVarId × JustificationResult) := do
      let h ← mkPropHypName given
      let goal ← mkFreshExprSyntheticOpaqueMVar (mkForall h .default given (← getMainTarget))
      let (_, g) ← goal.mvarId!.intro1P
      let goals ← getGoals
      setGoals [g]
      let found ← withMainContext (withRef ref (proveClaimWithAudit claim #[] .none))
      setGoals goals
      return (g, found)
    let before ← saveState
    -- "a or b", for "not both not a and not b"
    let sameByLogic ← try
        let same ← mkFreshExprSyntheticOpaqueMVar (mkIff dom fact)
        let goals ← getGoals
        setGoals [same.mvarId!]
        withEnableInfoTree false <| withoutRecover <| evalTactic (← `(tactic| (constructor <;> intro h <;> simp only [Classical.not_and_iff_not_or_not, not_or, Classical.not_not] at h ⊢ <;> exact h)))
        setGoals goals
        pure true
      catch _ => pure false
    undo before
    if sameByLogic then
      let g ← getMainGoal
      let others := (← getGoals).drop 1
      let .forallE _ _ target _ ← whnf (← g.getType) | return false
      let h ← mkPropHypName fact
      let rest ← mkFreshExprSyntheticOpaqueMVar (mkForall h .default fact target)
      let lean := s!"suffices {h} : {← ppExprOneLine (← instantiateMVars (← inferType rest))} from fun other => {h} \
        (by simp only [Classical.not_and_iff_not_or_not, not_or, Classical.not_not] at other ⊢; exact other)"
      let same ← mkFreshExprSyntheticOpaqueMVar (← mkArrow dom fact)
      setGoals [same.mvarId!]
      withEnableInfoTree false <| withoutRecover <| evalTactic (← `(tactic| (intro h; simp only [Classical.not_and_iff_not_or_not, not_or, Classical.not_not] at h ⊢; exact h)))
      setGoals (g :: others)
      let pf ← withLocalDeclD `other dom fun x => do mkLambdaFVars #[x] (mkApp rest (mkApp (← instantiateMVars same) x))
      g.assign pf
      replaceMainGoal [rest.mvarId!]
      recordLeanTactic lean
      let (_, g) ← rest.mvarId!.intro h
      replaceMainGoal [g]
      recordMove `intro [("names", toString h)]
      return true
    discard <| follows fact dom
    undo before
    let g ← getMainGoal
    let h ← mkPropHypName dom
    let (_, g) ← g.intro h
    replaceMainGoal [g]
    recordMove `intro [("names", toString h)]
    let found ← withMainContext (withRef ref (proveClaimWithAudit fact #[] .none))
    let (_, g) ← (← g.assert (← g.withContext (mkPropHypName fact)) fact found.pf).intro1P
    replaceMainGoal [g]
    let lean := match found.recordedLean with | .inl term => term | .inr tac => byBlock tac
    g.withContext do
      let some d := (← getLCtx).lastDecl | return
      recordLeanTactic s!"have {d.userName} : {← ppExprOneLine fact} := {lean}"
    return true
  catch _ =>
    undo saved
    Core.setMessageLog messages
    return false

/-- "Assume that every m < n with m ≥ 2 has a prime factor", in a strong induction: what is supposed already, in other
words. It has to follow from that alone. -/
private def restatesInductionHypothesis (item : Syntax) (expected : Expr) : TacticM Bool := withMainContext do
  unless expected.consumeMData.isForall && !expected.hasSorry do return false
  let goals := (← getGoalTracking).inductionGoals.map (·.1)
  if goals.isEmpty then return false
  let saved ← saveState
  let messages ← Core.getMessageLog
  for d in (← getLCtx).decls.toArray.reverse.filterMap id do
    if d.isImplementationDetail || !(← isProp d.type) then continue
    unless (← goals.anyM fun g => return ((← getMCtx).findDecl? g).any (·.lctx.contains d.fvarId)) do continue
    unless (← instantiateMVars d.type).consumeMData.isForall do continue
    try
      let fact : ResolvedFact := { stx := item, prop := d.type, pf := d.toExpr, fvarIds := #[d.fvarId] }
      let found ← proveClaimWithAudit expected #[fact] .none
      let h ← mkPropHypName expected "h"
      let (_, g) ← (← (← getMainGoal).assert h expected found.pf).intro1P
      replaceMainGoal [g]
      let lean := match found.recordedLean with | .inl term => term | .inr tac => byBlock tac
      recordLeanTactic s!"have {h} : {← ppExprOneLine expected} := {lean}"
      return true
    catch _ =>
      undo saved
      Core.setMessageLog messages
  return false

/-- "Let a be even and b odd", where the goal is about all `x` and `y` with `x` even and `y` odd: what is said of `a`
can come before `b`. If one of the later assumptions of the goal is `fact`, make it the first. -/
private def bringForward (fact : Expr) : TacticM Bool := withMainContext do
  let g ← getMainGoal
  let goal ← instantiateMVars (← g.getType)
  let .forallE _ T _ _ := goal.consumeMData | return false
  if ← isProp T then return false
  let found? ← forallTelescope goal fun xs body => do
    for x in xs, i in [0:xs.size] do
      let type ← instantiateMVars (← inferType x)
      unless ← isProp type do continue
      if xs.any fun y => type.containsFVar y.fvarId! then continue
      unless ← withReducible (isDefEq type fact) do continue
      let others := xs.eraseIdx! i
      return some (← mkForallFVars (#[x] ++ others) body, xs.size, i)
    return none
  let some (first, count, i) := found? | return false
  let rest ← mkFreshExprSyntheticOpaqueMVar first
  let pf ← forallTelescope goal fun xs _ => do mkLambdaFVars xs (mkAppN rest (#[xs[i]!] ++ xs.eraseIdx! i))
  g.assign pf
  let h ← mkFreshHypName
  let names := (Array.range count).map fun j => s!"x{j + 1}"
  let args := #[names[i]!] ++ names.eraseIdx! i
  recordLeanTactic s!"suffices {h} : {← ppExprOneLine first} from fun {" ".intercalate names.toList} => {h} {" ".intercalate args.toList}"
  replaceMainGoal [rest.mvarId!]
  return true

partial def assumeOneProp (item : Syntax) (expected : Expr) (canBeCase := false) :
    TacticM (Option FVarId) := withMainContext do
  -- "Suppose x ∈ ℤ" for an integer `x` has been checked already.
  if expected.isConstOf ``True then return none
  if ← supposeOneSide? expected then return ← assumeOneProp item expected canBeCase
  let g ← getMainGoal
  let tWhnf ← whnf (← g.getType)
  let expWhnf ← whnf expected
  let checkExisting : TacticM Bool := do
    if let some fv ← findContextHypId? expected then
      let key := (fv, ← ppExprOneLine expected)
      if (← getGoalTracking).restatedFVars.contains key then
        logWarningAt item m!"it has been supposed already that {← inWords expected}"
      else modifyGoalTracking fun gt => { gt with restatedFVars := gt.restatedFVars.insert key }
      return true
    return false
  if !tWhnf.isArrow then
    if ← bringForward expected then return ← assumeOneProp item expected canBeCase
    if ← supposeEquivalent? expected then return none
    if expWhnf.isAppOfArity ``And 2 then
      let _ ← assumeOneProp item expWhnf.appFn!.appArg! canBeCase
      let _ ← assumeOneProp item expWhnf.appArg! canBeCase
      return none
    if ← checkExisting then return none
    if ← supposeOpposite? g expected then return none
    if ← restatesInductionHypothesis item expected then return none
    -- "By Lemma 3, P or Q. Suppose that P. … This is a contradiction." looks at one case after another without saying so.
    if ← (← getLCtx).decls.toArray.filterMap id |>.anyM fun d => return !d.isImplementationDetail && (← isCaseOf expected d.type) then
      elabClause (mkNode ``dcOpenCase #[mkAtom "", item])
      return none
    let said ← inWords expected
    if ← withReducible (isDefEq expected (← g.getType)) then
      throwErrorAt item "that {said} is what is to be shown, so the proof cannot suppose it"
    let given ← knownFacts
    let known := if given.isEmpty then "Nothing is given here" else s!"What is known is that {given}"
    if expected.hasSorry then throwErrorAt item "it is not given that {said}"
    let message := m!"it is not given that {said}, so with this the proof is only about a special case. {known}. To look at \
      one case after another, write \"Case 1: {said}.\""
    let isRefuted ← (← factParts).anyM fun (type, _) => do
      let some P ← negated? type | return false
      withReducible (isDefEq P expected)
    if !canBeCase || isRefuted then throwErrorAt item message
    -- The other case can come after this one, as in "Suppose that n is even. … Suppose that n is odd. …"
    let before ← getGoals
    elabClause (mkNode ``dcOpenCase #[mkAtom "", item])
    let others := (← getGoals).tail.filter (!before.contains ·)
    modifyGoalTracking fun gt => { gt with supposedCases := gt.supposedCases ++ others.toArray.map ((·, item, message)) }
    return none
  let dom := tWhnf.bindingDomain!
  if ← isDefEq dom expected then
    let hypName ← mkPropHypName expected
    let (fv, g') ← g.intro hypName
    replaceMainGoal [g']
    let key := (fv, ← ppExprOneLine expected)
    modifyGoalTracking fun gt => { gt with restatedFVars := gt.restatedFVars.insert key }
    recordMove `intro [("names", toString hypName)]
    return some fv
  if ← assumePartOf dom expected then return none
  if ← assumeInOtherWords item dom expected then return none
  if expWhnf.isAppOfArity ``And 2 then
    let (lhs, rhs) := (expWhnf.appFn!.appArg!, expWhnf.appArg!)
    if ← isDefEq dom rhs then
      let _ ← assumeOneProp item rhs canBeCase; let _ ← assumeOneProp item lhs canBeCase
    else
      let _ ← assumeOneProp item lhs canBeCase; let _ ← assumeOneProp item rhs canBeCase
    return none
  if ← checkExisting then return none
  if ← supposeOpposite? g expected then return none
  if ← restatesInductionHypothesis item expected then return none
  if !expected.hasSorry && !dom.hasSorry then
    throwErrorAt item "it is not given that {← inWords expected}. What can be supposed here is that {← inWords dom}"
  return none

end Distill.English
