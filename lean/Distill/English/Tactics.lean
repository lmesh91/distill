import Lean
import Distill.Core.Registry
import Distill.English.Syntax
import Distill.English.PropElab
import Distill.English.Automation
import Distill.English.Construct
import Distill.English.Suggest

/-!
# Distill English Step Elaboration

Elaborates framed Distill proof steps (`dtSentence`, `dtRemark`, `dtUnparseableLine`) and
`distillByTactic` directly inside Lean's `TacticM`, covering only the supported set:
introductions, justified claims, applying a theorem or local hypothesis, intermediate claims
and indented sections, extensionality/splitting, gaps, and remarks.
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

/-! ## 1. Context & Goal Tracking Helpers -/

private def withCleanLCtx (k : MetaM α) : MetaM α := do
  let mut lctx ← getLCtx
  let mut used : Std.HashSet String := {}
  for d in lctx.decls.toList.reverse.filterMap id do
    if !d.isImplementationDetail then
      let raw := d.userName.toString
      if d.userName.hasMacroScopes || raw.contains '✝' || used.contains raw then
        let b := (d.userName.eraseMacroScopes.toString.replace "✝" "").trimAscii.toString
        let b := if b.isEmpty then "x" else b
        let mut cand := b; let mut i := 1
        while used.contains cand do cand := s!"{b}{i}"; i := i + 1
        used := used.insert cand; lctx := lctx.setUserName d.fvarId (Name.mkSimple cand)
      else used := used.insert raw
  withLCtx lctx (← getLocalInstances) k

def syncGoalTrackingDecl : TacticM Bool := do
  let curDecl? ← Term.getDeclName?
  let st ← getGoalTracking
  let mctx ← getMCtx
  let rootValid := st.rootGoal?.map (fun g => (mctx.findDecl? g).isSome) |>.getD false
  let lastValid := st.lastClosedGoal?.map (fun g => (mctx.findDecl? g).isSome) |>.getD true
  if curDecl? != st.declName? || !rootValid || !lastValid then
    setGoalTracking { declName? := curDecl?, rootGoal? := (← getGoals).head? }
    return true
  return false

def recordLocalLemma (fv : FVarId) : TacticM Unit := do
  let _ ← syncGoalTrackingDecl
  modifyGoalTracking fun st =>
    if st.localLemmas.contains fv then st else { st with localLemmas := st.localLemmas.push fv }

def recordSplitSubgoals (sgs : List MVarId) : TacticM Unit := do
  let _ ← syncGoalTrackingDecl
  let mut arr := (← getGoalTracking).pendingSubgoals
  for sg in sgs do arr := arr.push (sg, ← sg.withContext (instantiateMVars (← sg.getType)))
  modifyGoalTracking fun st => { st with pendingSubgoals := arr }

def recordGoalClosed (g : MVarId) : TacticM Unit := do
  let _ ← syncGoalTrackingDecl
  let st ← getGoalTracking
  let mut stillPending : Array (MVarId × Expr) := #[]
  let mut closed := st.closedSubgoalTypes
  for (sg, ty) in st.pendingSubgoals do
    if ← sg.isAssigned then closed := closed.push (sg, ty)
    else stillPending := stillPending.push (sg, ty)
  setGoalTracking {
    st with
    lastClosedGoal? := some g
    pendingSubgoals := stillPending
    closedSubgoalTypes := closed
  }

private def matchesClosedSubgoal (claimType : Expr) : TacticM Bool := do
  let _ ← syncGoalTrackingDecl
  let mctx ← getMCtx
  for (sg, ty) in (← getGoalTracking).closedSubgoalTypes.reverse do
    if (mctx.findDecl? sg).isSome && (← sg.isAssigned) then
      if (← try isDefEq claimType ty catch _ => pure false) then return true
  return false

/-- Whether `propStx` says what a goal said before its objects were introduced, and that goal is proved. -/
private def restatesGeneralGoal (propStx : Syntax) : TacticM Bool := do
  for g in (← getGoalTracking).generalGoals.reverse do
    if ((← getMCtx).findDecl? g).isNone then continue
    let pf ← instantiateMVars (.mvar g)
    if pf.hasExprMVar || pf.hasSorry then continue
    let isIt ← g.withContext <| withoutModifyingState do
      try
        let claim ← Term.withoutErrToSorry <|
          Tactic.elabTermEnsuringType (← distillPropToTerm propStx) (mkSort Level.zero)
        -- "x ∈ A implies x ∈ C" is what `A ⊆ C` means.
        isDefEq (← instantiateMVars claim) (← g.getType)
      catch _ => return false
    if isIt then return true
  return false

def resolveReasonOpt (reasonOpt : Syntax) : TacticM ResolvedReason := do
  if reasonOpt.isNone then return .none
  let r := reasonOpt[0]
  if r.isOfKind ``drBy then resolveReasonPhrase r (phraseNodeToString r[3]) (!r[2].isNone)
  else return .none

/-! ## 2. Readable Hypothesis Naming & Leading Binder/Arrow Helpers -/

def mkFreshHypName (base : String := "h") (avoid : Array Name := #[]) : MetaM Name := do
  let lctx ← getLCtx
  let isTaken (nm : Name) : Bool := lctx.usesUserName nm || avoid.contains nm
  if base != "h" && !isTaken (Name.mkSimple base) then return Name.mkSimple base
  let isTakenAt (i : Nat) : Bool := isTaken (Name.mkSimple s!"{base}{i}")
  -- A long proof has `h1`, `h2`, ... up to its length, so search for where the numbers stop.
  let mut low := if base == "h" then 1 else 2
  if !isTakenAt low then return Name.mkSimple s!"{base}{low}"
  let mut step := 1
  while isTakenAt (low + step) do
    low := low + step
    step := step * 2
  let mut high := low + step
  while low + 1 < high do
    let mid := (low + high) / 2
    if isTakenAt mid then low := mid else high := mid
  return Name.mkSimple s!"{base}{high}"

private partial def shortTag? (e : Expr) : MetaM (Option String) := do
  match e.consumeMData with
  | .fvar fv =>
    if let some ld := (← getLCtx).find? fv then
      let raw := ld.userName.eraseMacroScopes.toString
      if !raw.isEmpty && raw.length <= 3 && raw.toList.all Char.isAlphanum then return some raw
    return none
  | .const c _ =>
    let raw := c.eraseMacroScopes.toString
    if !raw.isEmpty && raw.length <= 2 && raw.toList.all Char.isAlphanum then return some raw
    return none
  | .app .. =>
    if let .const c _ := e.getAppFn.consumeMData then
      let args := e.getAppArgs
      if (c == ``Inter.inter || c == ``Union.union) && args.size >= 4 then
        if let (some a, some b) := (← shortTag? args[2]!, ← shortTag? args[3]!) then
          if (a ++ b).length <= 4 then return some (a ++ b)
    return none
  | _ => return none

/-- Derive a readable hypothesis name from a proposition (e.g. `C ⊆ A` -> `hCA`, `x ∈ A` -> `hxA`),
avoiding collisions with local declarations and `avoid`. -/
def mkPropHypName (prop : Expr) (fallback : String := "h")
    (avoid : Array Name := #[]) : MetaM Name := do
  let p := (← instantiateMVars prop).consumeMData
  let derived? : Option String ←
    if let .const c _ := p.getAppFn.consumeMData then
      let args := p.getAppArgs
      if c == ``Membership.mem && args.size >= 5 then
        match ← shortTag? args[4]!, ← shortTag? args[3]! with
        | some xT, some sT => pure (some s!"h{xT}{sT}")
        | some xT, none => pure (some s!"h{xT}")
        | _, _ => pure none
      else if c == ``HasSubset.Subset && args.size >= 4 then
        match ← shortTag? args[2]!, ← shortTag? args[3]! with
        | some aT, some bT => pure (some s!"h{aT}{bT}")
        | _, _ => pure none
      else if c == ``Eq && args.size >= 3 then
        match ← shortTag? args[1]!, ← shortTag? args[2]! with
        | some aT, some bT => pure (some s!"h{aT}{bT}")
        | _, _ => pure none
      else if (c == ``And || c == ``Or) && args.size >= 2 then
        match ← shortTag? args[0]!, ← shortTag? args[1]! with
        | some pT, some qT => pure (some s!"h{pT}{qT}")
        | _, _ => pure none
      else pure none
    else pure none
  mkFreshHypName (derived?.getD fallback) avoid

private def membershipElemType? (ty : Expr) : MetaM (Option Expr) := do
  try
    let u ← mkFreshLevelMVar
    let elemM ← mkFreshExprMVar (some (mkSort (.succ u)))
    let _ ← synthInstance (← mkAppM ``Membership #[elemM, ty])
    let elemTy ← instantiateMVars elemM
    return if elemTy.hasExprMVar then none else some elemTy
  catch _ => return none

partial def introLeadingAmbientBinders : TacticM Unit := do
  if (← getGoals).isEmpty then return ()
  let g ← getMainGoal
  let name? ← g.withContext do
    -- Only what the goal itself says "for all" about: `A ⊆ B` unfolds to a `∀` too.
    let tw ← whnfR (← g.getType)
    if tw.isForall && !tw.isArrow then
      let dom ← whnf tw.bindingDomain!
      let isAmbient := dom.isSort || (← membershipElemType? dom).isSome ||
        (dom.isForall && (dom.bindingBody!.isProp || dom.bindingBody!.isSort))
      pure (if isAmbient then some tw.bindingName! else none)
    else pure none
  if let some nm := name? then
    let (_, g') ← g.intro nm
    replaceMainGoal [g']
    recordMove `intro [("names", toString nm)] .above
    introLeadingAmbientBinders

private partial def introLeadingPropArrows : TacticM Unit := do
  if (← getGoals).isEmpty then return ()
  let g ← getMainGoal
  let dom? ← g.withContext do
    let tw ← whnf (← g.getType)
    if tw.isArrow then
      if !(← whnf tw.bindingBody!.consumeMData).isConstOf ``False then
        if ← isProp tw.bindingDomain! then pure (some tw.bindingDomain!) else pure none
      else pure none
    else pure none
  if let some dom := dom? then
    let hName ← g.withContext (mkPropHypName dom "h")
    let (_, g') ← g.intro hName
    replaceMainGoal [g']
    recordMove `intro [("names", toString hName)] .above
    introLeadingPropArrows

def introLeadingBindersAndArrows : TacticM Unit := do
  introLeadingAmbientBinders; introLeadingPropArrows

/-! ## 3. Extensionality & Splitting -/

private def applyRegisteredExt (g : MVarId) : TacticM (Option (List MVarId)) := do
  let lemmas ← g.withContext do extLemmasFor (← whnf (← g.getType))
  for extName in lemmas do
    let s ← saveState
    try
      let subgoals ← g.apply (← mkConstWithFreshMVarLevels extName)
      recordSplitSubgoals subgoals
      recordMove `extensionality [("lemma", toString extName)]
      recordImplicitDetail .split "We apply extensionality." s!"apply {extName}"
      return some subgoals
    catch _ => restoreState s
  return none

private def unfoldEqViaExt (g : MVarId) (targetWhnf : Expr) : TacticM (MVarId × Expr) := do
  if targetWhnf.isAppOfArity ``Eq 3 then
    if let some subgoals ← applyRegisteredExt g then
      replaceMainGoal subgoals
      let g0 ← getMainGoal
      return (g0, ← g0.withContext (whnf (← g0.getType)))
  return (g, targetWhnf)

def splitGoalExtOrIff : TacticM Unit := do
  introLeadingBindersAndArrows
  withMainContext do
    let g ← getMainGoal
    -- "Therefore A = B" can come after both parts.
    modifyGoalTracking fun gt => { gt with generalGoals := gt.generalGoals.push g }
    let tgtWhnf ← whnf (← g.getType)
    if tgtWhnf.isAppOfArity ``Eq 3 then
      match ← applyRegisteredExt g with
      | some subgoals => replaceMainGoal subgoals
      | none => throwError "no registered extensionality lemma applies to '{← ppExpr tgtWhnf}'"
    else if tgtWhnf.isAppOfArity ``Iff 2 then
      let subgoals ← g.apply (← mkConstWithFreshMVarLevels ``Iff.intro)
      recordMove `split
      recordImplicitDetail .split "Split biconditional into two directions." "constructor"
      replaceMainGoal subgoals
    else
      throwError "cannot split goal '{← ppExpr tgtWhnf}' into mutual inclusions or directions"

/-! ## 4. Introductions (`Let x ∈ A`, `Suppose P`) -/

def introMemCore (xId : Ident) (setTerm : TSyntax `term) : TacticM Unit := do
  introLeadingBindersAndArrows
  withMainContext do
    let g ← getMainGoal
    let target ← g.getType
    modifyGoalTracking fun gt => { gt with generalGoals := gt.generalGoals.push g }
    let (g, targetWhnf) ← unfoldEqViaExt g (← whnf target)
    if !targetWhnf.isForall then
      let tgtPp ← ppExpr target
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
            "Split biconditional (↔) into forward and reverse implications." "constructor"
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

private def formatContextAssumptions : MetaM String := withCleanLCtx do
  let mut ps : Array String := #[]
  for d in (← getLCtx).decls.toList.filterMap id do
    if !d.isImplementationDetail && (← isProp d.type) then
      let s ← ppExprOneLine d.type
      if !ps.contains s then ps := ps.push s
  return String.intercalate ", " ps.toList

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

/-- "Suppose that P" when `P` is not what the goal assumes, but the opposite of what it says. Then
the author argues by contradiction, or by contraposition when the goal is an implication. -/
private def supposeOpposite? (g : MVarId) (fact : Expr) : TacticM Bool := g.withContext do
  let target ← instantiateMVars (← g.getType)
  if fact.hasSorry || target.hasSorry then return false
  if target.isArrow then
    if ← isDefEq fact (← opposite target.bindingBody!) then
      let h ← mkPropHypName fact
      let (_, rest) ← (← contrapose g target.bindingDomain! target.bindingBody!).intro h
      recordLeanTactic s!"intro {h}"
      replaceMainGoal [rest]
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
  let same := mkIff opposite fact
  let saved ← saveState
  try
    let pf ← mkFreshExprSyntheticOpaqueMVar same
    let goals ← getGoals
    setGoals [pf.mvarId!]
    withEnableInfoTree false <| withoutRecover <| evalTactic (← `(tactic| (constructor <;> intro h <;> omega)))
    setGoals goals
    let g ← supposeContrary g opposite
    g.withContext do
      let some h := (← getLCtx).lastDecl | throwError "nothing was supposed"
      let name ← mkPropHypName fact
      let (_, g) ← (← g.assert name fact (← mkAppM ``Iff.mp #[← instantiateMVars pf, h.toExpr])).intro1P
      replaceMainGoal [g]
      recordLeanTactic s!"have {name} : {← ppExprOneLine fact} := by omega"
    return true
  catch _ =>
    undo saved
    return false

/-- Go on with another goal. Those before it are left for later. -/
def goToGoal (i : Nat) : TacticM Unit := do
  if i == 0 then return
  setGoals ((← getGoals).rotateLeft i)
  recordLeanTactic (if i == 1 then "rotate_left" else s!"rotate_left {i}")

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
    let lean := match found.recordedLean with | .inl term => term | .inr tac => s!"by {tac}"
    g.withContext do
      let some d := (← getLCtx).lastDecl | return
      recordLeanTactic s!"have {d.userName} : {← ppExprOneLine fact} := {lean}"
    return true
  catch _ =>
    undo saved
    Core.setMessageLog messages
    return false

private partial def assumeOneProp (item : Syntax) (expected : Expr) :
    TacticM (Option FVarId) := withMainContext do
  -- "Suppose x ∈ ℤ" for an integer `x` has been checked already.
  if expected.isConstOf ``True then return none
  if ← supposeOneSide? expected then return ← assumeOneProp item expected
  let g ← getMainGoal
  let tWhnf ← whnf (← g.getType)
  let expWhnf ← whnf expected
  let checkExisting : TacticM Bool := do
    if let some fv ← findContextHypId? expected then
      let key := (fv, ← ppExprOneLine expected)
      if (← getGoalTracking).restatedFVars.contains key then
        logWarningAt item m!"assumption '{← ppExpr expected}' was already introduced"
      else modifyGoalTracking fun gt => { gt with restatedFVars := gt.restatedFVars.insert key }
      return true
    return false
  if !tWhnf.isArrow then
    if ← supposeEquivalent? expected then return none
    if expWhnf.isAppOfArity ``And 2 then
      let _ ← assumeOneProp item expWhnf.appFn!.appArg!
      let _ ← assumeOneProp item expWhnf.appArg!
      return none
    if ← checkExisting then return none
    if ← supposeOpposite? g expected then return none
    let avail ← formatContextAssumptions
    let expPp ← ppExpr expected
    if avail.isEmpty then
      throwErrorAt item (
        m!"no matching assumption '{expPp}' in context " ++
        m!"(no assumptions are currently in context)"
      )
    else
      throwErrorAt item (
        m!"no matching assumption '{expPp}' in context (available assumptions: {avail})"
      )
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
      let _ ← assumeOneProp item rhs; let _ ← assumeOneProp item lhs
    else
      let _ ← assumeOneProp item lhs; let _ ← assumeOneProp item rhs
    return none
  if ← checkExisting then return none
  if ← supposeOpposite? g expected then return none
  if !expected.hasSorry && !dom.hasSorry then
    throwErrorAt item "expected assumption '{← ppExpr dom}', but proof wrote '{← ppExpr expected}'"
  return none

/-! ## 5. Forward Claims & Post-Close Verification -/

/-- Tactics to go after `by`, in parentheses if there are several. -/
def tacticBlock (tactics : String) : String :=
  if tactics.contains ';' && !tactics.startsWith "(" then s!"({tactics})" else tactics

/-- If the parts of `claim` are the next goals, each of these with its proof from `pf`, a proof of `claim`,
and how Lean writes the part: "P and Q" after "It suffices to show that P and Q". -/
private partial def closesNextGoals? (claim pf : Expr) : TacticM (Option (Array (MVarId × Expr × String))) := do
  let some (found, _) ← go claim pf "" (← getGoals) | return none
  return if found.size > 1 then some found else none
where
  go (claim pf : Expr) (part : String) : List MVarId →
      TacticM (Option (Array (MVarId × Expr × String) × List MVarId))
    | [] => return none
    | goals@(g :: rest) => do
      let isThis ← g.withContext do
        let lctx ← getLCtx
        return (exprFVarIds pf).toList.all lctx.contains && (← withReducible (isDefEq (← g.getType) claim))
      if isThis then return some (#[(g, pf, part)], rest)
      let some (left, right) := claim.and? | return none
      let some (found, goals) ← go left (← mkAppM ``And.left #[pf]) (part ++ ".1") goals | return none
      let some (more, goals) ← go right (← mkAppM ``And.right #[pf]) (part ++ ".2") goals | return none
      return some (found ++ more, goals)

/-- After "Take n = 2", the part `2 = 2` of the goal is not left to show, but the sentence can still say
all of it. If the goal is a part of `claim` and the other parts are such equalities, this is how Lean
writes that part of a proof of `claim`. -/
private partial def goalWithinClaim? (claim goal : Expr) : MetaM (Option String) := do
  let some (left, right) := (← instantiateMVars claim).and? | return none
  for (part, other, path) in [(left, right, ".1"), (right, left, ".2")] do
    if !(← holdsByItself other) then continue
    if ← withReducible (isDefEq part goal) then return some path
    if let some more ← goalWithinClaim? part goal then return some (path ++ more)
  return none
where
  holdsByItself (e : Expr) : MetaM Bool := do
    if let some (p, q) := e.and? then return (← holdsByItself p) && (← holdsByItself q)
    let some (_, a, b) := e.eq? | return false
    withReducible (isDefEq a b)

partial def applyOrAssertClaim (claimType : Expr) (res : JustificationResult) : TacticM Unit := do
  let g ← getMainGoal
  if ← isDefEq claimType (← g.getType) then
    g.assign res.pf
    replaceMainGoal []
    recordGoalClosed g
    match res.recordedLean with
    | .inl t => recordMove `exact [("proof", t)]
    | .inr tac => recordLeanTactic tac
  else if let some path ← goalWithinClaim? claimType (← g.getType) then
    let part ← (path.splitOn ".").foldlM (init := res.pf) fun pf side => match side with
      | "1" => mkAppM ``And.left #[pf]
      | "2" => mkAppM ``And.right #[pf]
      | _ => return pf
    let said ← ppExprOneLine claimType
    let found := match res.recordedLean with
      | .inl t => s!"({t} : {said})"
      | .inr tac => s!"(by {tacticBlock tac} : {said})"
    applyOrAssertClaim (← g.getType) { res with pf := part, recordedLean := .inl (found ++ path) }
  else if let some closed ← closesNextGoals? claimType res.pf then
    let said ← ppExprOneLine claimType
    let found := match res.recordedLean with
      | .inl t => s!"({t} : {said})"
      | .inr tac => s!"(by {tacticBlock tac} : {said})"
    let goals ← getGoals
    for (g, pf, part) in closed do
      g.assign pf
      recordLeanTactic s!"exact {found}{part}"
    setGoals (goals.drop closed.size)
    closed.forM (recordGoalClosed ·.1)
  else
    let hypName ← mkPropHypName claimType
    let tyStr ← ppExprOneLine claimType
    let g1 ← g.assert hypName claimType res.pf
    let (h, g2) ← g1.intro1P
    replaceMainGoal [g2]
    modifyGoalTracking fun gt => { gt with lastClaim? := some h }
    let found := match res.recordedLean with | .inl t => t | .inr tac => s!"by {tacticBlock tac}"
    recordMove `claim [("name", toString hypName), ("type", tyStr), ("proof", found)]

private def verifyPostCloseRestatement (propStx : Syntax) (reason : ResolvedReason) :
    TacticM Unit := do
  let term ← distillPropToTerm propStx
  let claimType ← instantiateMVars (← Tactic.elabTermEnsuringType term (mkSort Level.zero))
  let mvar ← mkFreshExprSyntheticOpaqueMVar claimType
  let savedGoals ← getGoals
  setGoals [mvar.mvarId!]
  try
    let _ ← proveClaimWithAudit claimType #[] reason
    setGoals savedGoals
  catch _ =>
    setGoals [mvar.mvarId!]
    try
      let closeOne (g0 : MVarId) : TacticM Unit := do
        let g0 ← dsimpGoalWithRegistry g0
        let t0 ← g0.withContext (whnf (← g0.getType))
        let mut gU ← g0.replaceTargetDefEq t0
        if t0.isForall then
          let (_, g1) ← gU.intro1
          let t1 ← g1.withContext (whnf (← g1.getType))
          if t1.isArrow then gU := (← g1.intro1).2 else gU := g1
        setGoals [gU]
        evalTactic (← `(tactic|
          first | assumption | rfl
                | (left; assumption) | (right; assumption)
                | (constructor <;> assumption)))
      let cur ← getMainGoal
      if (← cur.withContext (whnf (← cur.getType))).isAppOfArity ``Eq 3 then
        match ← applyRegisteredExt cur with
        | some sgs => for sg in sgs do closeOne sg; setGoals []
        | none => closeOne cur
      else closeOne cur
      let pf ← instantiateMVars mvar
      if pf.hasExprMVar || pf.hasSorry then throwError "unverified"
      setGoals savedGoals
    catch _ =>
      setGoals savedGoals
      throwErrorAt propStx "post-close conclusion '{← ppExpr claimType}' could not be verified"

/-- Whether `claim` says what the goal said before its objects and assumptions were introduced. -/
private def isGeneralGoal (claim : Expr) : TacticM Bool := do
  let goals ← getGoals
  let [current] := goals | return false
  for g in (← getGoalTracking).generalGoals do
    if g == current || ((← getMCtx).findDecl? g).isNone || !(← g.isAssigned) then continue
    unless (← getMVars (← instantiateMVars (.mvar g))).contains current do continue
    let said ← instantiateMVars (← g.getType)
    if (collectFVars {} said).fvarIds.all (← getLCtx).contains then
      if ← withReducible (isDefEq claim said) then return true
  return false

partial def elabForwardStep (factStxs : Array Syntax) (propStx : Syntax)
    (reason : ResolvedReason) (allowPostClose : Bool := false) : TacticM Unit := do
  let tryVerifyInLastClosed : TacticM Bool := do
    if !allowPostClose then return false
    let some closedG ← (return (← getGoalTracking).lastClosedGoal?) | return false
    let savedCoreMsgs := (← getThe Core.State).messages
    let ok ← closedG.withContext do
      try
        let term ← distillPropToTerm propStx
        let claim ← instantiateMVars (← Tactic.elabTermEnsuringType term (mkSort Level.zero))
        if ← isDefEq claim (← closedG.getType) then return true
        let m ← mkFreshExprSyntheticOpaqueMVar claim
        let savedG ← getGoals; setGoals [m.mvarId!]
        let ok ← try
          replaceMainGoal [← dsimpGoalWithRegistry m.mvarId!]
          evalTactic (← `(tactic|
            first | assumption | rfl | (constructor <;> assumption)))
          pure true
        catch _ => pure false
        setGoals savedG; return ok
      catch _ => return false
    modifyThe Core.State fun st => { st with messages := savedCoreMsgs }
    return ok
  if (← getGoals).isEmpty then
    if allowPostClose && factStxs.isEmpty then
      if ← tryVerifyInLastClosed then
        logWarningAt propStx "This step restates an already-closed goal and has no effect."
        return ()
      if ← restatesGeneralGoal propStx then return ()
      let parts := extractFactList propStx
      if parts.size > 1 then
        for part in parts do elabForwardStep #[] part reason allowPostClose
        return ()
      verifyPostCloseRestatement propStx reason
      return ()
    else throwError "no goals to be solved"
  introLeadingAmbientBinders
  if !factStxs.isEmpty then introLeadingPropArrows
  withMainContext do
    let savedMsgs := (← getThe Core.State).messages
    let (resolvedFacts, claimType) ←
      try
        let rf ← (← chooseFacts factStxs).mapM resolveCitedFact
        let ct ← elabDistillProp propStx
        let curMsgs := (← getThe Core.State).messages
        if curMsgs.toList.length > savedMsgs.toList.length &&
           curMsgs.hasErrors && factStxs.isEmpty then
          if ← tryVerifyInLastClosed then
            modifyThe Core.State fun st => { st with messages := savedMsgs }
            return ()
        pure (rf, ct)
      catch e =>
        if factStxs.isEmpty then
          if ← tryVerifyInLastClosed then
            modifyThe Core.State fun st => { st with messages := savedMsgs }
            return ()
        throw e
    if allowPostClose && factStxs.isEmpty && (← matchesClosedSubgoal claimType) then return ()
    -- "So f is surjective", when `∃ x, f x = z` for any `z` is what is left of that.
    if ← isGeneralGoal claimType then
      let goal ← instantiateMVars (← getMainTarget)
      return ← applyOrAssertClaim goal (← proveClaimWithAudit goal resolvedFacts .none)
    let saved ← saveState
    let res ← try proveClaimWithAudit claimType resolvedFacts reason catch e =>
      -- "Hence A = B", when both inclusions are shown and another part of the proof is left.
      undo saved
      if allowPostClose && factStxs.isEmpty then if ← restatesGeneralGoal propStx then return ()
      throw e
    applyOrAssertClaim claimType res

/-! ### Cases of a disjunction -/

/-- Eliminate `h : tree.ty` in `g`, returning one goal per leaf with its hypothesis name.
Intermediate disjunction hypotheses are cleared so the context matches the recorded `rcases`. -/
private partial def elimDisjunction (g : MVarId) (h : Expr) (tree : ConnTree)
    (used : Array Name := #[]) : MetaM (Array (MVarId × Name)) := do
  let .node _ l r := tree | return #[(g, (← g.withContext h.fvarId!.getUserName))]
  let goalTy ← g.getType
  let mkBranch (side : ConnTree) (used : Array Name) : MetaM (Expr × Name) := g.withContext do
    let name ← mkPropHypName side.ty "h" used
    return (← mkFreshExprSyntheticOpaqueMVar (mkForall name .default side.ty goalTy), name)
  let intoLeaves (m : Expr) (side : ConnTree) (used : Array Name) := do
    let (fv, g') ← m.mvarId!.intro1P
    let out ← elimDisjunction g' (mkFVar fv) side used
    if side matches .leaf _ then return out
    out.mapM fun (g'', name) => return (← g''.tryClear fv, name)
  let (mLeft, _) ← mkBranch l used
  let outL ← intoLeaves mLeft l used
  let used := used ++ outL.map (·.2)
  let (mRight, _) ← mkBranch r used
  let outR ← intoLeaves mRight r used
  g.assign (mkAppN (mkConst ``Or.elim) #[l.ty, r.ty, goalTy, h, mLeft, mRight])
  return outL ++ outR

/-- Split the goal into the cases of `h : tree.ty`. -/
def splitDisjunction (h : Expr) (name : Name) (tree : ConnTree) (place : TacticPlace) : TacticM Unit := do
  let rest := (← getGoals).tail
  let branches ← elimDisjunction (← getMainGoal) h tree
  modifyGoalTracking fun st =>
    { st with caseBranchGoals := branches.foldl (·.insert ·.1) st.caseBranchGoals }
  setGoals ((branches.map (·.1)).toList ++ rest)
  let pattern := tree.pattern " | " "(" ")" (branches.map (·.2))
  recordMove `cases [("fact", toString name), ("pattern", pattern)] place

/-- If a fact says that `claim` or something else holds, split the goal into these cases. -/
def openCases (claim : Expr) : TacticM Bool := withMainContext do
  for d in (← getLCtx).decls.toArray.reverse.filterMap id do
    if d.isImplementationDetail then continue
    let tree := ConnTree.ofVisible ``Or (← instantiateMVars d.type)
    if tree matches .leaf _ then continue
    if ← tree.leaves.anyM fun leaf => withReducible (isDefEq leaf claim) then
      let count := tree.leaves.size
      if let some said := (← getGoalTracking).caseCount? then
        if said != count then throwError "there are {caseCountWord count} cases, not {caseCountWord said}"
      modifyGoalTracking fun gt => { gt with caseCount? := none }
      splitDisjunction d.toExpr d.userName tree .above
      return true
  return false

/-! ### Names for objects -/

/-- `x = 3` for a goal `∃ x, P x`. `x` is an abbreviation, so what is left can be said about `x` or
about `3`. -/
def takeValue (x value : Syntax) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let target ← whnf (← g.getType)
  -- A value for which `P` fails shows that "for every x, P" is false.
  let refuted? ← match ← negated? (← instantiateMVars (← g.getType)) with
    | some all => do
      let all ← whnfR all
      let .forallE x T body _ := all | pure none
      pure (if ← isProp T then none else some (x, T, body, all))
    | none => pure none
  if refuted?.isNone && !target.isAppOfArity ``Exists 2 then
    throwErrorAt x "the goal {← ppExprOneLine (← g.getType)} does not say that something exists"
  let (bound, type) := match refuted? with
    | some (x, T, _) => (x, T)
    | none => (match target.appArg! with | .lam x .. => x | _ => `x, target.appFn!.appArg!)
  let lctx ← getLCtx
  let name := if x.getId.isAnonymous then lctx.getUnusedName bound.eraseMacroScopes else x.getId.eraseMacroScopes
  let v ← instantiateMVars (← Tactic.elabTermEnsuringType value type)
  let lean ← ppExprOneLine v
  let isSame ← if v.isFVar then pure ((← v.fvarId!.getUserName) == name) else pure false
  let (v, g) ← if !isSame then
      let (fvar, g) ← (← g.define name type v).intro1P
      recordLeanTactic s!"let {name} : {← ppExprOneLine type} := {lean}"
      pure (mkFVar fvar, g)
    else pure (v, g)
  if let some (_, _, body, all) := refuted? then
    return ← g.withContext do
      let claim := mkNot (body.instantiate1 v)
      let rest ← mkFreshExprSyntheticOpaqueMVar claim
      g.assign (.lam `all all (mkApp rest (mkApp (.bvar 0) v)) .default)
      replaceMainGoal [rest.mvarId!]
      let h ← mkFreshHypName
      recordLeanTactic s!"suffices {h} : {← ppExprOneLine claim} from fun all => {h} (all {name})"
  g.withContext do
    let rest ← mkFreshExprSyntheticOpaqueMVar (mkApp target.appArg! v).headBeta
    g.assign (mkApp4 (mkConst ``Exists.intro target.getAppFn.constLevels!) type target.appArg! v rest)
    replaceMainGoal [rest.mvarId!]
  recordLeanTactic s!"refine ⟨{name}, ?_⟩"

/-- What a counterexample to "if P, then Q" has to do is to satisfy `P` and not `Q`. Returns whether the
goal is about a counterexample. -/
def openCounterexample : TacticM Bool := withMainContext do
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  if (← whnfR target).isAppOf ``Exists then return false
  let some failing ← negated? target | return false
  let mut premises := #[]
  let mut rest := failing
  repeat
    let some (p, q) := rest.consumeMData.arrow? | break
    unless ← isProp p do break
    premises := premises.push p
    rest := q
  let mut claim := target
  if !premises.isEmpty then
    claim := premises.foldr mkAnd (mkNot rest)
    let new ← mkFreshExprSyntheticOpaqueMVar claim
    -- `h.2.2 (all h.1 h.2.1)`
    let mut part : Expr := new
    let mut path := "h"
    let mut used : Expr := .bvar 0
    let mut lean := "all"
    for _ in premises do
      used := mkApp used (← mkAppM ``And.left #[part])
      lean := s!"{lean} {path}.1"
      part ← mkAppM ``And.right #[part]
      path := path ++ ".2"
    g.assign (.lam `all failing (mkApp part used) .default)
    replaceMainGoal [new.mvarId!]
    recordLeanTactic s!"suffices h : {← ppExprOneLine claim} from fun all => {path} ({lean})"
  modifyGoalTracking fun gt => { gt with owed := gt.owed.push claim }
  return true

/-- After "Take n = 2", a part `n = 2` of what is left holds because of what `n` is. -/
partial def dropKnownParts : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let some (p, q) := (← instantiateMVars (← g.getType)).and? | return
  let isKnown (e : Expr) : MetaM Bool := do
    let some (_, a, b) := (← zetaDeltaFVars e (← localValues e)).eq? | return false
    return a == b
  let (isLeft, isRight) := (← isKnown p, ← isKnown q)
  unless isLeft || isRight do return
  let rfl_ (e : Expr) : MetaM Expr := do
    let some (_, a, _) := e.eq? | unreachable!
    mkExpectedTypeHint (← mkEqRefl a) e
  let rest ← mkFreshExprSyntheticOpaqueMVar (if isLeft then q else p)
  if isLeft && isRight then
    g.assign (← mkAppM ``And.intro #[← rfl_ p, ← rfl_ q])
    replaceMainGoal []
    recordGoalClosed g
    return ← recordLeanTactic "exact ⟨rfl, rfl⟩"
  g.assign (← if isLeft then mkAppM ``And.intro #[← rfl_ p, rest] else mkAppM ``And.intro #[rest, ← rfl_ q])
  replaceMainGoal [rest.mvarId!]
  recordLeanTactic (if isLeft then "refine ⟨rfl, ?_⟩" else "refine ⟨?_, rfl⟩")
  dropKnownParts
where
  localValues (e : Expr) : MetaM (Array FVarId) :=
    (collectFVars {} e).fvarIds.filterM fun x => return (← x.getDecl).isLet

/-- "Let c = a + b" gives `a + b` a name. If the goal says that there is something, that is its value. -/
def defineObjects (objects values : Array Syntax) : TacticM Unit := do
  let isCounterexample ← isRefutation
  for (x, value) in objects.zip values do defineObject x value
  if isCounterexample && !(← isRefutation) then discard openCounterexample
where
  /-- The goal says that not everything has some property. -/
  isRefutation : TacticM Bool := withMainContext do
    let some all ← negated? (← instantiateMVars (← getMainTarget)) | return false
    let .forallE _ T _ _ ← whnfR all | return false
    return !(← isProp T)
  defineObject (x value : Syntax) : TacticM Unit := withMainContext do
    if ← isRefutation then return ← takeValue x value
    if (← whnfR (← getMainTarget)).isAppOfArity ``Exists 2 then
      takeValue x value
      return ← dropKnownParts
    let name := x.getId.eraseMacroScopes
    if (← getLCtx).usesUserName name then throwErrorAt x "'{name}' is the name of something else already"
    let (value, type?) := match value with
      | `($v ∈ $T) => (v.raw, some T.raw)
      | _ => (value, none)
    let v ← Term.withoutErrToSorry <| Term.withSynthesize do
      let type? ← type?.mapM fun T => Term.elabType T
      Term.elabTermEnsuringType value type?
    let v := (← instantiateMVars v).consumeMData
    let type ← inferType v
    let h ← mkFreshHypName s!"h{name}"
    let statement ← withLocalDeclD name type fun x => do
      mkAppM ``Exists #[← mkLambdaFVars #[x] (← mkEq x v)]
    let pf ← mkAppOptM ``Exists.intro #[none, statement.appArg!, v, ← mkEqRefl v]
    let (fvar, g) ← (← (← getMainGoal).assert h statement pf).intro1P
    let goals ← g.cases fvar #[{ explicit := true, varNames := [name, h] }]
    replaceMainGoal (goals.toList.map (·.mvarId))
    recordLeanTactic s!"obtain ⟨{name}, {h}⟩ : {← ppExprOneLine statement} := ⟨_, rfl⟩"

/-- What the facts say, one part of "P and Q" at a time, with proofs and the Lean for them. -/
private partial def factParts : MetaM (Array (Expr × Expr × String)) := do
  let mut parts := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← isProp d.type) then
      parts := parts ++ partsOf (← instantiateMVars d.type) d.toExpr (toString d.userName)
  return parts
where
  partsOf (type pf : Expr) (lean : String) : Array (Expr × Expr × String) :=
    match_expr type with
    | And P Q => partsOf P (mkApp3 (mkConst ``And.left) P Q pf) s!"{lean}.1" ++
        partsOf Q (mkApp3 (mkConst ``And.right) P Q pf) s!"{lean}.2"
    | _ => #[(type, pf, lean)]

/-- Close the main goal if a fact says it already, or if facts say both parts of `A = B` or `P ↔ Q`. The
writer goes on with something else, and does not say again what has been shown. -/
partial def finishKnownGoal : TacticM Unit := do
  let g ← getMainGoal
  let some lean ← known? g | return ()
  replaceMainGoal []
  recordGoalClosed g
  recordLeanTactic lean
where
  fact? (g : MVarId) : TacticM (Option String) := g.withContext do
    let target ← instantiateMVars (← g.getType)
    for d in (← getLCtx).decls.toList.reverse.filterMap id do
      if d.isImplementationDetail then continue
      if ← withReducible (isDefEq d.type target) then
        g.assign d.toExpr
        return some (toString d.userName)
    return none
  /-- "If P, then G" and "if Q, then G" show `G`, when `P ∨ Q` is known. -/
  cases? (g : MVarId) : TacticM (Option String) := g.withContext do
    let target ← instantiateMVars (← g.getType)
    let facts ← (← getLCtx).decls.toArray.filterMap id |>.filterM fun d => do
      return !d.isImplementationDetail && (← isProp d.type)
    let rec fromCases (h : Expr) (lean : String) : ConnTree → TacticM (Option (Expr × String))
      | .leaf P => do
        for d in facts do
          let some (P', Q) := (← instantiateMVars d.type).consumeMData.arrow? | continue
          if (← withReducible (isDefEq P' P)) && (← withReducible (isDefEq Q target)) then
            return some (mkApp d.toExpr h, s!"{d.userName} {lean}")
        return none
      | .node _ l r => do
        let side (part : ConnTree) : TacticM (Option (Expr × String)) :=
          withLocalDeclD `h part.ty fun x => do
            let some (pf, lean) ← fromCases x "h" part | return none
            return some (← mkLambdaFVars #[x] pf, s!"(fun h => {lean})")
        let some (left, leftLean) ← side l | return none
        let some (right, rightLean) ← side r | return none
        return some (mkAppN (mkConst ``Or.elim) #[l.ty, r.ty, target, h, left, right], s!"({lean}).elim {leftLean} {rightLean}")
    -- "If P, then G" and "if not P, then G"
    for d in facts do
      let some (P, Q) := (← instantiateMVars d.type).consumeMData.arrow? | continue
      if (← withReducible (isDefEq Q target)) && (← isProp P) then
        for d' in facts do
          let some (P', Q') := (← instantiateMVars d'.type).consumeMData.arrow? | continue
          if (← withReducible (isDefEq P' (mkNot P))) && (← withReducible (isDefEq Q' target)) then
            g.assign (← mkAppM ``Classical.byCases #[d.toExpr, d'.toExpr])
            return some s!"exact Classical.byCases {d.userName} {d'.userName}"
    for (type, h, name) in ← factParts do
      let tree := ConnTree.ofVisible ``Or type
      if tree matches .leaf _ then continue
      if let some (pf, lean) ← fromCases h name tree then
        g.assign pf
        return some s!"exact {lean}"
    return none
  known? (g : MVarId) : TacticM (Option String) := do
    if let some h ← fact? g then return some s!"exact {h}"
    if let some lean ← cases? g then return some lean
    let target ← g.withContext do whnfR (← instantiateMVars (← g.getType))
    let lemmas ← if target.isAppOfArity ``Iff 2 then pure #[``Iff.intro]
      else if target.isAppOfArity ``Eq 3 then g.withContext (extLemmasFor target) else pure #[]
    for name in lemmas do
      let saved ← saveState
      try
        let parts ← g.apply (← mkConstWithFreshMVarLevels name)
        let proofs ← parts.mapM fact?
        if !proofs.isEmpty && proofs.all (·.isSome) then
          return some s!"exact {name} {" ".intercalate (proofs.map (·.getD ""))}"
      catch _ => pure ()
      restoreState saved
    return none

/-! ## 6. Discourse, Clauses, Local Lemmas & Indented Sections -/

/-- Go on with the parts of the goal, one after another, if it is a statement with several of them. -/
def splitIntoParts : TacticM Bool := do
  let g ← getMainGoal
  let isSplit ← g.withContext do
    let target ← whnfR (← instantiateMVars (← g.getType))
    let some name := target.getAppFn.constName? | return false
    if name == ``Iff || name == ``Eq || name == ``Exists then return false
    return isStructure (← getEnv) name && (← isProp target)
  unless isSplit do return false
  let saved ← saveState
  try
    let parts ← g.constructor
    recordSplitSubgoals parts
    modifyGoalTracking fun gt => { gt with generalGoals := gt.generalGoals.push g }
    replaceMainGoal parts
    recordLeanTactic "constructor"
    return parts.length > 1
  catch _ =>
    undo saved
    return false

/-- Go to the goal that `isIt` is true of. It can be a part of one of the goals. Returns whether there is one. -/
def goToPartWhere (isIt : MVarId → TacticM Bool) : TacticM Bool := do
  let saved ← saveState
  -- `P ∧ Q ∧ R` is taken apart in two steps.
  for _ in [0:4] do
    for g in ← getGoals, i in [0:(← getGoals).length] do
      if ← isIt g then
        goToGoal i
        return true
    let mut isSplit := false
    for _ in ← getGoals do
      if ← splitIntoParts then isSplit := true; break
      if (← getGoals).length > 1 then goToGoal 1
    unless isSplit do break
  undo saved
  return false

/-- "Symmetric: …" goes to the part of the goal that says that something is symmetric. -/
private def goToPart (name : Syntax) : TacticM Unit := do
  let word := name.getId.eraseMacroScopes.toString.decapitalize
  let env ← getEnv
  let adjectives := (word :: adjectivesOf word).flatMap fun a =>
    ((conceptsSaid env (nextWord WordClass.adjective.key a)).filterMap (·.decl?) ++
      (findByPhrase env a).map (·.declName)).toList
  if adjectives.isEmpty then throwErrorAt name "'{word}' is not a property that is known here"
  finishKnownGoal
  -- The word can name a part as it is stated, or what that part says.
  let isPart (g : MVarId) : TacticM Bool := g.withContext do
    let target ← instantiateMVars (← g.getType)
    if target.getAppFn.constName?.any adjectives.contains then return true
    let objects := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail)
    adjectives.anyM fun a => objects.anyM fun x => do
      let some said ← observing? (mkAppM a #[x.toExpr]) | return false
      withoutModifyingState (isDefEq said target)
  unless ← goToPartWhere isPart do
    throwErrorAt name "there is no part left that says that something is {word}"

private partial def elabDiscourse (d : Syntax) : TacticM ResolvedReason := do
  if d.isOfKind ``ddByReason then
    resolveReasonPhrase d[2] (phraseNodeToString d[2]) (!d[1].isNone)
  else if d.isOfKind ``ddByDefinition then resolveReasonPhrase d[0] "definition" false
  else if d.isOfKind ``ddPart then
    goToPart d[0]
    return .none
  else if d.isOfKind ``ddLetting then
    let values := d[1].getSepArgs
    defineObjects (values.map (·[0])) (values.map (·[2]))
    return .none
  else if d.isOfKind ``ddToShow then
    if !(← getGoals).isEmpty then
      let g ← getMainGoal
      let tgtWhnf ← g.withContext (whnf (← g.getType))
      if tgtWhnf.isAppOfArity ``Eq 3 || tgtWhnf.isAppOfArity ``Iff 2 then
        let shouldSplit ← try
          pure !(← g.withContext (isDefEq tgtWhnf (← elabDistillProp d[2])))
        catch _ => pure true
        if shouldSplit then try splitGoalExtOrIff catch _ => pure ()
    return .none
  else if d.isOfKind ``ddInductionCase then
    elabClause d[2]
    return .none
  else if d.isOfKind ``ddCaseHeader then
    let hdr := d[0]
    if hdr.isOfKind ``dchUnique then
      finishKnownGoal
      return .none
    let isDir := hdr.isOfKind ``dchIffDir || hdr.isOfKind ``dchDir || hdr.isOfKind ``dchConverse
    let isSecond := hdr.isOfKind ``dchConverse || (hdr.find? fun
      | .atom _ w => ["other", "reverse", "opposite", "second", "⇐"].contains w.trimAscii.toString
      | _ => false).isSome
    if isDir && !(← getGoals).isEmpty then
      -- "Hence A ⊆ B. Conversely, …": what comes before can be known by now.
      let goals := (← getGoals).length
      if isSecond then finishKnownGoal
      if (← getGoals).length < goals then return .none
      let tgtWhnf ← (← getMainGoal).withContext (whnf (← (← getMainGoal).getType))
      if tgtWhnf.isAppOfArity ``Iff 2 || tgtWhnf.isAppOfArity ``Eq 3 then
        try splitGoalExtOrIff catch _ => pure ()
        if isSecond then finishKnownGoal
    return .none
  else return .none

/-- What the parentheses after a clause add: a reason, more facts, and further clauses. -/
def inspectParens (parens : Array Syntax) (baseReason : ResolvedReason) :
    TacticM (ResolvedReason × Array Syntax × Array Syntax) := do
  let mut effReason := baseReason
  let mut extraFacts : Array Syntax := #[]
  let mut followUps : Array Syntax := #[]
  for p in parens do
    if p.isOfKind ``dparenSince then
      extraFacts := extraFacts ++ extractFactList p[2]
    else if p.isOfKind ``dparenReason || p.isOfKind ``dparenReasonSince then
      if p.isOfKind ``dparenReasonSince then extraFacts := extraFacts ++ extractFactList p[4]
      match ← resolveReasonOpt (Syntax.node .none `null #[p[1]]) with
      | .none => pure () | r => effReason := r
    else if p.isOfKind ``dparenWhich && p.getNumArgs >= 3 then
      let body := p[2]
      if body.getNumArgs >= 3 then
        let last := body[body.getNumArgs - 1]
        if last.isOfKind ``dflFacts then
          extraFacts := extraFacts ++ extractFactList last
      else if body.getNumArgs == 2 && body[1].getNumArgs >= 1 then
        match ← resolveReasonOpt body[1] with | .none => pure () | r => effReason := r
    else if p.isOfKind ``dparenLink then followUps := followUps.push p[3]
    else if p.isOfKind ``dparenClause then followUps := followUps.push p[1]
  return (effReason, extraFacts, followUps)

/-! ### What each move does -/

/-- Whether this only says what type of object something is, as in "since d * e is an integer". Lean knows
that, and it is an error if it is another type. -/
def onlySaysType (claim : Syntax) : TacticM Bool := withMainContext do
  let p := mainReading claim
  unless p.isOfKind dpSays && p[1].isOfKind dvNoun && !hasWord p[1][0] ["not"] do return false
  -- A noun that nobody knows says nothing, and has to be an error.
  if (p[1][1].find? (·.isOfKind dcUnknown)).isSome then return false
  let some d ← observing? (introduced #[mkIdent `x] p[1][1]) | return false
  let some type := d.type? | return false
  unless d.conditions.isEmpty do return false
  for subject in listItems p[0] do
    if subject.isOfKind dsThe then return false
    discard <| Term.withoutErrToSorry <| Tactic.elabTermEnsuringType subject (← Term.withoutErrToSorry <| Tactic.elabTerm type none)
  return true

/-- A claim, with the facts and the reason that the sentence gives for it. -/
def claimWithReason (facts : Array Syntax) (claim : Syntax) (reason : SaidReason)
    (prefixReason : ResolvedReason) : TacticM Unit := do
  let base ← match reason.given? with
    | some given => match ← resolveReasonOpt (mkNullNode #[given]) with
      | .none => pure prefixReason
      | r => pure r
    | none => pure prefixReason
  let (reason, extraFacts, followUps) ← inspectParens reason.notes base
  let facts ← if (← getGoals).isEmpty then pure facts else facts.filterM fun f => return !(← onlySaysType f)
  elabForwardStep (facts ++ extraFacts) claim reason (allowPostClose := true)
  followUps.forM elabClause

/-- In the step of an induction, call the object that the author has not named yet `name`. Returns
whether there is one. -/
def nameInductionObject (name : Name) : TacticM Bool := withMainContext do
  let some h := (← getUnassignedInductionObjects)[0]? | return false
  let old ← h.getUserName
  if old != name then
    let g ← (← getMainGoal).rename h name
    replaceMainGoal [g]
    recordLeanTactic s!"rename {← ppExprOneLine (← h.getType)} => {name}"
  modifyGoalTracking fun gt => { gt with inductionGoals := gt.inductionGoals.map fun (g, isStep, objects) =>
    (g, isStep, objects.filter (· != h)) }
  return true
where
  getUnassignedInductionObjects : TacticM (Array FVarId) := do
    let lctx ← getLCtx
    return (← getGoalTracking).inductionGoals.flatMap (·.2.2) |>.filter lctx.contains

private def introduceObject (xId : Ident) (type? : Option Syntax) : TacticM Unit := do
  if ← nameInductionObject xId.getId then return ()
  withMainContext do
    let g ← getMainGoal
    let goal := g
    let (g, targetWhnf) ← unfoldEqViaExt g (← whnf (← g.getType))
    if !targetWhnf.isForall then
      -- "Let p be an even prime", when `p` is known: what is said of it has to be known too.
      if let some d := (← getLCtx).findFromUserName? xId.getId then
        let isSame ← match type? with
          | some type => isDefEq d.type (← Term.withoutErrToSorry <| Tactic.elabTerm type none)
          | none => pure true
        if isSame && !(← isProp d.type) then return ()
      let tgtPp ← ppExpr targetWhnf
      throwError m!"cannot introduce '{xId.getId}': goal '{tgtPp}' is not universally quantified"
    if let some type := type? then
      let expectedTy ← Term.withoutErrToSorry <| Tactic.elabTerm type none
      if !(← isDefEq targetWhnf.bindingDomain! expectedTy) then
        let domPp ← ppExpr targetWhnf.bindingDomain!
        throwError m!"expected type '{domPp}', got '{← ppExpr expectedTy}'"
    modifyGoalTracking fun gt => { gt with generalGoals := gt.generalGoals.push goal }
    let (_, g') ← g.intro xId.getId
    replaceMainGoal [g']; recordMove `intro [("names", toString xId.getId)]

/-- "Suppose f(a) = f(b)" also introduces `a` and `b`, if the goal is about all objects. The goal says
which is which, so the names are the ones that make its first assumption the same as this one. -/
private def introduceNamesOf (propStx : Syntax) : TacticM Unit := withMainContext do
  let names ← unknownNames propStx
  if names.isEmpty || names.size > 4 then return
  -- "Assume that 3 divides 4 ^ k - 1" names the number in the step of an induction.
  if h : names.size = 1 then if ← nameInductionObject names[0] then return
  let g ← getMainGoal
  modifyGoalTracking fun gt => { gt with generalGoals := gt.generalGoals.push g }
  let (count, isThere) ← forallTelescopeReducing (← g.getType) fun xs _ => do
    let areFacts ← xs.mapM fun x => do isProp (← inferType x)
    let count := areFacts.idxOf true
    return (count, areFacts.contains true)
  unless isThere && count == names.size do return
  -- The names can be in another order than in the goal.
  for order in permutations names.toList do
    let saved ← saveState
    try
      let (_, g') ← g.introN count order
      let fits ← g'.withContext do
        let prop ← Term.withoutErrToSorry <| Term.withSynthesize do
          Term.elabType (← distillPropToTerm propStx (autoGeneralize := false))
        let mut goal ← whnf (← g'.getType)
        if ← isDefEq goal.bindingDomain! prop then return true
        -- "Suppose R x y and R y z", where these are two assumptions
        for part in (ConnTree.ofVisible ``And (← instantiateMVars prop)).leaves do
          unless goal.isArrow do return false
          unless ← isDefEq goal.bindingDomain! part do return false
          goal ← whnf goal.bindingBody!
        return true
      if fits then
        replaceMainGoal [g']
        recordLeanTactic s!"intro {" ".intercalate (order.map toString)}"
        return
      restoreState saved
    catch _ => restoreState saved
where
  permutations : List Name → List (List Name)
    | [] => [[]]
    | x :: xs => (permutations xs).flatMap (everywhere x)
  everywhere (x : Name) : List Name → List (List Name)
    | [] => [[x]]
    | y :: ys => (x :: y :: ys) :: (everywhere x ys).map (y :: ·)

partial def introduceFact (propStx : Syntax) : TacticM Unit := do
  -- "Assume P k for some k ≥ 0" names the number in the step of an induction, and `k ≥ 0` has to be true.
  if let some (phrase, facts) := saidOfSome? propStx then
    if let some d ← observing? (withMainContext (introduced #[] phrase)) then
      if h : d.names.size = 1 then if ← nameInductionObject d.names[0].getId then
        for condition in d.conditions do
          let claim ← withMainContext do instantiateMVars (← Tactic.elabTermEnsuringType condition (mkSort Level.zero))
          discard <| withMainContext (proveClaimWithAudit claim #[] .none)
        for fact in facts do introduceFact fact
        return
  introduceNamesOf propStx
  introLeadingAmbientBinders
  let termStx ← distillPropToTerm propStx
  let expected ← elabDistillProp propStx
  let introducedFv? ← assumeOneProp termStx.raw expected
  if (mainReading propStx).isOfKind dpExists then
    let some xId := (← namesIntroduced propStx)[0]? | return
    let gNow ← getMainGoal
    let unpackFVar (fv : FVarId) : TacticM Bool := do
      let isEx ← gNow.withContext do
        let dWhnf ← whnf (← fv.getDecl).type
        pure (dWhnf.isAppOf ``Exists && (← isDefEq dWhnf (← whnf expected)))
      if !isEx then return false
      let d ← gNow.withContext fv.getDecl
      let hNm ← gNow.withContext (mkFreshHypName s!"h{xId.getId}")
      let subgoals ← gNow.cases fv #[{ explicit := true, varNames := [xId.getId, hNm] }]
      replaceMainGoal (subgoals.toList.map (·.mvarId))
      recordMove `obtain [("names", s!"{xId.getId}, {hNm}"), ("proof", toString d.userName)]
      let msg := say "Unpack existential witness {x} from assumption."
        [("x", mathPhrase (toString xId.getId))]
      recordImplicitDetail .unpack msg s!"have ⟨{xId.getId}, {hNm}⟩ := {d.userName}"
      return true
    if !(← match introducedFv? with | some fv => unpackFVar fv | none => pure false) then
      for d in (← gNow.withContext getLCtx).decls.toList.reverse.filterMap id do
        if !d.isImplementationDetail && (← unpackFVar d.fvarId) then break

/-- Take phrases such as "an even integer n" apart into objects and facts. -/
private def introductions (items : Array (Intro Syntax)) (isForAll := false) : TermElabM (Array (Intro Syntax)) :=
  items.flatMapM fun
    | .described names phrase => described (names.map (⟨·⟩)) phrase
    | .fact fact => do
      -- "Suppose that for some x and y, P" begins a proof about all `x` and `y` with `P`.
      if isForAll then if let some (phrase, facts) := saidOfSome? fact then
        let d ← introducedByName #[] phrase
        let lctx ← getLCtx
        unless d.names.any (fun x => lctx.usesUserName x.getId) || d.structure?.isSome do
          return (← described #[] phrase) ++ facts.map .fact
      let facts := extractFactList (mainReading fact)
      let kinds ← facts.mapM newObjects?
      if kinds.all (·.isNone) then return #[.fact fact]
      (facts.zip kinds).flatMapM fun (fact, kind?) => do
        let some (names, phrase) := kind? | return #[.fact fact]
        described names phrase
    | .member fact => do
      -- `y ∈ β` for a type `β` only names an object.
      let `($y:ident ∈ $_) := fact | return #[.member fact]
      return #[match ← typeOfMember? fact with | some t => .object y (some t) | none => .member fact]
    | item => return #[item]
where
  described (names : Array Ident) (phrase : Syntax) : TermElabM (Array (Intro Syntax)) := do
    let d ← introducedByName names phrase
    if let some c := d.structure? then throwErrorAt c "introduce a type in the statement of a theorem"
    return d.names.map (.object ·.raw (d.type?.map (·.raw))) ++ d.conditions.map (.fact ·.raw)
  /-- "x and y are even integers" introduces `x` and `y`, unless they are known. -/
  newObjects? (fact : Syntax) : TermElabM (Option (Array Ident × Syntax)) := do
    let some (names, phrase) ← saysWhatKindHere? (mainReading fact) | return none
    let lctx ← getLCtx
    return if names.any fun x => lctx.usesUserName x.getId then none else some (names, phrase)

/-- If the goal is `P ∧ Q` and `P` has been shown, go on with `Q`. -/
def skipKnownPart : TacticM Unit := do
  let g ← getMainGoal
  let some (g', lean) ← g.withContext do
      let some (p, q) := (← instantiateMVars (← whnfR (← g.getType))).and? | return none
      let some d ← (← getLCtx).findDeclRevM? fun d => do
          return if !d.isImplementationDetail && (← withReducible (isDefEq d.type p)) then some d else none
        | return none
      let rest ← mkFreshExprSyntheticOpaqueMVar q
      g.assign (← mkAppM ``And.intro #[d.toExpr, rest])
      return some (rest.mvarId!, s!"refine ⟨{d.userName}, ?_⟩")
    | return ()
  replaceMainGoal [g']
  recordLeanTactic lean .above

def introduce (items : Array (Intro Syntax)) : TacticM Unit := do
  skipKnownPart
  discard splitIntoParts
  let isForAll ← withMainContext do
    let .forallE _ T .. ← whnf (← getMainTarget) | return false
    return !(← isProp T)
  for item in ← withMainContext (introductions items isForAll) do
    match item with
    | .object x type? => introduceObject ⟨x⟩ type?
    | .member fact =>
      let `($x:ident ∈ $set) := fact | throwUnsupportedSyntax
      introMemCore x set
    | .fact fact => introduceFact fact
    | .described .. => pure ()

@[distill_clause Move.introduce]
def elabIntroduce : ClauseElab := onMove fun _ move _ => do
  let .introduce items := move | throwUnsupportedSyntax
  -- "Case 1. Suppose P."
  if let (some step, #[.fact fact]) := ((← getGoalTracking).caseOpens?, items) then
    if step + 1 == (← getGoalTracking).currentStepIdx then
      return ← elabClause (mkNode ``dcOpenCase #[mkAtom "", fact])
  introduce items

@[distill_clause Move.reduce]
def elabReduce : ClauseElab := onMove fun ref move prefixReason => do
  let .reduce goalStx reason facts := move | throwUnsupportedSyntax
  let (effReason, extraFacts, followUps) ← inspectParens reason.notes prefixReason
  withMainContext do
    let newGoalType ← elabDistillProp goalStx
    let newGoalWhnf ← whnf newGoalType
    let resolvedExtra ← ((← chooseFacts facts) ++ extraFacts).mapM resolveCitedFact
    let g ← getMainGoal
    let target ← g.getType
    let targetWhnf ← whnf target
    let mut splitDirectly := false
    let isSplitTarget := targetWhnf.isAppOfArity ``Eq 3 || targetWhnf.isAppOfArity ``Iff 2
    if newGoalWhnf.isAppOfArity ``And 2 && isSplitTarget then
      let (pTy, qTy) := (newGoalWhnf.appFn!.appArg!, newGoalWhnf.appArg!)
      let savedExt ← saveState
      let sgs? ←
        if targetWhnf.isAppOfArity ``Eq 3 then applyRegisteredExt g
        else try
          let sgs ← g.apply (← mkConstWithFreshMVarLevels ``Iff.intro)
          recordSplitSubgoals sgs; recordMove `split; pure (some sgs)
        catch _ => pure none
      match sgs? with
      | some [g1, g2] =>
        let ok1 ← g1.withContext (isDefEq (← g1.getType) pTy)
        let ok2 ← g2.withContext (isDefEq (← g2.getType) qTy)
        if ok1 && ok2 then
          replaceMainGoal [← g1.replaceTargetDefEq pTy, ← g2.replaceTargetDefEq qTy]
          splitDirectly := true
        else restoreState savedExt
      | _ => restoreState savedExt
    if !splitDirectly then
      let goalId ←
        if ← isDefEq target newGoalType then g.replaceTargetDefEq newGoalType
        else
          let hName ← mkFreshHypName "h"
          let implTy := mkForall hName .default newGoalType target
          let implMVar ← mkFreshExprSyntheticOpaqueMVar implTy
          let (hFVar, bodyMVar) ← implMVar.mvarId!.intro1P
          let savedG ← getGoals; setGoals [bodyMVar]
          let recProof ← try
            let rp ← bodyMVar.withContext do
              let hFact : ResolvedFact := {
                stx := ref, prop := newGoalType, pf := mkFVar hFVar, fvarIds := #[hFVar]
              }
              let res ← proveClaimWithAudit target (#[hFact] ++ resolvedExtra) effReason
              bodyMVar.assign res.pf; pure res.recordedLean
            setGoals savedG; pure rp
          catch e => setGoals savedG; throw e
          let pf ← instantiateMVars implMVar
          let ngStr ← ppExprOneLine newGoalType
          let newGoal ← mkFreshExprSyntheticOpaqueMVar newGoalType
          g.assign (mkApp pf newGoal)
          let tactic := match recProof with | .inl t => s!"exact ({t})" | .inr tac => tacticBlock tac
          recordMove `reduce [("name", toString hName), ("type", ngStr), ("tactic", tactic)]
          pure newGoal.mvarId!
      if newGoalType.isAppOfArity ``And 2 then
        let sgs ← goalId.apply (← mkConstWithFreshMVarLevels ``And.intro)
        recordSplitSubgoals sgs; replaceMainGoal sgs; recordMove `split
      else replaceMainGoal [goalId]
  followUps.forM elabClause

/-- If the goal is `A = B` or `P ↔ Q`, and `claim` is one of the two things that this means, or both of
them, split it and go to that part. Returns whether that is so. -/
private def proveOneSide (claim : Expr) : TacticM Bool := do
  let g ← getMainGoal
  let target ← g.withContext do whnfR (← instantiateMVars (← g.getType))
  unless target.isAppOfArity ``Eq 3 || target.isAppOfArity ``Iff 2 do return false
  let saved ← saveState
  let isPart (g : MVarId) (p : Expr) := g.withContext do withReducible (isDefEq (← g.getType) p)
  try
    let before := (← getGoals).length
    splitGoalExtOrIff
    let parts := (← getGoals).take ((← getGoals).length + 1 - before)
    for g in parts, i in [0:parts.length] do
      if ← isPart g claim then
        goToGoal i
        return true
    if let (some (p, q), [g, g']) := (claim.and?, parts) then
      if (← isPart g p) && (← isPart g' q) then return true
      if (← isPart g q) && (← isPart g' p) then
        goToGoal 1
        return true
  catch _ => pure ()
  undo saved
  return false

/-- Whether the last thing that the writer said is "if P, then G", where `G` is the goal. -/
private def endsWithCase : TacticM Bool := withMainContext do
  let some h := (← getGoalTracking).lastClaim? | return false
  let some d := (← getLCtx).lastDecl | return false
  let some (_, Q) := (← instantiateMVars d.type).consumeMData.arrow? | return false
  return d.fvarId == h && (← withReducible (isDefEq Q (← getMainTarget)))

/-- Name the goal, moving to it if it is not the first. -/
@[distill_clause Move.prove]
def elabProve : ClauseElab := onMove fun c move _ => do
  let .prove goalStx _ := move | throwUnsupportedSyntax
  withMainContext do
    let pTy ← elabDistillProp goalStx
    let goals ← getGoals
    if goals.isEmpty then
      logWarningAt c "All goals are already closed."
      return ()
    let mut matched := false
    -- What comes before can have shown the last goal in cases.
    if ← endsWithCase then finishKnownGoal
    let goals ← getGoals
    if goals.isEmpty then return ← logWarningAt c "All goals are already closed."
    for i in [:goals.length] do
      let isThis ← goals[i]!.withContext do
        let goal ← goals[i]!.getType
        return (← isDefEq goal pTy) || (← goalWithinClaim? pTy goal).isSome
      if isThis then
        setGoals (goals[i]! :: (goals.take i ++ goals.drop (i + 1)))
        matched := true
        break
    -- "First we show that A ⊆ B", when the goal is `A = B`
    if !matched then matched ← proveOneSide pTy
    if !matched then
      matched ← goToPartWhere fun g => g.withContext do withReducible (isDefEq (← g.getType) pTy)
    if !matched then
      let pStr ← goals[0]!.withContext (ppExprOneLine pTy)
      if goals.length == 1 then
        let gStr ← goals[0]!.withContext (ppExprOneLine (← goals[0]!.getType))
        throwErrorAt c m!"The current goal is {gStr}, not {pStr}."
      else
        throwErrorAt c m!"No open goal matches {pStr}."

@[distill_clause Move.split]
def elabSplit : ClauseElab := onMove fun c move _ => do
  let .split _ into _ := move | throwUnsupportedSyntax
  introLeadingBindersAndArrows
  withMainContext do
    let g ← getMainGoal
    let tgtWhnf ← whnf (← g.getType)
    if into == .directions &&
       !(tgtWhnf.isAppOfArity ``Eq 3 || tgtWhnf.isAppOfArity ``Iff 2) then
      let tgtPp ← ppExpr tgtWhnf
      throwErrorAt c (
        m!"'both directions' requires an '↔' or equality goal, not '{tgtPp}' " ++
        m!"(use 'We prove both parts.' for a conjunction)"
      )
    if tgtWhnf.isAppOfArity ``Eq 3 || tgtWhnf.isAppOfArity ``Iff 2 then splitGoalExtOrIff
    else if tgtWhnf.isAppOfArity ``And 2 then
      replaceMainGoal (← g.apply (← mkConstWithFreshMVarLevels ``And.intro))
      recordMove `split
    else throwError "cannot split goal '{← ppExpr tgtWhnf}'"

@[distill_clause Move.apply]
def elabApply : ClauseElab := onMove fun c move prefixReason => do
  let .apply objects claim reason := move | throwUnsupportedSyntax
  let (effReason, extraFacts, followUps) ← inspectParens reason.notes prefixReason
  withMainContext do
    let _ ← syncGoalTrackingDecl
    let lctx ← getLCtx
    let mut lemFv? : Option FVarId :=
      (← getGoalTracking).localLemmas.reverse.find? (lctx.find? · |>.isSome)
    if lemFv?.isNone then
      for d in lctx.decls.toList.reverse.filterMap id do
        if !d.isImplementationDetail && (← isProp d.type) && (← whnf d.type).isForall then
          lemFv? := some d.fvarId; break
    let some lemFv := lemFv? | throwErrorAt c "no local lemma in scope to apply"
    let mut instExpr := mkFVar lemFv
    for aStx in objects do instExpr := mkApp instExpr (← Tactic.elabTerm aStx none)
    let instTy ← instantiateMVars (← inferType instExpr)
    let claimType ← elabDistillProp claim
    let extraResolved ← extraFacts.mapM resolveCitedFact
    let lemFact : ResolvedFact := {
      stx := c, prop := instTy, pf := instExpr, fvarIds := #[lemFv]
    }
    let res ← proveClaimWithAudit claimType (#[lemFact] ++ extraResolved) effReason
    applyOrAssertClaim claimType res
  followUps.forM elabClause

@[distill_clause Move.done]
def elabDone : ClauseElab := fun c _ => do
  if (← getGoals).isEmpty then
    logWarningAt c "This step has no effect because the goal is already closed."
  else
    let saved ← saveState
    try evalTactic (← `(tactic| assumption)); recordLeanTactic "assumption"
    catch _ => restoreState saved; evalTactic (← `(tactic| rfl)); recordLeanTactic "rfl"

@[distill_clause Move.omit]
def elabOmit : ClauseElab := fun c _ => do
  logWarningAt c "This proof is omitted."
  evalTactic (← `(tactic| sorry)); recordLeanTactic "sorry"

/-- "When n = 0, both sides are 0" and "If n = 0, the statement is true", where the goal has `0` in place of `n`:
nothing here is called `n`, and the rest is about the goal, so `n` only says which goal that is. -/
private def aboutThisValue? (clause : Syntax) : TacticM (Option Syntax) := do
  if (← getGoals).isEmpty then return none
  let some claim := claimOf? (← getEnv) clause | return none
  let condition := mainReading claim
  unless condition.isOfKind dpIf && condition[1].isOfKind dpTerm do return none
  let `($x:ident = $value) := condition[1][0] | return none
  let isKnown ← withMainContext do
    let some d := (← getLCtx).findFromUserName? x.getId | return false
    -- Something that neither the goal nor any fact is about can still be called `n`.
    let facts ← (← getLCtx).decls.toArray.filterMap id |>.filterM fun d => isProp d.type
    return (← facts.anyM fun h => return (← instantiateMVars h.type).containsFVar d.fvarId) ||
      (← instantiateMVars (← getMainTarget)).containsFVar d.fvarId
  if isKnown then return none
  let isAboutGoal := (condition[3].find? (·.isOfKind ``goalWordTerm)).isSome
  if !isAboutGoal || (condition[3].find? fun s => s.isIdent && s.getId == x.getId).isSome then return none
  -- The value has to occur in the goal.
  let occurs ← withMainContext do
    let goal ← instantiateMVars (← getMainTarget)
    let some v ← observing? (Term.withoutErrToSorry <| Tactic.elabTerm value none) | return false
    return (← kabstract goal v).hasLooseBVars
  if !occurs then return none
  some <$> clause.replaceM fun s => return if s == claim then some (mkNode dpProp #[condition[3]]) else none

/-- "If n = 0, then Q" in the base case of an induction on `n` is `Q`, where `n` is `0`. -/
private def inBaseCase (clause : Syntax) : TacticM Syntax := do
  if let some clause ← aboutThisValue? clause then return clause
  let st ← getGoalTracking
  let steps := st.inductionGoals.filter (·.2.1)
  -- The step of the induction is still to be done, so this is a base case.
  unless (← getGoals).tail.any fun g => steps.any (·.1 == g) do return clause
  let some claim := claimOf? (← getEnv) clause | return clause
  let condition := mainReading claim
  unless condition.isOfKind dpIf do return clause
  let lctx ← withMainContext getLCtx
  for (x, values) in st.inductionObjects do
    if lctx.usesUserName x || (condition[1].find? fun s => s.isIdent && s.getId == x).isNone then continue
    for value in values do
      let .ok value := Parser.runParserCategory (← getEnv) `term value | continue
      let put (s : Syntax) := s.replaceM fun s => return if s.isIdent && s.getId == x then some value else none
      let holds ← withMainContext do
        let some P ← observing? (do elabDistillProp (mkNode dpProp #[← put condition[1]])) | return false
        let some (_, a, b) := P.eq? | return false
        withReducible (isDefEq a b)
      if holds then
        let conclusion := mkNode dpProp #[← put condition[3]]
        return ← clause.replaceM fun s => return if s == claim then some conclusion else none
  return clause

/-- "Both sides are 0" says that they are equal. -/
private def finishBothSides (clause : Syntax) : TacticM Unit := do
  if (← getGoals).isEmpty || (clause.find? fun s => s.isIdent && s.getId == leftSide).isNone then return ()
  withMainContext do
    let g ← getMainGoal
    let some (_, a, b) := (← instantiateMVars (← g.getType)).consumeMData.eq? | return ()
    let some d := (← getLCtx).lastDecl | return ()
    let some (p, q) := (← instantiateMVars d.type).and? | return ()
    let (some (_, a', c), some (_, b', c')) := (p.eq?, q.eq?) | return ()
    unless a == a' && b == b' && c == c' do return ()
    g.assign (← mkEqTrans (← mkAppM ``And.left #[d.toExpr]) (← mkEqSymm (← mkAppM ``And.right #[d.toExpr])))
    replaceMainGoal []
    recordGoalClosed g
    recordLeanTactic s!"exact {d.userName}.1.trans {d.userName}.2.symm"

/-- What the last claim is about: `n * n` and `4 * k` in "n * n = 4 * k, which is even". The first is the
subject of a claim that goes on with "and is". -/
private partial def lastSubjects (env : Environment) (clause : Syntax) (isWhich : Bool) : Array Syntax :=
  match readMove? env (clauseOf env clause) with
  | some (.calculate start links) =>
    if links.all (·.claim.isOfKind ``«term_=_») then #[start] ++ (links.back?.map (·.right)).toArray
    else if isWhich then (links.back?.map (·.right)).toArray else #[start]
  | _ => (claimOf? env clause).elim #[] (ofProp <| mainReading ·)
where
  ofProp (p : Syntax) : Array Syntax :=
    if p.isOfKind dpFor || p.isOfKind dpProp then ofProp p[0]
    else if p.isOfKind dpSame then ofProp p[1]
    else if p.isOfKind dpAnd || p.isOfKind dpIf || p.isOfKind dpForEvery then ofProp p.getArgs.back!
    else if p.isOfKind dpTerm then
      match p[0] with
      | .node _ kind #[a, .atom .., b] => if kind == ``«term_=_» then #[a, b] else if isWhich then #[b] else #[a]
      | _ => #[]
    else if p.isOfKind dpSays && p[0].getNumArgs == 1 && (p[1].find? (·.isOfKind dcSlot)).isNone then
      if p[0][0].isOfKind dsThe then #[p[0][0][2]] else #[p[0][0]]
    else #[]

/-- Put what "it" stands for in a clause: what its own facts are about, or else the clause before it. -/
private def resolveIt (previous? : Option Syntax) (clause : Syntax) : TacticM Syntax := do
  let some it := clause.find? fun s => s.isIdent && s.getId == theIt | return clause
  let env ← getEnv
  let said := match readMove? env (clauseOf env clause) with
    | some (.claim _ facts _ _ _) => facts.back?.map fun fact =>
      lastSubjects.ofProp false (mainReading fact)
    | _ => none
  let isIt (s : Syntax) := s.isIdent && s.getId == theIt
  let subjects := (said.orElse fun _ => previous?.map (lastSubjects env · false)).getD #[]
  let some subject := subjects[0]? | throwErrorAt it "it is not clear what 'it' is here. Say its name"
  if (subject.find? isIt).isSome then throwErrorAt it "it is not clear what 'it' is here. Say its name"
  clause.replaceM fun s => return if isIt s then some subject else none

/-- "…, which is even" as a claim of its own about the last subject. The two sides of an equation are the
same number, so it is about the side that the goal is about, if there is one. -/
private def claimOfLastSubject (previous clause : Syntax) : TacticM Syntax := do
  let isWhich := hasWord clause[0] ["which"]
  let subjects := lastSubjects (← getEnv) previous isWhich
  let props ← subjects.mapM fun subject =>
    ((clause.find? (·.isOfKind dpProp)).getD clause).replaceM fun s =>
      return if s.isIdent && s.getId == theSubject then some subject else none
  if props.isEmpty then throwErrorAt clause "it is not clear what this is about. Say it as a sentence of its own"
  let mut best := 0
  if !(← getGoals).isEmpty then
    for p in props, i in [0:props.size] do
      let isGoal ← withMainContext do
        return (← observing? do withReducible (isDefEq (← elabDistillProp p) (← getMainTarget))).getD false
      if isGoal then best := i; break
  let args := clause.getArgs
  return mkNode ``dscBareClaim #[mkNullNode, props[best]!, args[args.size - 3]!, args[args.size - 2]!, args.back!, mkNullNode]

private def runLinkedPairs (first : Syntax) (linkedPairs : Array Syntax) (prevGoal? : Option MVarId)
    (prevGoalCount : Nat) : TacticM Unit := do
  let mut lastGoal? := prevGoal?
  let mut lastCount := prevGoalCount
  let mut previous := first
  for pair in linkedPairs do
    if pair.getNumArgs >= 2 then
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

/-- "If P, then Q, so R": all of this is said under the assumption `P`, if it is not true without it. It
is the claim "if P, then R" with its proof in one sentence. "If P, then Q, which is impossible" says that `P` is
false. Returns whether the sentence can be read like this. -/
private def underAssumption (mainClause : Syntax) (linkedPairs : Array Syntax) (reason : ResolvedReason) :
    TacticM Bool := do
  if linkedPairs.isEmpty || (← getGoals).isEmpty then return false
  let env ← getEnv
  let some claim := claimOf? env mainClause | return false
  let condition ← withMainContext (chooseReading claim)
  let condition := mainReading condition
  unless condition.isOfKind dpIf do return false
  let last := linkedPairs.back![1]
  let isRefuted := readMove? env (clauseOf env last) matches some (.contradiction ..)
  unless isRefuted || last.isOfKind ``dscPredicate || (claimOf? env last).isSome do return false
  -- The sentence without "if P"
  let opening ← mainClause.replaceM fun s =>
    return if s == claim then some (mkNode dpProp #[condition[3]]) else none
  let general ← elabDistillProp (mkNode dpProp #[condition.setArg 3 (mkNode dpTerm #[← `(True), mkNullNode])])
  if general.hasSorry || general.hasExprMVar then return false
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
          mkForallFVars (objects.map mkFVar) (← instantiateMVars d.type)
    undo saved
    unless (collectFVars {} statement).fvarIds.all (← g.getDecl).lctx.contains do
      throwError "this mentions something new"
    let (pf, _, lines) ← run statement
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
    return true
  catch _ =>
    undo saved
    return false

/-! ### The ends of blocks and cases -/

/-- Format remaining unsolved goals in plain English without leaking internal goal tags. -/
def formatRemainingGoals (prefixMsg : String) (remGoals : List MVarId) : MetaM MessageData := do
  let parts ← remGoals.mapM fun rem => rem.withContext do ppExprOneLine (← rem.getType)
  match parts with
  | [remStr] => return m!"{prefixMsg}: the goal {remStr} remains."
  | _ => return m!"{prefixMsg}: {parts.length} goals remain ({String.intercalate ", " parts})."

/-- Admit every open goal of an unfinished block. A block that contains a failed step already
reports that error; otherwise warn at `ref`. The `sorry` keeps the declaration from ever being
reported as verified. -/
def admitUnfinishedGoals (ref : Syntax) (prefixMsg : String) (errorsBefore : Nat) :
    TacticM Unit := do
  let remGoals ← getGoals
  if (← getGoalTracking).stepErrors == errorsBefore then
    logWarningAt ref (← formatRemainingGoals prefixMsg remGoals)
  for rem in remGoals do rem.admit
  setGoals []

/-- A proof of `P ∧ Q` from hypotheses that say `P` and `Q`, or of `P ∨ Q` from one that says one of them.
Returns the Lean for it, and what each hypothesis says. -/
private partial def fromParts? (claim : Expr) (before : LocalContext) : MetaM (Option (Expr × String × Array Expr)) := do
  let claim := (← instantiateMVars claim).consumeMData
  if let .app (.app (.const ``Or _) p) q := claim then
    if let some (h, name, said) ← part? p true then return some (mkApp3 (mkConst ``Or.inl) p q h, s!"(.inl {name})", said)
    if let some (h, name, said) ← part? q true then return some (mkApp3 (mkConst ``Or.inr) p q h, s!"(.inr {name})", said)
    return none
  let_expr And p q := claim | return none
  let some (hp, pName, ps) ← part? p | return none
  let some (hq, qName, qs) ← part? q | return none
  return some (mkApp4 (mkConst ``And.intro) p q hp hq, s!"⟨{pName}, {qName}⟩", ps ++ qs)
where
  part? (p : Expr) (isNew := false) : MetaM (Option (Expr × String × Array Expr)) := do
    for decl in (← getLCtx).decls.toList.reverse.filterMap id do
      -- For "P or Q", the steps have to say which one holds.
      if decl.isImplementationDetail || (isNew && before.contains decl.fvarId) then continue
      if ← withReducibleAndInstances (isDefEq decl.type p) then
        return some (mkFVar decl.fvarId, toString decl.userName.eraseMacroScopes, #[p])
    fromParts? p before

/-- To show `P and Q` it is enough to show each of them, and to show `P or Q` one of them, without
repeating the whole at the end. When the steps of a block did that, finish it, and record how. -/
private def finishFromParts (headerRef : Syntax) (before : LocalContext) : TacticM Unit := do
  let [g] ← getGoals | return ()
  g.withContext do
    let some (pf, term, parts) ← fromParts? (← g.getType) before | return ()
    let shown ← parts.mapM fun part => do (← Formula.of part).asClaim
    g.assign pf
    setGoals []
    let parts := listPhrases shown.toList
    let summary := if shown.size == 1 then say "This holds because {part}." [("part", parts)]
      else say "This was shown one part at a time: {parts}." [("parts", parts)]
    withRef headerRef do
      recordLeanTactic s!"exact {term}" (place := .last)
      recordImplicitDetail .detail summary s!"exact {term}"

/-- Whether one goal is left, and the last thing that the writer said is a claim. A proof that only says what is
supposed has not finished, also if the rest is easy. -/
private def endsWithClaim : TacticM Bool := do
  let [g] ← getGoals | return false
  let some h := (← getGoalTracking).lastClaim? | return false
  return (← g.getDecl).lctx.lastDecl.any (·.fvarId == h)

/-- At the end of a proof: "so a * b is odd", when it is to be shown that `a * b` is not even. The last claim says
the same as the goal in other words, if each follows from the other in a routine step. -/
private def settleInOtherWords (ref : Syntax) : TacticM Unit := do
  let [g] ← getGoals | return ()
  g.withContext do
    let target ← instantiateMVars (← g.getType)
    let some d := (← getLCtx).lastDecl | return ()
    let claim ← instantiateMVars d.type
    if !(← endsWithClaim) || target.hasSorry || claim.hasSorry then return ()
    let saved ← saveState
    let messages ← Core.getMessageLog
    try
      -- Without the other facts, both ways.
      let follows (given claim : Expr) : TacticM Unit := do
        let goal ← mkFreshExprSyntheticOpaqueMVar (mkForall (← mkFreshHypName) .default given claim)
        let mut (_, g) ← goal.mvarId!.intro1P
        for h in (← getLCtx).decls.toArray.reverse.filterMap id do
          if !h.isImplementationDetail && (← isProp h.type) then g ← g.tryClear h.fvarId
        if (← withRef ref (routine? g)).isNone then throwError "not the same"
      let before ← saveState
      follows target claim
      follows claim target
      undo before
      let found ← proveClaimWithAudit target #[{ stx := ref, prop := claim, pf := d.toExpr, fvarIds := #[d.fvarId] }] .none
      let shown ← (← Formula.of target).asClaim
      withRef ref do
        applyOrAssertClaim target found
        recordImplicitDetail .detail (say "This says that {claim}." [("claim", shown)]) "-- in other words"
    catch _ =>
      undo saved
      Core.setMessageLog messages

/-- At the end of a case whose steps are not indented: finish it from its parts, or say that it is not finished. -/
def leaveFlatCase : TacticM Unit := do
  let some (ref, count, before) := (← getGoalTracking).flatCase? | return ()
  modifyGoalTracking fun gt => { gt with flatCase? := none }
  if (← getGoals).length < count then return ()
  let some g := (← getGoals).head? | return ()
  let others := (← getGoals).drop 1
  setGoals [g]
  finishFromParts ref before
  settleInOtherWords ref
  let left ← getGoals
  setGoals (others ++ left)
  unless left.isEmpty do
    modifyGoalTracking fun gt => { gt with leftCases := gt.leftCases ++ left.toArray.map (·, ref) }
    unless others.isEmpty do recordLeanTactic "rotate_left" .above

/-- Report the cases that nothing has finished. -/
private def admitLeftCases : TacticM Unit := do
  for (g, ref) in (← getGoalTracking).leftCases do
    let goals ← getGoals
    unless goals.contains g do continue
    setGoals [g]
    admitUnfinishedGoals ref "This case does not finish" (errorsBefore := 0)
    setGoals (goals.filter (· != g))

/-! ## 7. Error Recovery & Framed Proof-Step Entrypoints -/

private def isCleanExpr (e : Expr) : MetaM Bool := do
  let e ← instantiateMVars e
  return !e.hasSorry && !e.hasExprMVar && !e.getUsedConstants.contains ``sorryAx

private partial def admitHypInRecovery (ty : Expr) (baseName : String := "hadm")
    (splitAnd : Bool := false) : TacticM Unit := do
  if (← getGoals).isEmpty then return ()
  let g ← getMainGoal
  if !(← g.withContext (isCleanExpr ty)) then return ()
  let tyW ← g.withContext (whnf ty)
  if splitAnd && tyW.isAppOfArity ``And 2 then
    admitHypInRecovery tyW.appFn!.appArg! baseName true
    admitHypInRecovery tyW.appArg! baseName true
    return ()
  let hypName ← g.withContext (mkFreshHypName baseName)
  let tyStr ← g.withContext (ppExprOneLine ty)
  let g1 ← g.assert hypName ty (← g.withContext (mkSorry ty true))
  let (fv, g2) ← g1.intro1P
  let stepNum := (← getGoalTracking).currentStepIdx
  modifyGoalTracking fun gt => { gt with admittedFVars := gt.admittedFVars.insert fv stepNum }
  replaceMainGoal [g2]
  recordLeanTactic s!"have {hypName} : {tyStr} := by sorry -- admitted after error"

private def admitIntroVarInRecovery (xId : Ident) (setTerm? : Option (TSyntax `term))
    (tyStx? : Option Syntax) : TacticM Unit := do
  if (← getGoals).isEmpty then return ()
  let g ← getMainGoal
  if !(← g.withContext do return (← getLCtx).findFromUserName? xId.getId |>.isSome) then
    let varTy? : Option Expr ← g.withContext do
      if let some st := setTerm? then
        try
          let stTy ← whnf (← inferType (← Tactic.elabTerm st none))
          if let some elemTy ← membershipElemType? stTy then return some elemTy
        catch _ => pure ()
      if let some ts := tyStx? then
        try return some (← Tactic.elabTerm ts none) catch _ => pure ()
      for d in (← getLCtx).decls.toList.reverse.filterMap id do
        if !d.isImplementationDetail then
          let dt ← whnf d.type
          if let some elemTy ← membershipElemType? dt then return some elemTy
          if dt.isSort then return some (mkFVar d.fvarId)
      return none
    if let some varTy := varTy? then
      let tyStr ← g.withContext (ppExprOneLine varTy)
      let g1 ← g.assert xId.getId varTy (← g.withContext (mkSorry varTy true))
      let (fv, g2) ← g1.intro1P
      let stepNum := (← getGoalTracking).currentStepIdx
      modifyGoalTracking fun gt => { gt with admittedFVars := gt.admittedFVars.insert fv stepNum }
      replaceMainGoal [g2]
      recordLeanTactic s!"have {xId.getId} : {tyStr} := by sorry -- admitted after error"
  if let some st := setTerm? then
    let memTerm ← `($xId ∈ $st)
    let memTy ← (← getMainGoal).withContext do
      Tactic.elabTermEnsuringType memTerm (mkSort Level.zero)
    admitHypInRecovery memTy s!"h{xId.getId}"

private def recoverAfterSentenceError (body : Syntax) : TacticM Unit := do
  if (← getGoals).isEmpty then return ()
  let saved ← saveState
  let msgsBefore := (← getThe Core.State).messages.toList.length
  try
    let clause := mainClause body
    let env ← getEnv
    if let some propStx := claimOf? env clause then
      let claimType ← elabDistillProp propStx
      if (← getThe Core.State).messages.toList.length > msgsBefore then
        restoreState saved
        return ()
      if !(← (← getMainGoal).withContext (isCleanExpr claimType)) then restoreState saved; return ()
      let g ← getMainGoal
      let target ← g.withContext g.getType
      if ← g.withContext (isDefEq claimType target) then
        g.assign (← g.withContext (mkSorry target true))
        setGoals (← getGoals).tail!
        recordLeanTactic "sorry -- admitted after error"
      else admitHypInRecovery claimType
      return ()
    let some (.introduce items) := readMove? env (clauseOf env clause) | return ()
    for item in ← introductions items do
      match item with
      | .described .. => pure ()
      | .member fact =>
        if let `($x:ident ∈ $set) := fact then admitIntroVarInRecovery x (some set) none
      | .object x type? => admitIntroVarInRecovery ⟨x⟩ none type?
      | .fact fact =>
        introLeadingAmbientBinders
        admitHypInRecovery (← elabDistillProp fact) "hadm" (splitAnd := true)
  catch _ => restoreState saved

/-- Report an error in one step and remember it, so the enclosing block does not also warn that
it is unfinished. -/
def logStepErrorAt (ref : Syntax) (msg : MessageData) : TacticM Unit := do
  logErrorAt ref msg
  modifyGoalTracking fun gt => { gt with stepErrors := gt.stepErrors + 1 }

/-- Whether a sentence says "if P, then Q", where `P` is one of the cases of a fact. -/
private def isAboutCase (clause : Syntax) : TacticM Bool := do
  if (← getGoals).isEmpty then return false
  let some claim := claimOf? (← getEnv) clause | return false
  let reading := mainReading claim
  unless reading.isOfKind dpIf do return false
  withMainContext do
    let some P ← observing? (elabDistillProp (mkNode dpProp #[reading[1]])) | return false
    (← factParts).anyM fun (type, _) => do
      let tree := ConnTree.ofVisible ``Or type
      if tree matches .leaf _ then return false
      tree.leaves.anyM fun leaf => withReducible (isDefEq leaf P)

/-- What "both sides" and "the statement" are for the next sentence: they are about the goal, or else about the
last equation. -/
private def rememberGoal : TacticM Unit := do
  if (← getGoals).isEmpty then return ()
  let (sides?, goal, options?) ← withMainContext do
    let goal ← instantiateMVars (← getMainTarget)
    let mut equations := #[goal]
    for d in (← getLCtx).decls.toArray.reverse.filterMap id do
      if !d.isImplementationDetail && (← isProp d.type) then equations := equations.push (← instantiateMVars d.type)
    -- "A ⊆ B, and the two sets are equal"
    for g in (← getGoalTracking).generalGoals.reverse do
      if ((← getMCtx).findDecl? g).isSome then equations := equations.push (← instantiateMVars (← g.getType))
    let options? := (equations.drop 1).findSome? fun e => match_expr e.consumeMData with
      | Or p q => some (p, q)
      | _ => none
    return (equations.findSome? fun e => e.consumeMData.eq?.map fun (_, a, b) => (a, b), goal, options?)
  modifyGoalTracking fun gt => { gt with sides?, goal? := some goal, options? }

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

private def elabSentBody (body : Syntax) : TacticM Unit := do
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
    let (suggestions, claim?) := suggestReadings (← getEnv) written (isKnown.contains ·)
    let makesSense ← claim?.elim (pure true) fun claim => do
      let state ← saveState
      Core.resetMessageLog
      let read? ← observing? (Term.withoutErrToSorry (elabDistillProp claim))
      let ok := read?.any (!·.hasSorry) && !(← Core.getMessageLog).hasErrors
      state.restore
      return ok
    match if makesSense then suggestions else #[] with
    | #[] => logStepErrorAt b problem
    | suggestions =>
      for suggestion in suggestions do offerReading b suggestion
      logStepErrorAt b m!"This sentence cannot be read. Did you mean this?\n{"\n".intercalate (suggestions.toList.map ("  " ++ ·))}"
    return ()
  rememberGoal
  let (mainClause, linkedPairs, reason) ←
    if b.isOfKind ``dsbPrefixed then
      let mut r : ResolvedReason := .none
      for d in b[0].getArgs do
        let dr ← elabDiscourse d
        if !(dr matches .none) then r := dr
      pure (b[1], b[2].getArgs, r)
    else if b.isOfKind ``dsbPlain then pure (b[0], b[1].getArgs, .none)
    else return ()
  -- "P where c = a + b" uses the name before it says what it is for.
  let (names, linkedPairs) := linkedPairs.partition (·[0].isOfKind ``dlWhere)
  for pair in names do elabClause pair[1] .none
  if ← tryElabLocalLemma mainClause linkedPairs reason then return ()
  let env ← getEnv
  if saysInAllCases body && linkedPairs.isEmpty then if ← finishCases mainClause reason then return ()
  let mainClause ← inBaseCase (← resolveIt none mainClause)
  if linkedPairs.back?.any fun pair => readMove? env (clauseOf env pair[1]) matches some (.contradiction ..) then
    if ← underAssumption mainClause linkedPairs reason then return ()
  -- After "x ∈ B or x ∈ C", what "If x ∈ B, then P, so Q" says of `Q` is only about that case.
  if ← isAboutCase mainClause then if ← underAssumption mainClause linkedPairs reason then return ()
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
    restoreState after
    throw e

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
    introLeadingAmbientBinders
    if !needsWholeGoal (← getEnv) body then introLeadingPropArrows

/-! ### What a sentence can take for granted

"There is an `x` such that P" and "If P, then Q" are facts, and a writer goes on as if `x` had been
chosen, or as if `P` were supposed. So if a sentence makes no sense or does not follow, it is read again
after that. What was done is a detail of the step. -/

/-- The names in a sentence that nothing has. -/
private def unknownWords (body : Syntax) : TacticM (Array Name) := withMainContext do
  let lctx ← getLCtx
  let mut found := #[]
  for x in body.topDown do
    if !x.isIdent then continue
    -- `p.1` is about `p`.
    let name := x.getId.eraseMacroScopes.getRoot
    unless lctx.usesUserName name || found.contains name do found := found.push name
  return found

/-- A pattern that takes "there is an x such that P and Q" apart and keeps the names in it. -/
private partial def patternOf (type : Expr) (used : Array Name) : MetaM (String × Array Name) := do
  let type := (← instantiateMVars type).consumeMData
  if type.isAppOfArity ``Exists 2 then
    let .lam x T body _ := type.appArg!.consumeMData | return ("_", used)
    return ← withLocalDeclD x T fun v => do
      let (rest, used) ← patternOf (body.instantiate1 v) used
      return (s!"⟨{x}, {rest}⟩", used)
  if let some (p, q) := type.and? then
    let (first, used) ← patternOf p used
    let (second, used) ← patternOf q used
    return (s!"⟨{first}, {second}⟩", used)
  let h ← mkPropHypName type "h" used
  return (toString h, used.push h)

/-- Whether `type` says that there is an object with one of these names. -/
private partial def namesOneOf (type : Expr) (names : Array Name) : Bool :=
  type.isAppOfArity ``Exists 2 && match type.appArg!.consumeMData with
    | .lam x _ body _ => names.contains x.eraseMacroScopes || namesOneOf body.consumeMData names
    | _ => false

private def takeApart (type : Expr) (lean : String) (ref : Syntax) : TacticM Unit := do
  let (pattern, _) ← withMainContext (patternOf type #[])
  let tactic := s!"have {pattern} := {lean}"
  let .ok stx := Parser.runParserCategory (← getEnv) `tactic tactic | throwErrorAt ref "cannot take this fact apart"
  -- Its objects have their own names as long as those are free.
  let fact ← withMainContext do (← Formula.of type).asFact (allInWords := true)
  withEnableInfoTree false <| withoutRecover <| evalTactic stx
  recordLeanTactic tactic
  recordImplicitDetail .unpack (say "Here we use that {fact}." [("fact", fact)]) tactic

/-- If the goal is about all objects, and a sentence mentions some of them by their names, introduce them. -/
private def introduceNamed (names : Array Name) : TacticM Bool := withMainContext do
  let rec isAbout : Expr → Bool
    | .forallE x _ body _ => names.contains x.eraseMacroScopes || isAbout body
    | _ => false
  unless isAbout (← whnfR (← getMainTarget)) do return false
  repeat
    let .forallE x T .. ← withMainContext do whnfR (← getMainTarget) | break
    if ← withMainContext (isProp T) then break
    let x := x.eraseMacroScopes
    replaceMainGoal [(← (← getMainGoal).intro x).2]
    recordMove `intro [("names", toString x)] .above
  return true

/-- Choose what a sentence mentions, or go to the case that it is about. Returns whether there was any. -/
private def takeForGranted (body : Syntax) : TacticM Bool := do
  if (← getGoals).isEmpty then return false
  let names ← unknownWords body
  if ← introduceNamed names then return true
  withMainContext do
    let facts ← (← getLCtx).decls.toArray.reverse.filterMap id |>.filterM fun d =>
      if d.isImplementationDetail then return false else isProp d.type
    for d in facts do
      let type := (← instantiateMVars d.type).consumeMData
      if namesOneOf type names then
        takeApart type (toString d.userName) body
        return true
    -- The last "If P, then Q", where P is one of the cases of a fact.
    for d in facts do
      let type := (← instantiateMVars d.type).consumeMData
      let some (P, Q) := type.arrow? | continue
      -- Each case is opened once.
      if ← facts.anyM fun fact => withReducible (isDefEq fact.type P) then continue
      unless ← openCases P do continue
      for g in ← getGoals, i in [0:(← getGoals).length] do
        let some h ← g.withContext do (← getLCtx).findDeclRevM? fun h => do
            return if !h.isImplementationDetail && (← withReducible (isDefEq h.type P)) then some h.userName else none
          | continue
        goToGoal i
        let fact ← g.withContext do (← Formula.of P).asClaim
        recordImplicitDetail .split (say "Here we consider the case where {fact}." [("fact", fact)]) s!"-- {h}"
        takeApart Q s!"{d.userName} {h}" body
        return true
    return false

/-- Run `x` again, after what `body` takes for granted. Returns whether that worked. -/
private partial def againForGranted (body : Syntax) (x : TacticM Unit) : TacticM Bool := do
  let saved ← saveState
  let known ← try withCurrHeartbeats (takeForGranted body) catch _ => pure false
  if known then
    try
      withCurrHeartbeats x
      return true
    catch _ =>
      if ← againForGranted body x then return true
  restoreState saved
  return false

private def elabSentWithRecovery (refStx body : Syntax) : TacticM Unit := withCurrHeartbeats do
  introduceForSentence body
  modifyGoalTracking fun gt => { gt with currentStepIdx := gt.currentStepIdx + 1 }
  let saved ← saveState
  -- Each sentence has its own time limit, so a long proof is not cut off part way.
  try withCurrHeartbeats (withRef refStx (elabSentBody body))
  catch e =>
    restoreState saved
    if e matches .error .. then if ← withRef refStx (againForGranted body (elabSentBody body)) then return
    logStepErrorAt (partOf refStx e.getRef) e.toMessageData
    recoverAfterSentenceError body



/-- At the end of a proof: what a counterexample has to do is left to the reader if it is routine, and shown as
a detail. -/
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
        recordImplicitDetail .detail (say "This is a counterexample, since {claim}." [("claim", shown)]) "-- counterexample"
    catch _ => undo saved

/-- Run a step of a block. If a Lean tactic fails, report it there and go on with the next step, as
after an English sentence that fails. -/
def evalStep (step : Syntax) : TacticM Unit := do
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

/-- Run the steps of an indented block, returning whether they closed its goal. -/
def runBlockOrAdmit (headerRef : Syntax) (prefixMsg : String) (childTacs : Array Syntax) :
    TacticM Bool := do
  let errorsBefore := (← getGoalTracking).stepErrors
  let before ← if (← getGoals).isEmpty then getLCtx else withMainContext getLCtx
  modifyGoalTracking fun gt => { gt with lastClaim? := none }
  for child in childTacs do evalStep child
  -- The steps have used up the time of the sentence above them.
  withCurrHeartbeats do
    leaveFlatCase
    if !(← getGoalTracking).leftCases.isEmpty then
      withRef headerRef (recordLeanTactic "all_goals sorry" (place := .last))
      admitLeftCases
    if (← getGoals).isEmpty then return true
    finishFromParts headerRef before
    if ← endsWithClaim then withRef headerRef finishKnownGoal
    if (← getGoals).isEmpty then return true
    settleOwed headerRef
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
  let runBlock := runBlockOrAdmit headerRef "This section does not finish" childTacs
  match matchIdx? with
  | some idx =>
    let focused := goals[idx]!
    let rest := goals.take idx ++ goals.drop (idx + 1)
    setGoals [focused]
    if ← runBlock then recordGoalClosed focused
    setGoals rest
    withRef headerRef (recordSectionWrapper .cdot)
  | none =>
    if goals.isEmpty then
      logWarningAt headerRef "This section has no effect because all goals are already closed."
      return ()
    let gOuter ← getMainGoal
    let subMVar ← gOuter.withContext (mkFreshExprSyntheticOpaqueMVar pTy)
    setGoals [subMVar.mvarId!]
    let _ ← runBlock
    let pf ← instantiateMVars subMVar
    setGoals goals
    let hypName ← gOuter.withContext (mkPropHypName pTy "h")
    let pStr ← gOuter.withContext (ppExprOneLine pTy)
    let g1 ← gOuter.assert hypName pTy pf
    let (_, g2) ← g1.intro1P
    replaceMainGoal [g2]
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
  if (← getGoals).isEmpty then return ()
  if ← endsWithClaim then withRef stx finishKnownGoal
  if (← getGoals).isEmpty then return ()
  settleOwed stx
  settleInOtherWords stx
  if ← endsWithClaim then finishFromParts stx (← withMainContext getLCtx)
  if (← getGoals).isEmpty then return ()
  admitUnfinishedGoals stx "This proof does not finish" (errorsBefore := 0)

@[distill_indented_section Move.prove]
def elabSectionHeaderBlock : IndentedBlockElab := fun headerSent childTacs => do
  let some goal := readHeader? (← getEnv) headerSent (fun
    | .prove goal _ => some goal
    | _ => none) | return ()
  elabIndentedSection headerSent goal childTacs

/-- Steps that are indented under a sentence that has no use for them: report the first one, and
carry on as if they were not indented. -/
def elabStrayIndent (headerSent : Syntax) (childTacs : Array Syntax)
    (message := "This line is indented as if it were part of the step above. " ++
      "Align it with the other steps.") : TacticM Unit := do
  withTacticInfoContext headerSent (elabSentWithRecovery headerSent headerSent[0])
  if let some first := childTacs[0]? then logStepErrorAt first message
  for child in childTacs do evalTactic child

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
      return if ← withRef headerSent (againForGranted headerSent[0] run) then none else some e
  if let some e := failure? then logStepErrorAt headerSent e.toMessageData

/-- Tactic elaborator for a single English sentence (or any registered indented section). -/
@[tactic dtSentence] def elabDtSentence : Tactic := fun stx => do
  if stx.getNumArgs == 2 && stx[0].isOfKind ``dsSentence then
    let headerSent := stx[0]
    let childTacs := stx[1].getArgs
    if let some (_, handler) := findIndentedSectionHandler? (← getEnv) headerSent[0] then
      runSectionHandler headerSent handler childTacs
      return ()
    elabStrayIndent headerSent childTacs
    return ()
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
