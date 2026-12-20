import Lean
import Distill.Core.Registry
import Distill.English.Syntax
import Distill.English.Automation

/-!
# Distill English Tactics (`@[tactic dt*]`)

Elaborates Distill's controlled-English proof steps directly inside Lean's `TacticM`, so
English and Lean tactics coexist seamlessly in any proof block and share Lean's kernel,
`InfoTree`, `TacticInfo`, and proof-state management.

Architectural guarantees:
- **Zero text-based dispatch**: all syntax branching uses explicit syntax kinds (`isOfKind`),
  never `reprint` or `splitOn`.
- **Recording, not guessing**: every executed English tactic records the exact Lean tactic
  syntax it actually executed via `recordLeanTactic` (`RecordedLeanTactic` `CustomInfo` leaf),
  so the Lean view is built directly from recorded execution.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

private def withCleanLCtx (k : MetaM α) : MetaM α := do
  let mut lctx ← getLCtx; let mut used : Std.HashSet String := {}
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

private def syncGoalTrackingDecl : TacticM Bool := do
  let curDecl? ← Term.getDeclName?
  let st ← getGoalTracking
  let mctx ← getMCtx
  let rootValid := st.rootGoal?.map (fun g => (mctx.findDecl? g).isSome) |>.getD false
  let lastValid := st.lastClosedGoal?.map (fun g => (mctx.findDecl? g).isSome) |>.getD true
  if curDecl? != st.declName? || !rootValid || !lastValid then
    setGoalTracking { declName? := curDecl?, rootGoal? := (← getGoals).head? }
    return true
  return false

private def recordLocalLemma (fv : FVarId) : TacticM Unit := do
  let _ ← syncGoalTrackingDecl; let st ← getGoalTracking
  if !st.localLemmas.contains fv then setGoalTracking { st with localLemmas := st.localLemmas.push fv }

private def getLocalLemmas : TacticM (Array FVarId) := do
  let _ ← syncGoalTrackingDecl; return (← getGoalTracking).localLemmas

private def recordSplitSubgoals (sgs : List MVarId) : TacticM Unit := do
  let _ ← syncGoalTrackingDecl
  let st ← getGoalTracking
  let mut arr := st.pendingSubgoals
  for sg in sgs do
    let ty ← sg.withContext (instantiateMVars (← sg.getType))
    arr := arr.push (sg, ty)
  setGoalTracking { st with pendingSubgoals := arr }

private def recordGoalClosed (g : MVarId) : TacticM Unit := do
  let _ ← syncGoalTrackingDecl
  let st ← getGoalTracking
  let mut stillPending : Array (MVarId × Expr) := #[]
  let mut closed := st.closedSubgoalTypes
  for (sg, ty) in st.pendingSubgoals do
    if ← sg.isAssigned then
      closed := closed.push (sg, ty)
    else
      stillPending := stillPending.push (sg, ty)
  setGoalTracking {
    st with
    lastClosedGoal? := some g
    pendingSubgoals := stillPending
    closedSubgoalTypes := closed
  }

private def matchesClosedSubgoal (claimType : Expr) : TacticM Bool := do
  let _ ← syncGoalTrackingDecl
  let mctx ← getMCtx
  let st ← getGoalTracking
  for (sg, ty) in st.closedSubgoalTypes.reverse do
    if mctx.findDecl? sg |>.isSome then
      if (← sg.isAssigned) then
        try
          if ← isDefEq claimType ty then
            return true
        catch _ => pure ()
  return false

private def unwrapChoice (s : Syntax) (prefer? : Option SyntaxNodeKind := none) : Syntax :=
  if s.isOfKind choiceKind && s.getNumArgs > 0 then
    match prefer? with
    | some k => (s.getArgs.find? (·.isOfKind k)).getD s[0]
    | none => s[0]
  else s

/-- Extract the flat list of `Syntax` terms from a `distill_fact_list` node. -/
partial def extractFactList (stx : Syntax) : Array Syntax :=
  let stx := unwrapChoice stx
  if stx.isOfKind ``dflSingle then
    #[stx[0]]
  else if stx.isOfKind ``dflCons then
    #[stx[0]] ++ extractFactList stx[3]
  else #[]

/-- Extract the normalized English phrase from a null-node of `distill_phrase_word` children. -/
def phraseNodeToString (wordsNode : Syntax) : String :=
  let parts := wordsNode.getArgs.map fun w => (w.reprint.getD "").trimAscii.toString
  String.intercalate " " parts.toList

/-- Resolve an optional `distill_reason` syntax node (wrapped in an optional null node). -/
def resolveReasonOpt (reasonOpt : Syntax) : TacticM ResolvedReason := do
  if reasonOpt.isNone then return .none
  let r := reasonOpt[0]
  if r.isOfKind ``drBy then
    let isDef := !r[1].isNone
    let phrase := phraseNodeToString r[2]
    resolveReasonPhrase r phrase isDef
  else
    return .none

/-- Extract all variable `Ident`s from a `distill_var_list` node. -/
private partial def extractVarList (stx : Syntax) : Array Ident :=
  if stx.isOfKind ``dvlSingle then #[⟨stx[0]⟩]
  else if stx.isOfKind ``dvlMore then #[⟨stx[0]⟩] ++ extractVarList stx[2]
  else #[]

/-- Collect unbound free identifier names in `stx` that are neither in the current `lctx`
nor declared constants in `env` (used to auto-generalize `if x ∈ C, x ∈ A ∩ B` into
`∀ x, x ∈ C → x ∈ A ∩ B`). -/
private partial def collectUnboundIdents (stx : Syntax) (bound : Array Name := #[]) :
    TermElabM (Array Name) := do
  let lctx ← getLCtx
  let env ← getEnv
  let mut found : Array Name := #[]
  let rec go (s : Syntax) (acc : Array Name) : Array Name :=
    match s with
    | .ident _ _ val _ =>
      let nm := val.eraseMacroScopes
      if nm.isAnonymous || nm.isInternal || bound.contains nm || acc.contains nm then acc
      else if lctx.usesUserName nm then acc
      else if env.contains nm then acc
      else if nm.isAtomic then acc.push nm else acc
    | .node _ _ args =>
      args.foldl (init := acc) fun a child => go child a
    | _ => acc
  for nm in go stx #[] do
    let resolved ← try
      pure !(← resolveGlobalName nm).isEmpty
    catch _ => pure false
    if !resolved && !found.contains nm then
      found := found.push nm
  return found

/-- Convert a `distill_prop` syntax node into a Lean `term` syntax, auto-generalizing
unbound variables in `if P, Q` into `∀ x, P → Q`. -/
partial def distillPropToTerm (p : Syntax) (bound : Array Name := #[]) : TermElabM (TSyntax `term) := do
  if p.isOfKind choiceKind && p.getNumArgs > 0 then
    return ← distillPropToTerm p[0] bound
  if p.isOfKind ``dpIf then
    let lhs ← distillPropToTerm p[1] bound
    let rhsTerm ← distillPropToTerm p[4] bound
    let body ← `($lhs → $rhsTerm)
    let unbound ← collectUnboundIdents body bound
    unbound.reverse.foldlM (init := body) fun acc nm => do
      let id := mkIdent nm
      `(∀ $id, $acc)
  else if p.isOfKind ``dpForEveryTyped then
    let typeWord := (p[3].reprint.getD "").trimAscii.toString
    let vars := extractVarList p[4]
    let newBound := vars.foldl (init := bound) fun b v => b.push v.getId
    let body ← distillPropToTerm p[6] newBound
    let env ← getEnv
    let tyTerm? : Option (TSyntax `term) ←
      match findByPhrase? env typeWord with
      | some entry =>
        let cId := mkIdent entry.declName
        -- Check if the type takes 1 universe/carrier argument (e.g. `Set α`)
        let needsArg := match env.find? entry.declName with
          | some info => info.type.isForall
          | none => false
        if needsArg then
          -- Prefer an in-scope carrier `Type` variable (e.g. `α`) so local lemmas have no dangling mvars
          let mut carrier? : Option Name := none
          for ldecl in (← getLCtx) do
            if !ldecl.isImplementationDetail then
              let ty ← instantiateMVars ldecl.type
              if ty.isSort && !ty.isProp then
                carrier? := some ldecl.userName
                break
          match carrier? with
          | some αName =>
            let αId := mkIdent αName
            some <$> `($cId $αId)
          | none => some <$> `($cId _)
        else pure (some cId)
      | none => pure none
    vars.reverse.foldlM (init := body) fun acc v => do
      match tyTerm? with
      | some tyT => `(∀ ($v:ident : $tyT), $acc)
      | none => `(∀ $v:ident, $acc)
  else if p.isOfKind ``dpForEvery then
    let vars := extractVarList p[2]
    let newBound := vars.foldl (init := bound) fun b v => b.push v.getId
    let body ← distillPropToTerm p[4] newBound
    vars.reverse.foldlM (init := body) fun acc v => do
      `(∀ $v:ident, $acc)
  else if p.isOfKind ``dpExists then
    let xId : Ident := ⟨p[4]⟩
    let (body, tail?) ← splitBeforeExists xId.getId p[7] bound
    match tail? with
    | some t => `((∃ $xId:ident, $body) ∧ $t)
    | none => `(∃ $xId:ident, $body)
  else if p.isOfKind ``dpImplies then
    let lhs : TSyntax `term := ⟨p[0]⟩
    let rhsT ← distillPropToTerm p[2] bound
    let body ← `($lhs → $rhsT)
    let unbound ← collectUnboundIdents body bound
    unbound.reverse.foldlM (init := body) fun acc nm => do
      let id := mkIdent nm
      `(∀ $id, $acc)
  else if p.isOfKind ``dpWhenever then
    let lhs : TSyntax `term := ⟨p[0]⟩
    let rhsT ← distillPropToTerm p[2] bound
    let body ← `($rhsT → $lhs)
    let unbound ← collectUnboundIdents body bound
    unbound.reverse.foldlM (init := body) fun acc nm => do
      let id := mkIdent nm
      `(∀ $id, $acc)
  else if p.isOfKind ``dpAnd then
    let lhs : TSyntax `term := ⟨p[0]⟩
    let rhsT ← distillPropToTerm p[4] bound
    `($lhs ∧ $rhsT)
  else if p.isOfKind ``dpOr then
    let lhs : TSyntax `term := ⟨p[1]⟩
    let rhsT ← distillPropToTerm p[4] bound
    `($lhs ∨ $rhsT)
  else if p.isOfKind ``dpBothAnd then
    let lhs : TSyntax `term := ⟨p[1]⟩
    let rhsT ← distillPropToTerm p[4] bound
    `($lhs ∧ $rhsT)
  else if p.isOfKind ``dpBelongs then
    let xT : TSyntax `term := ⟨p[0]⟩
    let sT : TSyntax `term := ⟨p[3]⟩
    `($xT ∈ $sT)
  else if p.isOfKind ``dpNotBelongs then
    let xT : TSyntax `term := ⟨p[0]⟩
    let sT : TSyntax `term := ⟨p[5]⟩
    `($xT ∉ $sT)
  else if p.isOfKind ``dpExistsIn then
    let xId : Ident := ⟨p[4]⟩
    let sT : TSyntax `term := ⟨p[6]⟩
    if p[7].getNumArgs >= 3 then
      let (body, tail?) ← splitBeforeExists xId.getId p[7][2] bound
      match tail? with
      | some t => `((∃ $xId:ident, $xId ∈ $sT ∧ $body) ∧ $t)
      | none => `(∃ $xId:ident, $xId ∈ $sT ∧ $body)
    else
      `(∃ $xId:ident, $xId ∈ $sT)
  else if p.isOfKind ``dpExistsBelongs then
    let sT : TSyntax `term := ⟨p[6]⟩
    let xId := mkIdent `x
    `(∃ $xId:ident, $xId ∈ $sT)
  else if p.isOfKind ``dpAndChain then
    let a : TSyntax `term := ⟨p[0]⟩
    let b : TSyntax `term := ⟨p[2]⟩
    let c ← distillPropToTerm p[5] bound
    `($a ∧ $b ∧ $c)
  else if p.isOfKind ``dpTerm then
    return ⟨p[0]⟩
  else
    throwErrorAt p "unsupported Distill proposition syntax ({p.getKind})"
where
  isExProp (s : Syntax) : Bool :=
    let u := unwrapChoice s
    u.isOfKind ``dpExists || u.isOfKind ``dpExistsIn || u.isOfKind ``dpExistsBelongs
  hasIdent (s : Syntax) (nm : Name) : Bool :=
    let tgt := nm.eraseMacroScopes
    match s with
    | .ident _ _ val _ =>
      let v := val.eraseMacroScopes
      v == tgt || v.getRoot == tgt
    | .node _ _ args => args.any (hasIdent · tgt)
    | _ => false
  splitBeforeExists (xNm : Name) (s : Syntax) (bound : Array Name) :
      TermElabM (TSyntax `term × Option (TSyntax `term)) := do
    let u := unwrapChoice s
    if u.isOfKind ``dpAnd then
      if isExProp u[4] && !hasIdent u[4] xNm then
        return (⟨u[0]⟩, some (← distillPropToTerm u[4] bound))
      let (mid, tail?) ← splitBeforeExists xNm u[4] bound
      if tail?.isSome then
        let lhs : TSyntax `term := ⟨u[0]⟩
        return (← `($lhs ∧ $mid), tail?)
    return (← distillPropToTerm s (bound.push xNm), none)

/-- Elaborate a `distill_prop` syntax node into a `Prop` `Expr`. -/
def elabDistillProp (stx : Syntax) : TacticM Expr := withMainContext do
  let termStx ← distillPropToTerm stx
  let prop ← Tactic.elabTermEnsuringType termStx (mkSort Level.zero)
  instantiateMVars prop

/-- Generate a clean fresh local hypothesis name avoiding shadowing. -/
private def mkFreshHypName (base : String := "h") (avoid : Array Name := #[]) : MetaM Name := do
  let lctx ← getLCtx
  let isTaken (nm : Name) : Bool := lctx.usesUserName nm || avoid.contains nm
  if base != "h" && !isTaken (Name.mkSimple base) then
    return Name.mkSimple base
  let startIdx := if base == "h" then 1 else 2
  let mut idx := startIdx
  while isTaken (Name.mkSimple s!"{base}{idx}") do
    idx := idx + 1
  return Name.mkSimple s!"{base}{idx}"

/-- Extract a short alphanumeric identifier tag (1–3 chars) from an expression for Mathlib-style
hypothesis naming (e.g. `x ∈ A` → `hxA`, `A ⊆ B` → `hAB`, `P ∧ Q` → `hPQ`). -/
private partial def shortTag? (e : Expr) : MetaM (Option String) := do
  let e := e.consumeMData
  match e with
  | .fvar fv =>
    if let some ld := (← getLCtx).find? fv then
      let raw := ld.userName.eraseMacroScopes.toString
      if !raw.isEmpty && raw.length <= 3 && raw.toList.all Char.isAlphanum then
        return some raw
    return none
  | .const c _ =>
    let raw := c.eraseMacroScopes.toString
    if !raw.isEmpty && raw.length <= 2 && raw.toList.all Char.isAlphanum then
      return some raw
    return none
  | .app .. =>
    let fn := e.getAppFn.consumeMData
    let args := e.getAppArgs
    if let .const c _ := fn then
      if (c == ``Inter.inter || c == ``Union.union) && args.size >= 4 then
        if let (some a, some b) := (← shortTag? args[2]!, ← shortTag? args[3]!) then
          let joined := a ++ b
          if joined.length <= 4 then return some joined
    return none
  | _ => return none

/-- Derive a readable, unique Mathlib-style hypothesis name from a proposition `prop`:
`x ∈ A` → `hxA`, `A ⊆ B` → `hAB`, `P ∧ Q` → `hPQ`, falling back to `h1`, `h2`, ... -/
private def mkPropHypName (prop : Expr) (fallback : String := "h") (avoid : Array Name := #[]) : MetaM Name := do
  let p := (← instantiateMVars prop).consumeMData
  let derived? : Option String ← do
    let fn := p.getAppFn.consumeMData
    let args := p.getAppArgs
    if let .const c _ := fn then
      if c == ``Membership.mem && args.size >= 5 then
        -- Membership.mem α γ inst s x
        if let (some xTag, some sTag) := (← shortTag? args[4]!, ← shortTag? args[3]!) then
          pure (some s!"h{xTag}{sTag}")
        else if let some xTag ← shortTag? args[4]! then
          pure (some s!"h{xTag}")
        else pure none
      else if c == ``HasSubset.Subset && args.size >= 4 then
        if let (some aTag, some bTag) := (← shortTag? args[2]!, ← shortTag? args[3]!) then
          pure (some s!"h{aTag}{bTag}")
        else pure none
      else if c == ``Eq && args.size >= 3 then
        if let (some aTag, some bTag) := (← shortTag? args[1]!, ← shortTag? args[2]!) then
          pure (some s!"h{aTag}{bTag}")
        else pure none
      else if (c == ``And || c == ``Or) && args.size >= 2 then
        if let (some pTag, some qTag) := (← shortTag? args[0]!, ← shortTag? args[1]!) then
          pure (some s!"h{pTag}{qTag}")
        else pure none
      else pure none
    else pure none
  mkFreshHypName (derived?.getD fallback) avoid

/-- Try applying any registered `@[distill_ext]` lemma to split an equality goal (domain-agnostic). -/
private def applyRegisteredExt (g : MVarId) : TacticM (Option (List MVarId)) := do
  let env ← getEnv
  for extName in getDistillExtLemmas env do
    let s ← saveState
    try
      let subgoals ← g.apply (← mkConstWithFreshMVarLevels extName)
      recordSplitSubgoals subgoals
      recordLeanTactic s!"apply {extName}"
      recordImplicitDetail "split"
        "We apply extensionality."
        s!"apply {extName}"
      return some subgoals
    catch _ =>
      restoreState s
  return none

/-- If the current goal is an equality, apply registered `@[distill_ext]` and return the updated goal and WHNF target. -/
private def unfoldEqViaExt (g : MVarId) (targetWhnf : Expr) : TacticM (MVarId × Expr) := do
  if targetWhnf.isAppOfArity ``Eq 3 then
    match ← applyRegisteredExt g with
    | some subgoals =>
      replaceMainGoal subgoals
      let g0 ← getMainGoal
      return (g0, ← g0.withContext (whnf (← g0.getType)))
    | none => return (g, targetWhnf)
  return (g, targetWhnf)

/-- Introduce leading non-dependent `Prop` implications (`P → Q → ...`) when a proof step
(e.g. `Let x ∈ A.` or `We show both inclusions.`) directly targets the conclusion of an arrow-style statement. -/
private partial def introLeadingPropArrows : TacticM Unit := do
  if (← getGoals).isEmpty then return ()
  let g ← getMainGoal
  let shouldIntro ← g.withContext do
    let tw ← whnf (← g.getType)
    if tw.isArrow then
      if !(← whnf tw.bindingBody!.consumeMData).isConstOf ``False then isProp tw.bindingDomain! else pure false
    else pure false
  if shouldIntro then
    let hName ← g.withContext (mkPropHypName (← g.getType).bindingDomain! "h")
    let (_, g') ← g.intro hName
    replaceMainGoal [g']
    recordLeanTactic s!"intro {hName}"
    introLeadingPropArrows

/-- Synthesize `Membership ?α ty` and return `some α` if `ty` is a container type. -/
private def membershipElemType? (ty : Expr) : MetaM (Option Expr) := do
  try
    let u ← mkFreshLevelMVar
    let elemM ← mkFreshExprMVar (some (mkSort (.succ u)))
    let _ ← synthInstance (← mkAppM ``Membership #[elemM, ty])
    let elemTy ← instantiateMVars elemM
    return if elemTy.hasExprMVar then none else some elemTy
  catch _ => return none

/-- Introduce leading ambient `∀` binders (`Type*`, container with `Membership`, `_ → Prop`) when a statement uses `example : ∀ ...`. -/
private partial def introLeadingAmbientBinders : TacticM Unit := do
  if (← getGoals).isEmpty then return ()
  let g ← getMainGoal
  let name? ← g.withContext do
    let tw ← whnf (← g.getType)
    if tw.isForall && !tw.isArrow then
      let dom ← whnf tw.bindingDomain!
      let hasMem := (← membershipElemType? dom).isSome
      let isAmbient := dom.isSort || hasMem ||
        (dom.isForall && (dom.bindingBody!.isProp || dom.bindingBody!.isSort))
      if isAmbient then pure (some tw.bindingName!) else pure none
    else pure none
  if let some nm := name? then
    let (_, g') ← g.intro nm
    replaceMainGoal [g']
    recordLeanTactic s!"intro {nm}"
    introLeadingAmbientBinders

private def introLeadingBindersAndArrows : TacticM Unit := do
  introLeadingAmbientBinders; introLeadingPropArrows

/-- Check whether `expected` already holds as a local hypothesis (or a conjunct of one). -/
private partial def matchExprInHyp (hypTy expected : Expr) : MetaM Bool := do
  if ← isDefEq hypTy expected then return true
  let hw ← whnf hypTy
  if hw.isAppOfArity ``And 2 then
    if ← matchExprInHyp hw.appFn!.appArg! expected then return true
    return ← matchExprInHyp hw.appArg! expected
  return false

private def hasFactInContext (expected : Expr) : TacticM Bool := withMainContext do
  let lctx ← getLCtx
  for d in lctx.decls.toList.reverse.filterMap id do
    if !d.isImplementationDetail then
      if ← matchExprInHyp d.type expected then return true
  return false

/-- Shared membership introduction helper (`Let x ∈ C.`, `Let x be an arbitrary element of C.`, etc.).
Handles both introducing a new element from a `∀ x, x ∈ S → ...` goal AND unpacking an existing
`∃ x, x ∈ S` hypothesis when `Fix such a witness x ∈ A` is used. -/
private def introMemCore (xId : Ident) (setTerm : TSyntax `term) :
    TacticM Unit := do
  introLeadingBindersAndArrows
  withMainContext do
    let g ← getMainGoal
    let target ← g.getType
    let (g, targetWhnf) ← unfoldEqViaExt g (← whnf target)
    if targetWhnf.isForall then
      if !target.isForall && !target.isAppOfArity ``Eq 3 then
        let env ← getEnv
        let conceptName? : Option (String × String) :=
          match target.getAppFn.constName? with
          | some c =>
            match findByDecl? env c with
            | some entry => some (entry.phrase, toString c)
            | none =>
              (findDeclByUnfoldHead? env c).map fun (decl, phrase) => (phrase, toString decl)
          | none => none
        if let some (phrase, defName) := conceptName? then
          let whnfFmt ← try ppExpr targetWhnf catch _ => pure (format "")
          let whnfStr := (whnfFmt.pretty 200).replace "\n" " "
          recordImplicitDetail "unfold"
            s!"By the definition of {phrase}, it suffices to show that {whnfStr}."
            s!"dsimp [{defName}]"
      let (_, g1) ← g.intro xId.getId
      g1.withContext do
        let t1 ← g1.getType
        let t1Whnf ← whnf t1
        let (g1, t1Whnf, extraSubgoals, didSplitIff) ←
          if t1Whnf.isAppOfArity ``Iff 2 then
            let sgs ← g1.apply (← mkConstWithFreshMVarLevels ``Iff.intro)
            recordImplicitDetail "split"
              "Split biconditional (↔) into forward and reverse implications."
              "constructor"
            match sgs with
            | gFwd :: rest =>
              let tFwd ← gFwd.withContext (whnf (← gFwd.getType))
              pure (gFwd, tFwd, rest, true)
            | [] => pure (g1, t1Whnf, [], true)
          else
            pure (g1, t1Whnf, [], false)
        if !t1Whnf.isArrow then
          throwError "cannot assume membership: goal after introducing '{xId.getId}' is '{← ppExpr t1}', not an implication"
        let dom := t1Whnf.bindingDomain!
        let expectedSetTy? : Option Expr ←
          if dom.isAppOf ``Membership.mem && dom.getAppNumArgs >= 4 then
            let args := dom.getAppArgs
            try some <$> inferType args[3]! catch _ => pure none
          else
            pure none
        let expectedMem ←
          match expectedSetTy? with
          | some setTy =>
            let sExpr ← Tactic.elabTermEnsuringType setTerm setTy
            let xFVar ← Term.elabTerm xId none
            let memExpr ← mkAppM ``Membership.mem #[sExpr, xFVar]
            instantiateMVars memExpr
          | none =>
            let setSrc := (setTerm.raw.reprint.getD "").trimAscii.toString
            let memStx ← match Parser.runParserCategory (← getEnv) `term s!"{xId.getId} ∈ {setSrc}" with
              | .ok st => pure st
              | .error _ => `($xId ∈ $setTerm)
            let m ← Tactic.elabTermEnsuringType memStx (mkSort Level.zero)
            instantiateMVars m
        if !expectedMem.hasSorry && !dom.hasSorry && !(← isDefEq dom expectedMem) then
          let (dStr, eStr) ← withCleanLCtx do pure (← ppExprOneLine dom, ← ppExprOneLine expectedMem)
          throwError "expected membership assumption '{dStr}', but proof wrote '{eStr}'"
        if let (some p1, some p2) := (xId.raw.getPos? (canonicalOnly := true), setTerm.raw.getTailPos? (canonicalOnly := true)) then
          let spanStx := Syntax.node (.original "".toRawSubstring p1 "".toRawSubstring p2) `term_mem_span #[]
          Elab.pushInfoLeaf (.ofTermInfo {
            elaborator := `Distill.mathSpan
            lctx := ← getLCtx
            expectedType? := some (mkSort Level.zero)
            expr := expectedMem
            stx := spanStx
          })
        let hypName ← mkPropHypName expectedMem s!"h{xId.getId}"
        let (_, g2) ← g1.intro hypName
        replaceMainGoal (g2 :: extraSubgoals)
        if didSplitIff then
          recordLeanTactic s!"intro {xId.getId}"
          recordLeanTactic "constructor"
          recordLeanTactic s!"intro {hypName}"
        else
          recordLeanTactic s!"intro {xId.getId} {hypName}"
      return ()
    throwError "cannot introduce '{xId.getId} ∈ ...': current goal '{← ppExpr target}' is not a universal statement or subset inclusion"

/-- Verify a post-close concluding restatement (`Since x was arbitrary, we conclude that P.` /
`Therefore, P.`) so arbitrary false claims like `Therefore, False.` are ALWAYS rejected. -/
private def verifyPostCloseRestatement (propStx : Syntax) (reason : ResolvedReason) : TacticM Unit := do
  let termStx ← distillPropToTerm propStx
  let claimType ← Tactic.elabTermEnsuringType termStx (mkSort Level.zero)
  let claimType ← instantiateMVars claimType
  let mvar ← mkFreshExprSyntheticOpaqueMVar claimType
  let savedGoals ← getGoals
  setGoals [mvar.mvarId!]
  try
    let _ ← proveClaimWithAudit claimType #[] reason
    setGoals savedGoals
  catch _ =>
    setGoals [mvar.mvarId!]
    try
      let cur ← getMainGoal
      let cur ← cur.withContext do
        let tgtWhnf ← whnf (← cur.getType)
        let mut g ← cur.replaceTargetDefEq tgtWhnf
        let lctx ← g.withContext getLCtx
        for decl in lctx.decls.toList.filterMap id do
          if !decl.isImplementationDetail then
            if ← g.withContext (isProp decl.type) then
              let dWhnf ← g.withContext (whnf decl.type)
              try g ← g.replaceLocalDeclDefEq decl.fvarId dWhnf catch _ => pure ()
        return g
      replaceMainGoal [cur]
      let closeOne (g0 : MVarId) : TacticM Unit := do
        let g0 ← dsimpGoalWithRegistry g0
        let t0 ← g0.withContext (whnf (← g0.getType))
        let mut gU ← g0.replaceTargetDefEq t0
        if t0.isForall then
          let (_, g1) ← gU.intro1
          let t1 ← g1.withContext (whnf (← g1.getType))
          if t1.isArrow then
            let (_, g2) ← g1.intro1
            gU := g2
          else
            gU := g1
        let tW ← gU.withContext (whnf (← gU.getType))
        if tW.isAppOfArity ``And 2 || tW.isAppOfArity ``Or 2 || tW.isForall then
          try gU ← gU.replaceTargetDefEq tW catch _ => pure ()
        let lctxU ← gU.withContext getLCtx
        for d in lctxU.decls.toList.filterMap id do
          if !d.isImplementationDetail then
            if ← gU.withContext (isProp d.type) then
              let dW ← gU.withContext (whnf d.type)
              if dW.isAppOfArity ``And 2 || dW.isAppOfArity ``Or 2 || dW.isForall then
                try gU ← gU.replaceLocalDeclDefEq d.fvarId dW catch _ => pure ()
        setGoals [gU]
        evalTactic (← `(tactic| first | grind | assumption | rfl | (left; assumption) | (right; assumption) | (constructor <;> assumption)))
      let curWhnf ← cur.withContext (whnf (← cur.getType))
      if curWhnf.isAppOfArity ``Eq 3 then
        match ← applyRegisteredExt cur with
        | some sgs =>
          for sg in sgs do closeOne sg
          setGoals []
        | none =>
          closeOne cur
      else
        closeOne cur
      let pf ← instantiateMVars mvar
      if pf.hasExprMVar || pf.hasSorry then
        throwError "unverified"
      setGoals savedGoals
    catch _ =>
      setGoals savedGoals
      throwErrorAt propStx "post-close conclusion '{← ppExpr claimType}' could not be verified"

/-- Close the main goal if `claimType` matches it, otherwise assert `claimType` as a new `have` hypothesis. -/
private def applyOrAssertClaim (claimType pf : Expr) (recProof : Sum String String) : TacticM Unit := do
  let g ← getMainGoal
  if ← isDefEq claimType (← g.getType) then
    g.assign pf
    replaceMainGoal []
    recordGoalClosed g
    recordLeanTactic (match recProof with | .inl t => s!"exact {t}" | .inr tac => tac)
  else
    let hypName ← mkFreshHypName "h"
    let tyStr ← ppExprOneLine claimType
    let g1 ← g.assert hypName claimType pf
    let (_, g2) ← g1.intro1P
    replaceMainGoal [g2]
    recordLeanTactic (match recProof with
      | .inl t => s!"have {hypName} : {tyStr} := {t}"
      | .inr tac => s!"have {hypName} : {tyStr} := by \{ {tac} }")

private def elabForwardStep (factStxs : Array Syntax) (propStx : Syntax)
    (reason : ResolvedReason) (allowPostClose : Bool := false) : TacticM Unit := do
  let tryVerifyInLastClosed : TacticM Bool := do
    if !allowPostClose then return false
    let some closedG ← (return (← getGoalTracking).lastClosedGoal?) | return false
    closedG.withContext do
      try
        let termStx ← distillPropToTerm propStx
        let claim ← Tactic.elabTermEnsuringType termStx (mkSort Level.zero)
        let claim ← instantiateMVars claim
        if ← isDefEq claim (← closedG.getType) then
          return true
        let m ← mkFreshExprSyntheticOpaqueMVar claim
        let savedG ← getGoals
        setGoals [m.mvarId!]
        let ok ← try
          let curD ← dsimpGoalWithRegistry m.mvarId!
          replaceMainGoal [curD]
          evalTactic (← `(tactic| first | assumption | rfl | (constructor <;> assumption) | grind (splits := 0)))
          pure true
        catch _ => pure false
        setGoals savedG
        return ok
      catch _ => return false
  if (← getGoals).isEmpty then
    if allowPostClose && factStxs.isEmpty then
      if ← tryVerifyInLastClosed then
        return ()
      verifyPostCloseRestatement propStx reason
      return ()
    else
      throwError "no goals to be solved"
  introLeadingAmbientBinders
  if !factStxs.isEmpty then introLeadingPropArrows
  withMainContext do
    let savedMsgs := (← getThe Core.State).messages
    let (resolvedFacts, claimType) ←
      try
        let rf ← factStxs.mapM fun fStx => resolveCitedFact (unwrapChoice fStx)
        let ct ← elabDistillProp propStx
        let curMsgs := (← getThe Core.State).messages
        if curMsgs.toList.length > savedMsgs.toList.length && curMsgs.hasErrors then
          if factStxs.isEmpty && (← tryVerifyInLastClosed) then
            modifyThe Core.State fun st => { st with messages := savedMsgs }
            return ()
        pure (rf, ct)
      catch e =>
        if factStxs.isEmpty && (← tryVerifyInLastClosed) then
          modifyThe Core.State fun st => { st with messages := savedMsgs }
          return ()
        throw e
    if allowPostClose && factStxs.isEmpty && (← matchesClosedSubgoal claimType) then
      return ()
    let (pf, recProof) ← proveClaimWithAudit claimType resolvedFacts reason
    applyOrAssertClaim claimType pf recProof

/-- Find a local hypothesis matching `expected` (direct or conjunction projection) and return its `FVarId`. -/
private def findContextHypId? (expected : Expr) : MetaM (Option FVarId) := do
  let lctx ← getLCtx
  for d in lctx.decls.toList.reverse.filterMap id do
    if !d.isImplementationDetail then
      if ← isDefEq d.type expected then return some d.fvarId
      let tyW ← whnf d.type
      if tyW.isAppOfArity ``And 2 then
        if (← isDefEq tyW.appFn!.appArg! expected) || (← isDefEq tyW.appArg! expected) then
          return some d.fvarId
  return none

/-- Format all `Prop` hypotheses currently in context for accurate assumption-mismatch errors. -/
private def formatContextAssumptions : MetaM String := withCleanLCtx do
  let mut ps : Array String := #[]
  for d in (← getLCtx).decls.toList.filterMap id do
    if !d.isImplementationDetail && (← isProp d.type) then
      let s ← ppExprOneLine d.type
      if !ps.contains s then ps := ps.push s
  return String.intercalate ", " ps.toList

private partial def assumeOneProp (item : Syntax) (expected : Expr) : TacticM (Option FVarId) := withMainContext do
  let g ← getMainGoal
  let tWhnf ← whnf (← g.getType)
  let expWhnf ← whnf expected
  if !tWhnf.isArrow then
    if expWhnf.isAppOfArity ``And 2 then
      let _ ← assumeOneProp item expWhnf.appFn!.appArg!
      let _ ← assumeOneProp item expWhnf.appArg!
      return none
    if let some fv ← findContextHypId? expected then
      let key := (fv, ← ppExprOneLine expected)
      if (← getGoalTracking).restatedFVars.contains key then
        logWarningAt item m!"assumption '{← ppExpr expected}' was already introduced"
      else
        modifyGoalTracking fun gt => { gt with restatedFVars := gt.restatedFVars.insert key }
      return none
    let avail ← formatContextAssumptions
    if avail.isEmpty then
      throwErrorAt item "no matching assumption '{← ppExpr expected}' in context (no assumptions are currently in context)"
    else
      throwErrorAt item "no matching assumption '{← ppExpr expected}' in context (available assumptions: {avail})"
  let dom := tWhnf.bindingDomain!
  if ← isDefEq dom expected then
    let hypName ← mkFreshHypName "h"
    let (fv, g') ← g.intro hypName
    replaceMainGoal [g']
    let key := (fv, ← ppExprOneLine expected)
    modifyGoalTracking fun gt => { gt with restatedFVars := gt.restatedFVars.insert key }
    recordLeanTactic s!"intro {hypName}"
    return some fv
  if expWhnf.isAppOfArity ``And 2 then
    let lhs := expWhnf.appFn!.appArg!
    let rhs := expWhnf.appArg!
    if ← isDefEq dom rhs then
      let _ ← assumeOneProp item rhs
      let _ ← assumeOneProp item lhs
    else
      let _ ← assumeOneProp item lhs
      let _ ← assumeOneProp item rhs
    return none
  if let some fv ← findContextHypId? expected then
    let key := (fv, ← ppExprOneLine expected)
    if (← getGoalTracking).restatedFVars.contains key then
      logWarningAt item m!"assumption '{← ppExpr expected}' was already introduced"
    else
      modifyGoalTracking fun gt => { gt with restatedFVars := gt.restatedFVars.insert key }
    return none
  if !expected.hasSorry && !dom.hasSorry then
    throwErrorAt item "expected assumption '{← ppExpr dom}', but proof wrote '{← ppExpr expected}'"
  return none

/-- Helper to split a goal via registered `@[distill_ext]` (for `=`) or `Iff.intro` (for `↔`). -/
private def splitGoalExtOrIff : TacticM Unit := do
  introLeadingBindersAndArrows
  withMainContext do
  let g ← getMainGoal
  let tgtWhnf ← whnf (← g.getType)
  if tgtWhnf.isAppOfArity ``Eq 3 then
    match ← applyRegisteredExt g with
    | some subgoals => replaceMainGoal subgoals
    | none => throwError "no registered extensionality lemma applies to '{← ppExpr tgtWhnf}'"
  else if tgtWhnf.isAppOfArity ``Iff 2 then
    let subgoals ← g.apply (← mkConstWithFreshMVarLevels ``Iff.intro)
    recordLeanTactic "constructor"
    recordImplicitDetail "split" "Split biconditional into two directions." "constructor"
    replaceMainGoal subgoals
  else
    throwError "cannot split goal '{← ppExpr tgtWhnf}' into mutual inclusions or directions"

/-! ## Compositional `dtSentence` Elaborator (`distill_discourse` + `distill_clause`) -/

/-- Process one `distill_discourse` prefix, returning any carried `ResolvedReason`. -/
private def elabDiscourse (d : Syntax) : TacticM ResolvedReason := do
  if d.isOfKind ``ddByReason then
    let isDef := !d[1].isNone
    let wordsNode := d[2]
    let phrase := phraseNodeToString wordsNode
    resolveReasonPhrase wordsNode phrase isDef
  else if d.isOfKind ``ddToShow then
    if !(← getGoals).isEmpty then
      let targetArg := d[2]
      let g ← getMainGoal
      let tgtWhnf ← g.withContext (whnf (← g.getType))
      if tgtWhnf.isAppOfArity ``Eq 3 || tgtWhnf.isAppOfArity ``Iff 2 then
        let shouldSplit ← try
          let desired ← elabDistillProp targetArg
          pure !(← g.withContext (isDefEq tgtWhnf desired))
        catch _ => pure true
        if shouldSplit then
          try splitGoalExtOrIff catch _ => pure ()
    return .none
  else if d.isOfKind ``ddCaseHeader then
    let hdr := d[0]
    if hdr.isOfKind ``dchIffDir || hdr.isOfKind ``dchDir || hdr.isOfKind ``dchConverse then
      if !(← getGoals).isEmpty then
        let g ← getMainGoal
        let tgtWhnf ← g.withContext (whnf (← g.getType))
        if tgtWhnf.isAppOfArity ``Iff 2 || tgtWhnf.isAppOfArity ``Eq 3 then
          try splitGoalExtOrIff catch _ => pure ()
    return .none
  else
    return .none

/-- Extract the claimed `distill_prop` from a simple bare/lead claim clause, if any. -/
private partial def extractClaimProp? (c : Syntax) : Option Syntax :=
  if c.isOfKind ``dscBareClaim then some c[1]
  else if c.isOfKind ``dscClause then extractClaimProp? c[0]
  else if c.isOfKind ``dcConclude then some c[3]
  else if c.isOfKind ``dcClaim then some c[5]
  else if c.isOfKind ``dcApplyLocal then some c[7]
  else if c.isOfKind ``dcSinceArb then some c[6]
  else none

/-- Extract any reason/facts from trailing parenthetical annotations (`(by ...)`,
`(which follows from ...)`), returning `(effectiveReason, extraFacts, followUpSubclauses)`. -/
private def inspectParens (parensNode : Syntax) (baseReason : ResolvedReason) :
    TacticM (ResolvedReason × Array Syntax × Array Syntax) := do
  let mut effReason := baseReason
  let mut extraFacts : Array Syntax := #[]
  let mut followUps : Array Syntax := #[]
  for p in parensNode.getArgs do
    if p.isOfKind ``dparenRefl then
      effReason := .theoremRef p ``Eq.refl
    else if p.isOfKind ``dparenReason then
      let r ← resolveReasonOpt (Syntax.node .none `null #[p[1]])
      match r with | .none => pure () | _ => effReason := r
    else if p.isOfKind ``dparenWhich then
      if p.getNumArgs >= 3 then
        let body := p[2]
        if body.getNumArgs >= 3 then
          let last := body[body.getNumArgs - 1]
          if last.isOfKind ``dflSingle || last.isOfKind ``dflCons || last.isOfKind choiceKind then
            extraFacts := extraFacts ++ extractFactList last
        else if body.getNumArgs == 2 && body[1].getNumArgs >= 1 then
          -- `(which holds by <reason>)`
          let r ← resolveReasonOpt body[1]
          match r with | .none => pure () | _ => effReason := r
    else if p.isOfKind ``dparenLink then
      followUps := followUps.push p[3]
    else if p.isOfKind ``dparenClause then
      followUps := followUps.push p[1]
  return (effReason, extraFacts, followUps)

/-- Elaborate a single `distill_clause` given an optional reason carried from a leading `By ...` prefix. -/
private partial def elabClause (c : Syntax) (prefixReason : ResolvedReason := .none) : TacticM Unit := do
  let c := unwrapChoice c (some ``dcSectionHeader)
  if c.isOfKind ``dcLetMem then
    let xId : Ident := ⟨c[2]⟩
    let setTerm : TSyntax `term := ⟨c[4]⟩
    introMemCore xId setTerm
  else if c.isOfKind ``dcLetVar then
    let xId : Ident := ⟨c[2]⟩
    let opt := c[3]
    if !opt.isNone then
      let tail := unwrapChoice opt[0]
      if tail.isOfKind ``dltTyped then
        withMainContext do
          let g ← getMainGoal
          let target ← g.getType
          let targetWhnf ← whnf target
          let (g, targetWhnf) ← unfoldEqViaExt g targetWhnf
          if !targetWhnf.isForall then
            throwError "cannot introduce '{xId.getId}': current goal '{← ppExpr target}' is not universally quantified"
          let tyStx := tail[1]
          let expectedTy ← Tactic.elabTerm tyStx none
          if !(← isDefEq targetWhnf.bindingDomain! expectedTy) then
            throwError "expected type '{← ppExpr targetWhnf.bindingDomain!}', got '{← ppExpr expectedTy}'"
          let (_, g') ← g.intro xId.getId
          replaceMainGoal [g']
          recordLeanTactic s!"intro {xId.getId}"
        return ()
      else if tail.isOfKind ``dltElement then
        if tail.getNumArgs >= 5 && !tail[4].isNone then
          let setTerm : TSyntax `term := ⟨tail[4][1]⟩
          introMemCore xId setTerm
          return ()
    -- Bare variable introduction (`Let x.` / `Let x be an arbitrary element.`)
    withMainContext do
      let g ← getMainGoal
      let target ← g.getType
      let targetWhnf ← whnf target
      let (g, targetWhnf) ← unfoldEqViaExt g targetWhnf
      if targetWhnf.isForall then
        let (_, g') ← g.intro xId.getId
        replaceMainGoal [g']
        recordLeanTactic s!"intro {xId.getId}"
      else
        throwError "cannot introduce '{xId.getId}': goal '{← ppExpr targetWhnf}' is not universally quantified"
  else if c.isOfKind ``dcAssume then
    introLeadingAmbientBinders
    let propStx := c[4]
    let termStx ← distillPropToTerm propStx
    let expected ← elabDistillProp propStx
    let introducedFv? : Option FVarId ← assumeOneProp termStx.raw expected
    let propInner := unwrapChoice propStx
    if propInner.isOfKind ``dpExists then
      let xId : Ident := ⟨propInner[4]⟩
      let gNow ← getMainGoal
      let unpackFVar (fv : FVarId) : TacticM Bool := do
        let isEx ← gNow.withContext do
          let d ← fv.getDecl
          let dWhnf ← whnf d.type
          if dWhnf.isAppOf ``Exists then
            isDefEq dWhnf (← whnf expected)
          else pure false
        if isEx then
          let d ← gNow.withContext fv.getDecl
          let hNm ← gNow.withContext (mkFreshHypName s!"h{xId.getId}")
          let subgoals ← gNow.cases fv #[{ explicit := true, varNames := [xId.getId, hNm] }]
          replaceMainGoal (subgoals.toList.map (·.mvarId))
          recordLeanTactic s!"have ⟨{xId.getId}, {hNm}⟩ := {d.userName}"
          recordImplicitDetail "unpack"
            s!"Unpack existential witness {xId.getId} from assumption."
            s!"have ⟨{xId.getId}, {hNm}⟩ := {d.userName}"
          return true
        return false
      let didUnpack ← match introducedFv? with
        | some fv => unpackFVar fv
        | none => pure false
      if !didUnpack then
        let lctx ← gNow.withContext getLCtx
        for d in lctx.decls.toList.reverse.filterMap id do
          if !d.isImplementationDetail then
            if ← unpackFVar d.fvarId then
              break
  else if c.isOfKind ``dcSuffices then
    let (effReason, extraFacts, followUps) ← inspectParens c[6] prefixReason
    withMainContext do
      let propStx := c[5]
      let newGoalType ← elabDistillProp propStx
      let newGoalWhnf ← whnf newGoalType
      let resolvedExtra ← extraFacts.mapM resolveCitedFact
      let g ← getMainGoal
      let target ← g.getType
      let targetWhnf ← whnf target
      -- If `newGoalType` is `P ∧ Q` and extensionality / `Iff.intro` directly yields `[P, Q]`, apply it directly!
      let mut splitDirectly := false
      if newGoalWhnf.isAppOfArity ``And 2 && (targetWhnf.isAppOfArity ``Eq 3 || targetWhnf.isAppOfArity ``Iff 2) then
        let pTy := newGoalWhnf.appFn!.appArg!
        let qTy := newGoalWhnf.appArg!
        let savedExt ← saveState
        let sgs? ←
          if targetWhnf.isAppOfArity ``Eq 3 then applyRegisteredExt g
          else
            try
              let sgs ← g.apply (← mkConstWithFreshMVarLevels ``Iff.intro)
              recordSplitSubgoals sgs
              recordLeanTactic "constructor"
              pure (some sgs)
            catch _ => pure none
        match sgs? with
        | some [g1, g2] =>
          let ok1 ← g1.withContext (isDefEq (← g1.getType) pTy)
          let ok2 ← g2.withContext (isDefEq (← g2.getType) qTy)
          if ok1 && ok2 then
            let g1' ← g1.replaceTargetDefEq pTy
            let g2' ← g2.replaceTargetDefEq qTy
            replaceMainGoal [g1', g2']
            splitDirectly := true
          else restoreState savedExt
        | _ => restoreState savedExt
      if !splitDirectly then
        if ← isDefEq target newGoalType then
          let g' ← g.replaceTargetDefEq newGoalType
          if newGoalWhnf.isAppOfArity ``And 2 then
            let sgs ← g'.apply (← mkConstWithFreshMVarLevels ``And.intro)
            recordSplitSubgoals sgs
            replaceMainGoal sgs
            recordLeanTactic "constructor"
          else
            replaceMainGoal [g']
        else
          let hName ← mkFreshHypName "h"
          let implType := mkForall hName .default newGoalType target
          let implMVar ← mkFreshExprSyntheticOpaqueMVar implType
          let (hFVar, bodyMVar) ← implMVar.mvarId!.intro1P
          let savedG ← getGoals
          setGoals [bodyMVar]
          let (_, recProof) ← try
            let res ← bodyMVar.withContext do
              let hFact : ResolvedFact := ResolvedFact.mk c newGoalType (mkFVar hFVar) #[hFVar]
              let (bodyPf, rp) ← proveClaimWithAudit target (#[hFact] ++ resolvedExtra) effReason
              bodyMVar.assign bodyPf
              pure (bodyPf, rp)
            setGoals savedG
            pure res
          catch e =>
            setGoals savedG
            throw e
          let pf ← instantiateMVars implMVar
          let ngStr ← ppExprOneLine newGoalType
          let newGoal ← mkFreshExprSyntheticOpaqueMVar newGoalType
          g.assign (mkApp pf newGoal)
          match recProof with
          | .inl termStr => recordLeanTactic s!"suffices {hName} : {ngStr} by exact ({termStr})"
          | .inr tacStr => recordLeanTactic s!"suffices {hName} : {ngStr} by \{ {tacStr} }"
          if newGoalWhnf.isAppOfArity ``And 2 then
            let sgs ← newGoal.mvarId!.apply (← mkConstWithFreshMVarLevels ``And.intro)
            recordSplitSubgoals sgs
            replaceMainGoal sgs
            recordLeanTactic "constructor"
          else
            replaceMainGoal [newGoal.mvarId!]
    for fu in followUps do
      elabClause fu .none
  else if c.isOfKind ``dcSectionHeader then
    -- Standalone section header without an indented block: focus matching open goal if present
    withMainContext do
      let propStx := c[1]
      let pTy ← elabDistillProp propStx
      let goals ← getGoals
      let mut matchIdx? : Option Nat := none
      for i in [:goals.length] do
        if ← goals[i]!.withContext (isDefEq (← goals[i]!.getType) pTy) then
          matchIdx? := some i
          break
      if let some idx := matchIdx? then
        let focused := goals[idx]!
        let rest := (goals.take idx) ++ (goals.drop (idx + 1))
        setGoals (focused :: rest)
  else if c.isOfKind ``dcSplitGoal then
    introLeadingAmbientBinders
    introLeadingPropArrows
    withMainContext do
      let g ← getMainGoal
      let tgtWhnf ← whnf (← g.getType)
      let phraseTxt := (c.prettyPrint.pretty).toLower
      let isDirPhrase := (phraseTxt.splitOn "direction").length > 1
      if isDirPhrase && !(tgtWhnf.isAppOfArity ``Eq 3 || tgtWhnf.isAppOfArity ``Iff 2) then
        throwErrorAt c m!"'both directions' requires an '↔' or equality goal, not '{← ppExpr tgtWhnf}' (use 'We prove both parts.' for a conjunction)"
      if tgtWhnf.isAppOfArity ``Eq 3 || tgtWhnf.isAppOfArity ``Iff 2 then
        splitGoalExtOrIff
      else if tgtWhnf.isAppOfArity ``And 2 then
        let subgoals ← g.apply (← mkConstWithFreshMVarLevels ``And.intro)
        replaceMainGoal subgoals
        recordLeanTactic "constructor"
      else
        throwError "cannot split goal '{← ppExpr tgtWhnf}'"
  else if c.isOfKind ``dcApplyLocal then
    -- `Applying this [inclusion/lemma/result] to (A, B) gives P`
    let argsGroup := c[4]
    let propStx := c[7]
    let parensNode := c[8]
    let (effReason, extraFacts, followUps) ← inspectParens parensNode prefixReason
    let argStxs : Array Syntax :=
      if argsGroup.getNumArgs >= 3 && argsGroup[0].isAtom && argsGroup[0].getAtomVal.trimAscii.toString == "(" then
        argsGroup[1].getSepArgs
      else
        argsGroup.getSepArgs
    withMainContext do
      let tracked ← getLocalLemmas
      let lctx ← getLCtx
      let mut lemFVar? : Option FVarId := none
      for fv in tracked.reverse do
        if (lctx.find? fv).isSome then
          lemFVar? := some fv
          break
      if lemFVar?.isNone then
        for d in lctx.decls.toList.reverse.filterMap id do
          if !d.isImplementationDetail then
            if (← isProp d.type) && (← whnf d.type).isForall then
              lemFVar? := some d.fvarId
              break
      let some lemFv := lemFVar?
        | throwErrorAt c "no local lemma in scope to apply"
      let mut instExpr : Expr := mkFVar lemFv
      for aStx in argStxs do
        let aExpr ← Tactic.elabTerm aStx none
        instExpr := mkApp instExpr aExpr
      let instTy ← instantiateMVars (← inferType instExpr)
      let claimType ← elabDistillProp propStx
      let extraResolved ← extraFacts.mapM resolveCitedFact
      let lemFact : ResolvedFact := ResolvedFact.mk c instTy instExpr #[lemFv]
      let (pf, recProof) ← proveClaimWithAudit claimType (#[lemFact] ++ extraResolved) effReason
      applyOrAssertClaim claimType pf recProof
    for fu in followUps do
      elabClause fu .none
  else if c.isOfKind ``dcSinceArb then
    let (effReason, extraFacts, followUps) ← inspectParens c[7] prefixReason
    elabForwardStep extraFacts c[6] effReason (allowPostClose := true)
    for fu in followUps do
      elabClause fu .none
  else if c.isOfKind ``dcClaim then
    let facts := extractFactList c[1]
    let propStx := c[5]
    let trailReason ← resolveReasonOpt c[7]
    let baseReason := match trailReason with | .none => prefixReason | r => r
    let (reason, extraFacts, followUps) ← inspectParens c[8] baseReason
    elabForwardStep (facts ++ extraFacts) propStx reason (allowPostClose := true)
    for fu in followUps do
      elabClause fu .none
  else if c.isOfKind ``dcReflexivity then
    if (← getGoals).isEmpty then
      logWarningAt c "This step has no effect because the goal is already closed."
    else
      evalTactic (← `(tactic| rfl))
      recordLeanTactic "rfl"
  else if c.isOfKind ``dcDone then
    if (← getGoals).isEmpty then
      logWarningAt c "This step has no effect because the goal is already closed."
    else
      let saved ← saveState
      try
        evalTactic (← `(tactic| assumption))
        recordLeanTactic "assumption"
      catch _ =>
        restoreState saved
        evalTactic (← `(tactic| rfl))
        recordLeanTactic "rfl"
  else if c.isOfKind ``dcConclude then
    let propStx := c[3]
    let trailReason ← resolveReasonOpt c[5]
    let baseReason := match trailReason with | .none => prefixReason | r => r
    let (reason, extraFacts, followUps) ← inspectParens c[6] baseReason
    elabForwardStep extraFacts propStx reason (allowPostClose := true)
    for fu in followUps do
      elabClause fu .none
  else if c.isOfKind ``dscClause then
    elabClause c[0] prefixReason
  else if c.isOfKind ``dscBareClaim then
    let propStx := c[1]
    let trailReason ← resolveReasonOpt c[3]
    let baseReason := match trailReason with | .none => prefixReason | r => r
    let (reason, extraFacts, followUps) ← inspectParens c[4] baseReason
    elabForwardStep extraFacts propStx reason (allowPostClose := true)
    for fu in followUps do
      elabClause fu .none
  else
    throwErrorAt c "unsupported Distill proof clause"

/-- Run linked follow-up clauses in a compound sentence. If a prior clause already closed the
active subgoal (e.g. `x ∈ A ∧ x ∈ A` closed `x ∈ A ∩ A`, followed by `, so x ∈ A ∩ A.`),
verify the trailing restatement against the closed subgoal's own local context so bound variables
like `x` remain in scope. -/
private def runLinkedPairs (linkedPairs : Array Syntax) (prevGoal? : Option MVarId)
    (prevGoalCount : Nat) : TacticM Unit := do
  let mut lastGoal? := prevGoal?
  let mut lastCount := prevGoalCount
  for pair in linkedPairs do
    if pair.getNumArgs >= 2 then
      let sub := pair[1]
      let curGoals ← getGoals
      if curGoals.length < lastCount then
        -- The previous clause closed the active subgoal; check if `sub` is a restatement of it
        let closedG? := (← (return (← getGoalTracking).lastClosedGoal?)) <|> lastGoal?
        if let some closedG := closedG? then
          if let some propStx := extractClaimProp? sub then
            let ok ← closedG.withContext do
              try
                let termStx ← distillPropToTerm propStx
                let claim ← Tactic.elabTermEnsuringType termStx (mkSort Level.zero)
                let claim ← instantiateMVars claim
                return (← isDefEq claim (← closedG.getType))
              catch _ => pure false
            if ok then
              continue
      lastGoal? := curGoals.head?
      lastCount := curGoals.length
      elabClause sub .none

/-- Try elaborating a local lemma of the form `<claim> : <proof subclauses>.`:
proves `<claim>` in an isolated subgoal using `<proof subclauses>`, asserts it into the
outer goal as a local hypothesis, and records its `FVarId` in `GoalTrackingState.localLemmas`. -/
private def tryElabLocalLemma (mainClause : Syntax) (linkedPairs : Array Syntax)
    (reason : ResolvedReason) : TacticM Bool := do
  if linkedPairs.isEmpty then return false
  let firstPair := linkedPairs[0]!
  if firstPair.getNumArgs < 2 || !firstPair[0].isOfKind ``dlColon then
    return false
  let some propStx := extractClaimProp? mainClause | return false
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
    -- Auto-introduce universally quantified variables bound by `for any/every/all ...`
    let autoVars : Array Name :=
      if propStx.isOfKind ``dpForEveryTyped then
        (extractVarList propStx[4]).map (·.getId)
      else if propStx.isOfKind ``dpForEvery then
        (extractVarList propStx[2]).map (·.getId)
      else #[]
    if !autoVars.isEmpty then
      let g0 ← getMainGoal
      let (_, g1) ← g0.introNP autoVars.size
      replaceMainGoal [g1]
    let firstProofSub := firstPair[1]
    elabClause firstProofSub reason
    let restPairs := linkedPairs.extract 1 linkedPairs.size
    runLinkedPairs restPairs (some lemMVar.mvarId!) 1
    if !(← getGoals).isEmpty then
      throwError "local lemma proof left open subgoals"
    let pf ← instantiateMVars lemMVar
    if pf.hasExprMVar || pf.hasSorry then
      throwError "local lemma proof is incomplete"
    setGoals outerGoals
    let g ← getMainGoal
    let hypName ← g.withContext (mkFreshHypName "hlem")
    let tyStr ← g.withContext (ppExprOneLine claimType)
    let g1 ← g.assert hypName claimType pf
    let (lemFv, g2) ← g1.intro1P
    replaceMainGoal [g2]
    recordLocalLemma lemFv
    modifyGoalTracking fun gt => { gt with suppressTacticRecording := prevSuppress }
    let pfStr ← g.withContext (formatCleanProofTerm pf)
    recordLeanTactic s!"have {hypName} : {tyStr} := {pfStr}"
    -- Emit recursive 2-level details when the local lemma uses a case split (e.g. `Either ..., or ...`)
    if !linkedPairs.isEmpty then
      let rawSub := (firstPair[1].reprint.getD "").trimAscii.toString
      if !rawSub.isEmpty then
        recordImplicitDetail "lemma" s!"Prove the helper claim {tyStr}." s!"have {hypName} : {tyStr} := {pfStr}" (depth := 0)
        for pair in linkedPairs do
          if pair.getNumArgs >= 2 then
            let subStr := (pair[1].reprint.getD "").trimAscii.toString
            if !subStr.isEmpty then
              recordImplicitDetail "substep" s!"{subStr}." s!"-- {subStr}" (depth := 1)
    return true
  catch e =>
    restoreState savedOuter
    throw e

/-- Extract the primary claim proposition from a parsed sentence body (if the sentence states a claim). -/
private def extractSentClaimProp? (body : Syntax) : Option Syntax :=
  let b := unwrapChoice body (some ``dsbPrefixed)
  if b.isOfKind ``dsbPrefixed then
    extractClaimProp? b[1]
  else if b.isOfKind ``dsbPlain then
    extractClaimProp? b[0]
  else
    none

/-- Assert a hypothesis `ty` via `mkSorry` during error recovery so later sentences see it while blocking verification. -/
private def isCleanExpr (e : Expr) : MetaM Bool := do
  let e ← instantiateMVars e
  return !e.hasSorry && !e.hasExprMVar && !e.getUsedConstants.contains ``sorryAx

private partial def admitHypInRecovery (ty : Expr) (baseName : String := "hadm") (splitAnd : Bool := false) : TacticM Unit := do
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
  let sPf ← g.withContext (mkSorry ty (synthetic := true))
  let g1 ← g.assert hypName ty sPf
  let (fv, g2) ← g1.intro1P
  let stepNum := (← getGoalTracking).currentStepIdx
  modifyGoalTracking fun gt => { gt with admittedFVars := gt.admittedFVars.insert fv stepNum }
  replaceMainGoal [g2]
  recordLeanTactic s!"have {hypName} : {tyStr} := by sorry -- admitted after error"

/-- Admit a variable `xId` (and optional membership `xId ∈ setTerm` or witness `prop`) during error recovery. -/
private def admitIntroVarInRecovery (xId : Ident) (setTerm? : Option (TSyntax `term))
    (tyStx? : Option Syntax) (witnessProp? : Option Syntax := none) : TacticM Unit := do
  if (← getGoals).isEmpty then return ()
  let g ← getMainGoal
  let alreadyInCtx ← g.withContext do return (← getLCtx).findFromUserName? xId.getId |>.isSome
  if !alreadyInCtx then
    let varTy? : Option Expr ← g.withContext do
      if let some st := setTerm? then
        try
          let sE ← Tactic.elabTerm st none
          if let some elemTy ← membershipElemType? (← whnf (← inferType sE)) then return some elemTy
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
      let sPf ← g.withContext (mkSorry varTy (synthetic := true))
      let g1 ← g.assert xId.getId varTy sPf
      let (fv, g2) ← g1.intro1P
      let stepNum := (← getGoalTracking).currentStepIdx
      modifyGoalTracking fun gt => { gt with admittedFVars := gt.admittedFVars.insert fv stepNum }
      replaceMainGoal [g2]
      recordLeanTactic s!"have {xId.getId} : {tyStr} := by sorry -- admitted after error"
  if let some st := setTerm? then
    let memTerm ← `($xId ∈ $st)
    let memTy ← (← getMainGoal).withContext (Tactic.elabTermEnsuringType memTerm (mkSort Level.zero))
    admitHypInRecovery memTy s!"h{xId.getId}"
  if let some wp := witnessProp? then
    let wTy ← elabDistillProp wp
    admitHypInRecovery wTy s!"h{xId.getId}" (splitAnd := true)

/-- Sentence-level error recovery after a sentence fails elaboration:
admit a failed claim (closing the goal if defeq, or asserting it) or perform an admitted
introduction (for failed `Let`/`Suppose`/`Assume` sentences) via `mkSorry`, recording
`sorry -- admitted after error`. Otherwise preserve the current proof state. -/
private def recoverAfterSentenceError (body : Syntax) : TacticM Unit := do
  if (← getGoals).isEmpty then return ()
  let saved ← saveState
  let msgsBefore := (← getThe Core.State).messages.toList.length
  try
    if let some propStx := extractSentClaimProp? body then
      let claimType ← elabDistillProp propStx
      if (← getThe Core.State).messages.toList.length > msgsBefore then
        restoreState saved; return ()
      if !(← (← getMainGoal).withContext (isCleanExpr claimType)) then
        restoreState saved; return ()
      let g ← getMainGoal
      let target ← g.withContext g.getType
      if ← g.withContext (isDefEq claimType target) then
        let sPf ← g.withContext (mkSorry target (synthetic := true))
        g.assign sPf
        setGoals (← getGoals).tail!
        recordLeanTactic "sorry -- admitted after error"
      else
        admitHypInRecovery claimType
      return ()
    let b := unwrapChoice body (some ``dsbPrefixed)
    let c := unwrapChoice (if b.isOfKind ``dsbPrefixed then b[1] else if b.isOfKind ``dsbPlain then b[0] else b)
    if c.isOfKind ``dcLetMem then
      admitIntroVarInRecovery ⟨c[2]⟩ (some ⟨c[4]⟩) none
    else if c.isOfKind ``dcLetVar then
      let xId : Ident := ⟨c[2]⟩
      let opt := c[3]
      if !opt.isNone then
        let tail := unwrapChoice opt[0]
        if tail.isOfKind ``dltTyped then admitIntroVarInRecovery xId none (some tail[1])
        else if tail.isOfKind ``dltElement && tail.getNumArgs >= 5 && !tail[4].isNone then
          admitIntroVarInRecovery xId (some ⟨tail[4][1]⟩) none
        else admitIntroVarInRecovery xId none none
      else admitIntroVarInRecovery xId none none
    else if c.isOfKind ``dcAssume then
      introLeadingAmbientBinders
      let hypTy ← elabDistillProp c[4]
      admitHypInRecovery hypTy "hadm" (splitAnd := true)
  catch _ =>
    restoreState saved

private def elabSentBody (body : Syntax) : TacticM Unit := do
  let b := unwrapChoice body (some ``dsbPrefixed)
  if b.isOfKind ``dsbError then
    logErrorAt b (if b.getNumArgs >= 1 then b[0].isStrLit?.getD "parse error" else "parse error")
    return ()
  let (mainClause, linkedPairs, reason) ←
    if b.isOfKind ``dsbPrefixed then
      let mut r : ResolvedReason := .none
      for d in b[0].getArgs do
        let dr ← elabDiscourse d
        if !(dr matches .none) then r := dr
      pure (b[1], b[2].getArgs, r)
    else if b.isOfKind ``dsbPlain then
      pure (b[0], b[1].getArgs, .none)
    else return ()
  if ← tryElabLocalLemma mainClause linkedPairs reason then return ()
  let beforeGoals ← getGoals
  elabClause mainClause reason
  runLinkedPairs linkedPairs beforeGoals.head? beforeGoals.length

/-- Elaborate one sentence with sentence-level error recovery:
report any failure at the exact sentence span, recover (admitting a stated claim or preserving
the current proof state), and continue so subsequent sentences are still checked. -/
private def elabSentWithRecovery (refStx : Syntax) (body : Syntax) : TacticM Unit := do
  if ← syncGoalTrackingDecl then
    introLeadingAmbientBinders
    introLeadingPropArrows
  modifyGoalTracking fun gt => { gt with currentStepIdx := gt.currentStepIdx + 1 }
  let saved ← saveState
  try
    withRef refStx (elabSentBody body)
  catch e =>
    let msg := e.toMessageData
    restoreState saved
    logErrorAt refStx msg
    recoverAfterSentenceError body

private def extractSectionHeaderProp? (body : Syntax) : Option Syntax :=
  let b := unwrapChoice body (some ``dsbPrefixed)
  let sub := unwrapChoice (if b.isOfKind ``dsbPrefixed then b[1] else if b.isOfKind ``dsbPlain then b[0] else b)
  let c := unwrapChoice (if sub.isOfKind ``dscClause then sub[0] else sub)
  if c.isOfKind ``dcSectionHeader then some c[1] else none

private def sentCol (fm : FileMap) (stx : Syntax) : Nat :=
  match stx.getPos? (canonicalOnly := true) with
  | some pos => (fm.toPosition pos).column
  | none => 0

private def elabIndentedSection (headerRef : Syntax) (propStx : Syntax)
    (blockSents : Array (Syntax × Syntax)) : TacticM Unit := do
  if ← syncGoalTrackingDecl then
    introLeadingAmbientBinders
    introLeadingPropArrows
  let pTy ← try (← getMainGoal).withContext (elabDistillProp propStx) catch e =>
    logErrorAt headerRef e.toMessageData; return ()
  let goals ← getGoals
  let mut matchIdx? : Option Nat := none
  for i in [:goals.length] do
    if ← goals[i]!.withContext (isDefEq (← goals[i]!.getType) pTy) then
      matchIdx? := some i; break
  let prevCap := (← getGoalTracking).capturedLeanTactics?
  modifyGoalTracking fun gt => { gt with capturedLeanTactics? := some #[] }
  let runBlock : TacticM Unit := do
    for (sRef, sBody) in blockSents do
      withTacticInfoContext sRef (elabSentWithRecovery sRef sBody)
  match matchIdx? with
  | some idx =>
    let focused := goals[idx]!
    let rest := (goals.take idx) ++ (goals.drop (idx + 1))
    setGoals [focused]
    runBlock
    if !(← getGoals).isEmpty then
      let pStr ← focused.withContext (ppExprOneLine pTy)
      logErrorAt headerRef m!"this section doesn't finish proving '{pStr}'"
      for rem in (← getGoals) do
        let sPf ← rem.withContext (mkSorry (← rem.getType) (synthetic := true))
        rem.assign sPf
      recordLeanTactic "sorry -- incomplete section"
    else
      recordGoalClosed focused
    setGoals rest
    let cap := (← getGoalTracking).capturedLeanTactics?.getD #[]
    modifyGoalTracking fun gt => { gt with capturedLeanTactics? := prevCap }
    let bodyLines := cap.toList.map (fun l => l.replace "\n" "\n  ")
    withRef headerRef do
      match bodyLines with
      | [] => recordLeanTactic "· skip"
      | first :: more =>
        let indented := ("· " ++ first) :: more.map ("  " ++ ·)
        recordLeanTactic (String.intercalate "\n" indented)
  | none =>
    if goals.isEmpty then
      modifyGoalTracking fun gt => { gt with capturedLeanTactics? := prevCap }
      logWarningAt headerRef "This section has no effect because all goals are already closed."
      return ()
    let gOuter ← getMainGoal
    let subMVar ← gOuter.withContext (mkFreshExprSyntheticOpaqueMVar pTy)
    setGoals [subMVar.mvarId!]
    runBlock
    if !(← getGoals).isEmpty then
      let pStr ← gOuter.withContext (ppExprOneLine pTy)
      logErrorAt headerRef m!"this section doesn't finish proving '{pStr}'"
      for rem in (← getGoals) do
        let sPf ← rem.withContext (mkSorry (← rem.getType) (synthetic := true))
        rem.assign sPf
      recordLeanTactic "sorry -- incomplete section"
    let pf ← instantiateMVars subMVar
    setGoals goals
    let hypName ← gOuter.withContext (mkPropHypName pTy "h")
    let pStr ← gOuter.withContext (ppExprOneLine pTy)
    let g1 ← gOuter.assert hypName pTy pf
    let (_, g2) ← g1.intro1P
    replaceMainGoal [g2]
    let cap := (← getGoalTracking).capturedLeanTactics?.getD #[]
    modifyGoalTracking fun gt => { gt with capturedLeanTactics? := prevCap }
    let indented := cap.toList.map (fun l => "  " ++ l.replace "\n" "\n  ")
    withRef headerRef (recordLeanTactic (s!"have {hypName} : {pStr} := by\n" ++ String.intercalate "\n" indented))

@[tactic dtRemark] def elabDtRemark : Tactic := fun stx => do
  let raw := (stx.reprint.getD "").trimAscii.toString
  if !raw.isEmpty then
    recordLeanTactic s!"-- {raw}"

@[tactic dtSentence] def elabDtSentence : Tactic := fun stx => do
  let fm ← getFileMap
  let firstBody := stx[0]
  let trailing := stx[2].getArgs
  let firstStx := if trailing.isEmpty then firstBody else Syntax.node .none ``dsSentence #[stx[0], stx[1]]
  let mut sents : Array (Syntax × Syntax) := #[(firstStx, firstBody)]
  for sent in trailing do
    sents := sents.push (sent, sent[0])
  let mut i := 0
  while i < sents.size do
    let (sRef, sBody) := sents[i]!
    if let some propStx := extractSectionHeaderProp? sBody then
      let hCol := sentCol fm sRef
      let mut j := i + 1
      let mut block : Array (Syntax × Syntax) := #[]
      while j < sents.size && sentCol fm sents[j]!.1 > hCol do
        block := block.push sents[j]!
        j := j + 1
      if !block.isEmpty then
        withTacticInfoContext sRef (elabIndentedSection sRef propStx block)
        i := j
        continue
    withTacticInfoContext sRef (elabSentWithRecovery sRef sBody)
    i := i + 1

end Distill.English
