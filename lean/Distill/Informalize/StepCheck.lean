import Distill.Informalize.PlannedStep

/-!
# Whether an explanation is about the step that it explains

What a step of a proof does is known: the goals before and after it, and the proof term that it adds. An explanation is
made of moves, whose formulas are still expressions. So it can be compared with the step without reading a word:

- what it claims is an assumption that the step adds, or the goal that it closes
- what it supposes is an assumption that the step adds
- what it says is left to show is a goal that the step leaves
- the theorems that it cites are in the proof term.

An explanation that does not pass is not shown, and the step is shown as Lean. This is not a proof that the sentence is a good
one, and it does not ask whether everything was said that a reader needs.
-/

namespace Distill.Informalize

open Lean Meta Elab Distill.Core

/-- What a move says, by what it says of it. Every kind of move has to be here. -/
structure MoveContent where
  /-- They hold because of this step. -/
  claims : Array Formula := #[]
  /-- They are assumed from here on. -/
  supposed : Array Formula := #[]
  /-- They held before. -/
  facts : Array Formula := #[]
  /-- They are left to show. -/
  goals : Array Formula := #[]
  /-- This is about a case that an earlier step has made, so that is where its assumptions were added. -/
  isCase : Bool := false
  theorems : Array Name := #[]
  deriving Inhabited

private def reasonContent (r : Reason) : MoveContent :=
  { theorems := r.theorems.map (·.declName), facts := r.known }

private def MoveContent.with (a b : MoveContent) : MoveContent :=
  { claims := a.claims ++ b.claims, supposed := a.supposed ++ b.supposed, facts := a.facts ++ b.facts, goals := a.goals ++ b.goals, isCase := a.isCase || b.isCase
    theorems := a.theorems ++ b.theorems }

/-- `P ∨ ¬P`, which nobody has to have said. -/
private def isAlwaysTrue (f : Formula) : Bool :=
  match (instantiateMVarsCore f.mctx f.expr).1.consumeMData.app2? ``Or with
  | some (p, q) => q == mkNot p || p == mkNot q
  | none => false

def contentOf : Move Formula Reason → MoveContent
  | .introduce items => { supposed := items.filterMap fun
      | .member f | .fact f => some f
      | .object .. | .described .. => none }
  | .claim claims facts r _ _ => ({ claims, facts } : MoveContent).with (reasonContent r)
  | .apply _ claim r => ({ claims := #[claim] } : MoveContent).with (reasonContent r)
  | .reduce goal r facts => ({ goals := #[goal], facts } : MoveContent).with (reasonContent r)
  | .prove goal r => ({ goals := #[goal] } : MoveContent).with (reasonContent r)
  | .split parts _ r => ({ goals := parts } : MoveContent).with (reasonContent r)
  | .cases about _ => { facts := about.toArray.filter (!isAlwaysTrue ·) }
  | .case facts _ => { supposed := facts, isCase := true }
  | .obtain _ facts sources r => ({ supposed := facts, facts := sources } : MoveContent).with (reasonContent r)
  | .witness .. | .define .. => {}
  | .sameCase fact => { supposed := #[fact], isCase := true }
  | .suppose fact => { supposed := #[fact] }
  | .contradiction facts r => ({ facts } : MoveContent).with (reasonContent r)
  | .contrapose goal => { goals := goal.toArray }
  | .induct .. | .inductionCase .. => {}
  | .supposeFor _ fact => { supposed := fact.toArray }
  | .wlog fact => { supposed := #[fact] }
  | .done | .omit | .shortened => {}
  | .calculate _ links => links.foldl (init := {}) fun c l =>
      c.with (({ claims := #[l.claim], facts := l.facts } : MoveContent).with (reasonContent l.reason))
  | .addUp terms => { facts := terms.map (·.2) }

/-- Types of assumptions and goals that a step is about. -/
private structure Pools where
  before : Array Expr := #[]
  goals : Array Expr := #[]
  added : Array Expr := #[]
  /-- Those of `before` that are still there. -/
  kept : Array Expr := #[]
  left : Array Expr := #[]

private def poolsOf (step : ExtractedStep) : Pools := Id.run do
  let mut p : Pools := {}
  let mut known : FVarIdSet := {}
  for g in step.goalsBefore do
    let some d := step.mctxBefore.findDecl? g | continue
    p := { p with goals := p.goals.push d.type }
    for x in d.lctx do
      if x.isImplementationDetail then continue
      known := known.insert x.fvarId
      p := { p with before := p.before.push x.type }
  for g in step.goalsAfter do
    let some d := step.mctxAfter.findDecl? g | continue
    p := { p with left := p.left.push d.type }
    for x in d.lctx do
      if x.isImplementationDetail then continue
      if known.contains x.fvarId then
        p := { p with kept := p.kept.push x.type }
        continue
      known := known.insert x.fvarId
      p := { p with added := p.added.push x.type }
  return p

/-- How a formula has to occur in a step. -/
private inductive Role where
  /-- It is proved: something in the proof is a proof of it. -/
  | shown
  /-- It is assumed: the proof is a function of it, or it is one of the cases. -/
  | assumed
  /-- It is either. -/
  | known
  deriving BEq

private structure Said where
  what : String
  role : Role
  formula : Formula

/-- The numerals in a formula, as they are read. -/
private partial def numerals (e : Expr) : List Nat :=
  match e with
  | .lit (.natVal n) => [n]
  | .app f a => match e.getAppFnArgs with
    | (``OfNat.ofNat, #[_, n, _]) => numerals n
    | _ => numerals f ++ numerals a
  | .lam _ t b _ | .forallE _ t b _ => numerals t ++ numerals b
  | .letE _ t v b _ => numerals t ++ numerals v ++ numerals b
  | .mdata _ e | .proj _ _ e => numerals e
  | _ => []

/-- Whether `f` says what `t` does, where we are. What `f` is about and nobody knows here is a variable that was made up for
the same thing. -/
private def saysSame (known : FVarIdSet) (f : Formula) (t : Expr) : MetaM Bool := do
  let e := withoutDefaults (instantiateMVarsCore f.mctx f.expr).1
  -- What a `match` shows is said with a motive, and tactics leave more behind that nobody reads.
  let t := withoutDefaults (← instantiateMVars t)
  let t ← try asRead t catch _ => pure t
  if e == t then return true
  withoutModifyingState do
    let mut madeUp : Array Expr := #[]
    for x in (collectFVars {} e).fvarIds do
      if !known.contains x then madeUp := madeUp.push (.fvar x)
    let some instances ← (try some <$> madeUp.mapM fun _ => mkFreshExprMVar none catch _ => pure none) | return false
    let e := e.replaceFVars madeUp instances
    let isOne (e t : Expr) : MetaM Bool := withoutModifyingState <| try
        unless ← withReducible (isDefEq e t) do return false
        -- Lean calculates: `0 * 1` and `0 * 2` are the same for it.
        if numerals e != numerals t then return false
        -- Two variables are never one.
        let found := (← instances.mapM instantiateMVars).filter (·.isFVar)
        return found.toList.eraseDups.length == found.size
      catch _ => pure false
    if ← isOne e t then return true
    let parts := conjunctsOf t
    if ← (conjunctsOf e).allM fun e => parts.anyM (isOne e) then return true
    return false

/-- Whether `a = b` is what comes of writing one side of `t` for the other in `a`, as `rw` does. -/
private def isRewritingWith (known : FVarIdSet) (f : Formula) (t : Expr) : MetaM Bool := do
  let sides? (e : Expr) : Option (Expr × Expr) := (e.eq?.map fun (_, a, b) => (a, b)) <|> e.iff?
  let some (l, r) := sides? t.consumeMData | return false
  let e := withoutDefaults (instantiateMVarsCore f.mctx f.expr).1
  let some (a, b) := sides? e | return false
  if (collectFVars {} e).fvarIds.any (!known.contains ·) then return false
  let writes (l r a b : Expr) : MetaM Bool := withoutModifyingState do
    let some pattern ← (try some <$> withReducible (kabstract a l) catch _ => pure none) | return false
    let written := (pattern.instantiate1 r).headBeta
    return pattern.hasLooseBVars && numerals written == numerals b && (← withReducible (isDefEq written b))
  writes l r a b <||> writes r l a b <||> writes l r b a <||> writes r l b a

/-- "For every x, if P x then Q x" is left to show if `x` and `P x` were added and `Q x` is left. -/
private partial def isLeftAfter (known : FVarIdSet) (added left : Array Expr) (f : Formula) : MetaM Bool := do
  if ← left.anyM (saysSame known f) then return true
  let e := (instantiateMVarsCore f.mctx f.expr).1.consumeMData
  let some e ← (if e.isForall then pure (some e) else unfoldDefinition? e) | return false
  let .forallE x t b i := (← whnfR e) | return false
  if !b.hasLooseBVar 0 && !(← left.anyM fun _ => added.anyM (saysSame known { f with expr := t })) then
    if ← (try isProp t catch _ => pure true) then return false
  -- A name that nobody knows stands for whatever was added.
  let fresh ← mkFreshFVarId
  let lctx := f.lctx.mkLocalDecl fresh x t i
  isLeftAfter known added left { f with expr := b.instantiate1 (.fvar fresh), lctx }

/-- Go through a proof until everything in `wanted` was found in it, and give back what was not. `new` are variables that the
step adds, which are bound in the proof. -/
private partial def notIn (known : FVarIdSet) (new : Array LocalDecl) (proof : Expr) (wanted : Array Said) : MetaM (Array Said) := do
  let left ← IO.mkRef wanted
  let found (role : Role) (type : Expr) : MetaM Unit := do
    let mut rest := #[]
    for w in ← left.get do
      if (w.role == role || w.role == .known) && (← saysSame known w.formula type) then continue
      if role == .shown && w.role != .assumed && (← isRewritingWith known w.formula type) then continue
      rest := rest.push w
    left.set rest
  -- `type?` is what a proof is given for, which can be written in another way than its own type.
  let rec proofOf (e : Expr) (type? : Option Expr) : MetaM Unit := do
    if (← left.get).isEmpty then return
    if let some type := type? then
      if ← (try isProp type catch _ => pure false) then found .shown type
    try if ← isProof e then found .shown (← inferType e) catch _ => pure ()
    match e with
    | .mdata _ e => proofOf e type?
    | .proj _ _ e => proofOf e none
    | .lam x t b i => under x t i fun x => do
        if ← (try isProp t catch _ => pure false) then found .assumed t
        proofOf (b.instantiate1 x) (type?.bind fun | .forallE _ _ c _ => some (c.instantiate1 x) | _ => none)
    | .letE x t v b _ =>
      proofOf v t
      withLetDecl x t v fun y => do
        let b := b.instantiate1 y
        -- `suffices h : P by b` shows that `P` is enough. In the proof, that is `have h : P := …; b`.
        if ← (try isProp t catch _ => pure false) then
          if let some goal ← (try some <$> inferType b catch _ => pure none) then
            unless goal.containsFVar y.fvarId! do found .shown (.forallE x t goal .default)
        proofOf b type?
    | .app .. =>
      let mut type ← try inferType e.getAppFn catch _ => pure (.sort .zero)
      for a in e.getAppArgs do
        unless type.isForall do type ← try whnf type catch _ => pure type
        if let .forallE _ t b _ := type then
          proofOf a (some t.headBeta)
          type := b.instantiate1 a
        else proofOf a none
      if e.getAppFn.isLambda then proofOf e.getAppFn none
    | _ => pure ()
  proofOf proof none
  left.get
where
  /-- With the variable of the goal that comes after it, if that is the one. -/
  under (x : Name) (t : Expr) (i : BinderInfo) (act : Expr → MetaM Unit) : MetaM Unit := do
    let lctx ← getLCtx
    for d in new do
      if d.userName == x && !lctx.contains d.fvarId && (← try withoutModifyingState (withReducible (isDefEq d.type t)) catch _ => pure false) then
        return ← withLCtx (lctx.addDecl d) (← getLocalInstances) (act d.toExpr)
    withLocalDecl x i t act

/-- Whether `x = v` says what became of a variable that the step takes away, or that it defines. If it was replaced by `v`, then
what was said of `x` before is said of `v` now. -/
private def isNameFor (known gone : FVarIdSet) (before after : Array Expr) (f : Formula) : MetaM Bool := do
  let e := (instantiateMVarsCore f.mctx f.expr).1
  let some (_, .fvar x, value) := e.eq? | return false
  if let some value' := (f.lctx.find? x).bind (·.value?) then
    if (instantiateMVarsCore f.mctx value').1 == value then return true
  if gone.contains x then
    let about := before.filter fun t => t.containsFVar x && t != e
    if about.isEmpty then return true
    return ← about.anyM fun t => after.anyM fun s => saysSame known { f with expr := t.replaceFVarId x value } s
  -- In a case that an earlier step made, the variable is gone already.
  return !known.contains x && value.getAppFn.isConst

/-- What is wrong with the explanation of a step, for someone who works on Distill. -/
def problemsOf (step : ExtractedStep) (atEnd : MetavarContext) (content : MoveContent) : MetaM (Array String) := do
  let some goal := step.goalsBefore.head?.bind step.mctxBefore.findDecl? | return #[]
  let mut pools := poolsOf step
  let mut known := goal.lctx.foldl (init := {}) fun (s : FVarIdSet) d => s.insert d.fvarId
  let mut new : Array LocalDecl := #[]
  for g in step.goalsAfter do
    for d in ((step.mctxAfter.findDecl? g).map (·.lctx)).getD {} do
      unless known.contains d.fvarId || d.isImplementationDetail do
        known := known.insert d.fvarId
        new := new.push (d.setType (← instantiateMVars d.type))
  let as (what : String) (role : Role) (formulas : Array Formula) : Array Said := formulas.map ({ what, role, formula := · })
  let said := as "claim" .shown content.claims ++ as "supposed" .assumed content.supposed ++ as "fact" .known content.facts ++
    as "goal" .shown content.goals
  -- "We consider two cases for n" says something of an object.
  let gone := goal.lctx.foldl (init := {}) fun (s : FVarIdSet) d =>
    if step.goalsAfter.all fun g => ((step.mctxAfter.findDecl? g).map (!·.lctx.contains d.fvarId)).getD true then s.insert d.fvarId else s
  let said ← said.filterM fun s => ({ step.ctx with mctx := s.formula.mctx } : ContextInfo).runMetaM s.formula.lctx do
    try isProp s.formula.expr catch _ => return false
  withLCtx goal.lctx goal.localInstances do
    let isInPools (s : Said) : MetaM Bool := do
      let pool := match s.what with
        | "claim" => pools.added ++ pools.goals ++ pools.left
        | "supposed" => if content.isCase then pools.before else pools.added
        | "goal" => pools.left ++ pools.goals
        | _ => pools.before ++ pools.added
      if ← pool.anyM (saysSame known s.formula) then return true
      if s.what == "goal" && (← isLeftAfter known pools.added pools.left s.formula) then return true
      return s.role == .assumed && (← isNameFor known gone (pools.before ++ pools.goals) (pools.kept ++ pools.added ++ pools.left) s.formula)
    let mut wanted ← said.filterM fun s => return !(← isInPools s)
    let mut constants := step.usedConstants
    let proofs := step.goalsBefore.filterMap (fun g => step.mctxAfter.getExprAssignmentCore? g <|> atEnd.getExprAssignmentCore? g) ++
      step.assignedExpr?.toList
    for proof in proofs do
      if wanted.isEmpty && content.theorems.all constants.contains then break
      -- A sentence can be about what several steps do, so this is the proof from here to its end.
      let proof := (instantiateMVarsCore atEnd (← instantiateMVars proof)).1
      constants := constants ++ proof.getUsedConstants
      wanted ← notIn known new proof wanted
    let shown (s : Said) : IO String := do
      return s!"{s.what}: {← ({ step.ctx with mctx := s.formula.mctx } : ContextInfo).runMetaM s.formula.lctx (ppExpr s.formula.expr)}"
    return (← wanted.mapM fun s => shown s) ++ (content.theorems.filter (!constants.contains ·)).map (s!"theorem: {·}")

/-- The step with an explanation that is about it, or without one. `atEnd` is the state after the last step of the proof. -/
partial def PlannedStep.checked (p : PlannedStep) (atEnd : MetavarContext) : IO PlannedStep := do
  let p := { p with children := ← p.children.mapM (·.checked atEnd), groupedChildren := ← p.groupedChildren.mapM (·.checked atEnd) }
  let .move m := p.action | return p
  let some step := p.primaryStep? | return p
  if step.sourceMode == .english || m matches .omit then return p
  let ctx : ContextInfo := { step.ctx with mctx := step.mctxAfter }
  let isRight ← try pure (← ctx.runMetaM {} (problemsOf step atEnd (contentOf m))).isEmpty catch _ => pure false
  if isRight then return p
  let goal? := step.goalsBefore.head?.bind (goalFormula? step.mctxBefore)
  -- A case can be told by what is shown in it.
  return { p with action := if m matches .case .. | .sameCase .. then .branch goal? else .opaque false goal? }

end Distill.Informalize
