import Distill.Core.Moves

/-!
# Why a step holds

Read from a proof term which facts and theorems it uses, and which definition it unfolds. Nothing is
guessed: a definition is a reason only if the proof fails without unfolding it.
-/

namespace Distill.Informalize

open Lean Meta Elab Distill.Core

/-- The universe of what a declaration makes, if it makes types or propositions. -/
def resultSort? : Expr → Option Level
  | .sort u => some u
  | .forallE _ _ b _ => resultSort? b
  | _ => none

/-- `h.1` for a fact `h` with several parts. An axiom of a class, such as `mul_mem`, is a theorem. -/
def isPropStructProj (env : Environment) (c : Name) : Bool :=
  !(env.getProjectionFnInfo? c).any (·.fromClass) &&
  match env.getProjectionFnInfo? c |>.bind fun pi => env.find? pi.ctorName with
  | some (.ctorInfo ci) =>
    match env.find? ci.induct with
    | some (.inductInfo ii) => resultSort? ii.type == some .zero
    | _ => false
  | _ => false

def isCitableConst (env : Environment) (declName c : Name) : Bool :=
  if c == declName || c == ``sorryAx then false
  else if (findByDecl? env c).isSome then true
  else
    !(c.isInternal || c.isInternalDetail || c.isImplementationDetail ||
      Lean.isReservedName env c || Lean.Meta.isMatcherCore env c ||
      Lean.Meta.isInstanceCore env c || Lean.isAuxRecursor env c ||
      Lean.isNoConfusion env c || c == ``noConfusion_of_Nat || Lean.isRecCore env c || isPropStructProj env c)

def stdMathConsts : Array Name := #[
  ``Eq, ``Ne, ``And, ``Or, ``Not, ``Iff, ``Exists, ``True, ``False, ``Nat, ``Int,
  ``Membership.mem, ``HasSubset.Subset, ``HAdd.hAdd, ``HMul.hMul, ``HSub.hSub, ``HDiv.hDiv,
  ``HMod.hMod, ``HPow.hPow, ``Neg.neg, ``LT.lt, ``LE.le, ``GT.gt, ``GE.ge, ``Union.union,
  ``Inter.inter, ``SDiff.sdiff, ``EmptyCollection.emptyCollection, ``OfNat.ofNat,
  ``Insert.insert, ``Singleton.singleton
]

/-- Structural `Expr` check: true if `e` mentions an unregistered qualified/snake_case constant
or binder that would look like raw Lean syntax if printed inline as math. -/
partial def exprHasRawLeanConst (env : Environment) (e : Expr) : Bool :=
  match e.consumeMData with
  | .const c _ =>
    let isKnown :=
      stdMathConsts.contains c || (findByDecl? env c).isSome ||
      !(getNotationsForDecl env c).isEmpty || Lean.Meta.isInstanceCore env c
    if isKnown then false
    else
      match c with
      | .str .anonymous s => s.contains '_'
      | _ => true
  | .app f a => exprHasRawLeanConst env f || exprHasRawLeanConst env a
  | .lam _ d b _ => exprHasRawLeanConst env d || exprHasRawLeanConst env b
  | .forallE n d b _ =>
    let badBinder := !n.isAnonymous && !n.hasMacroScopes && (toString n).contains '_'
    badBinder || exprHasRawLeanConst env d || exprHasRawLeanConst env b
  | .letE _ t v b _ =>
    exprHasRawLeanConst env t || exprHasRawLeanConst env v || exprHasRawLeanConst env b
  | .proj _ _ s => exprHasRawLeanConst env s
  | _ => false

/-- The parts of a statement whose definition a step can be about: `x ∉ A ∩ B` gives itself,
`x ∈ A ∩ B` and `A ∩ B`. -/
partial def conceptParts (e : Expr) : Array Expr :=
  let e := e.consumeMData
  let sets := if e.isAppOfArity ``Membership.mem 5 then #[e.appFn!.appArg!.consumeMData] else #[]
  let isConnective := [``Not, ``And, ``Or, ``Iff, ``Eq].any e.isAppOf
  let inner := if isConnective then e.getAppArgs.flatMap conceptParts else #[]
  #[e] ++ sets ++ inner

/-- The definitions that a step can be about, looking first at what it proves, then at the facts it
cites, then at the rest of its proof. -/
def conceptsOf (targetOrClaim : Expr) (usedConsts : Array Name)
    (citedTypes : Array Expr := #[]) : MetaM (Array NameEntry) := do
  let env ← getEnv
  let isType (entry : NameEntry) : Bool :=
    ((env.find? entry.declName).bind (resultSort? ·.type)).any (· != .zero)
  let isConcept (entry : NameEntry) : Bool := entry.kind == .definition && !isType entry
  let parts := conceptParts targetOrClaim ++ citedTypes.flatMap conceptParts
  let consts := parts.filterMap (·.getAppFn.constName?) ++ usedConsts
  let found := consts.filterMap (findByDecl? env) ++ (← parts.filterMapM resolveOverload?) ++
    usedConsts.filterMap (instanceConcept? env)
  return found.foldl (init := #[]) fun out entry =>
    if !isConcept entry || out.any (·.declName == entry.declName) then out else out.push entry

/-- Whether `proof` still proves `goal` if `definition` may not be unfolded. -/
def provesWithout (definition : Name) (proof goal : Expr) : MetaM Bool :=
  withoutModifyingState do
    let allowed (config : Meta.Config) (info : ConstantInfo) : CoreM Bool :=
      if info.name == definition then return false else canUnfoldDefault config info
    try
      withCanUnfoldPred allowed do
        Meta.check proof
        isDefEq (← inferType proof) goal
    catch _ => return false

/-- Whether two statements are the same without unfolding anything but instances. -/
def readsTheSame (a b : Expr) : MetaM Bool :=
  try withReducibleAndInstances (isDefEq a b) catch _ => return false

/-- The definition that `proof` works by unfolding: without it, it does not prove `goal`. None is
named if that takes too long to find out. -/
def unfoldedConcept? (proof goal : Expr) (usedConsts : Array Name)
    (citedTypes : Array Expr := #[]) : MetaM (Option NameEntry) :=
  withinLimit none do
    (← conceptsOf goal usedConsts citedTypes).findM? fun concept =>
      return !(← provesWithout concept.declName proof goal)

/-- Return all non-implementation-detail `LocalDecl`s present in `lctxAfter` that were not in
`lctxBefore`, in declaration order. -/
def newlyIntroducedDeclsPlan (lctxBefore lctxAfter : LocalContext) : Array LocalDecl := Id.run do
  -- Lean adds new declarations after all the ones it keeps, so stop at the first one it kept.
  let mut added : Array LocalDecl := #[]
  let mut i := lctxAfter.decls.size
  while i > 0 do
    i := i - 1
    if let some d := lctxAfter.decls[i]! then
      if lctxBefore.contains d.fvarId then break
      if !d.isImplementationDetail then added := added.push d
  return added.reverse

/-- True when `e` is a membership proposition `fv ∈ S` whose left-hand element is `fv`. -/
def isMemOfFVar (e : Expr) (fv : FVarId) : Bool :=
  let e := e.consumeMData
  e.isAppOfArity ``Membership.mem 5 && e.appArg!.consumeMData == .fvar fv

def isSubsetExpr (e : Expr) : Bool :=
  e.consumeMData.getAppFn.isConstOf ``HasSubset.Subset

/-- How `▸` puts equal things in place of each other. -/
def substitutions : Array Name := #[``Eq.rec, ``Eq.ndrec, ``Eq.recOn]

/-- Whether a proof is by rewriting what it proves, or a fact. -/
partial def isRewriting (e : Expr) : Bool :=
  let e := e.consumeMData
  e.isAppOf ``Eq.mpr || e.isAppOf ``Eq.mp || e.isAppOf ``of_eq_true || substitutions.any e.isAppOf ||
    (e.isAppOfArity ``id 2 && isRewriting e.appArg!)

/-- The proof that a rewriting proof starts from, below all that is rewritten: `h` for `rw [e₁, e₂]; exact h`. -/
partial def rewrittenProof? (e : Expr) : Option Expr := do
  let e := e.consumeMData
  let inner ← match e.getAppFnArgs with
    | (``Eq.mpr, #[_, _, _, p]) | (``Eq.mp, #[_, _, _, p]) => some p
    | (``Eq.rec, #[_, _, _, p, _, _]) | (``Eq.ndrec, #[_, _, _, p, _, _]) | (``Eq.recOn, #[_, _, _, _, _, p]) => some p
    | (``id, #[_, p]) => if isRewriting p then some p else none
    | _ => none
  return (rewrittenProof? inner).getD inner

def unsupportedConsts : Array Name := #[
  ``Or.elim, ``Or.rec, ``Or.casesOn, ``Empty.elim, ``Empty.rec,
  ``Exists.elim, ``Exists.rec, ``Iff.intro, ``dite, ``ite,
  ``Decidable.byCases, ``Classical.byCases, ``Decidable.byContradiction,
  ``Classical.byContradiction, ``Decidable.decide, ``of_decide_eq_true,
  ``of_eq_true, ``eq_true
]

/-- Whether `match`, `casesOn` or the like, with these levels, makes an object and proves nothing: it is a part
of what is said, such as `fun (a, b) => a < b`. -/
private def makesObject (env : Environment) (c : Name) (levels : List Level) : Bool :=
  let sort? := match Lean.Meta.Match.Extension.getMatcherInfo? env c with
    | some info => info.uElimPos?.bind (levels[·]?)
    | none =>
      -- A recursor that can make objects has the level of what it makes before the ones of the type.
      let own := (env.find? c.getPrefix).elim levels.length (·.levelParams.length)
      if levels.length > own then levels.head? else none
  sort?.any (!·.isZero)

/-- `congr`, `convert` and `simp` use congruence lemmas that Lean makes up on the spot: functions
without a name that use only the rules of equality. -/
def isMadeUpCongruence (env : Environment) (e : Expr) : Bool :=
  let isRule (c : Name) := env.find? c matches some (.thmInfo _) || Lean.isRecCore env c || Lean.isAuxRecursor env c
  let isOfEquality (c : Name) := c == ``eq_of_heq || [``Eq, ``HEq].contains c.getPrefix
  if !e.isLambda || e.hasMVar then false else
    let rules := e.getUsedConstants.filter isRule
    !rules.isEmpty && rules.all isOfEquality

def isUnsupportedTerm (env : Environment) (e : Expr) : Bool :=
  let usesMethod (e : Expr) := (e.find? fun e => e.isMData && (methodOfProof? env e).isSome).isSome
  let isUnsupported (c : Name) : Bool := !substitutions.contains c &&
    -- An induction or a case split, which needs its own words.
    (Term.elabAsElim.hasTag env c || isTacticInternal env c || unsupportedConsts.contains c ||
      Lean.isRecCore env c || Lean.isAuxRecursor env c || Lean.isNoConfusion env c ||
      Lean.Meta.isMatcherCore env c)
  -- `findExt?` looks once at a part that occurs often.
  (e.findExt? fun
    -- An `if` that is no proof is a part of what is shown.
    | .const c us => if isUnsupported c && !([``ite, ``dite].contains c && us != [.zero]) && !makesObject env c us && (methodOfProof? env (.const c [])).isNone then .found else .done
    | .forallE .. => .done
    -- Why the parts are equal can need words, too.
    | e@(.app ..) => if (methodOfProof? env e).isSome then .done
      else
        let parts := e.getAppArgs.push e.getAppFn
        if parts.any (isMadeUpCongruence env) && parts.any usesMethod then .found else .visit
    | e => if isMadeUpCongruence env e || (methodOfProof? env e).isSome then .done else .visit).isSome

def isReflProof (e : Expr) : Bool :=
  let fn := e.consumeMData.getAppFn
  fn.isConstOf ``Eq.refl || fn.isConstOf ``rfl

/-- Whether Distill has no words for a proof. -/
def isOpaqueProof (env : Environment) (e : Expr) : Bool :=
  isUnsupportedTerm env e || (isReflProof e && (methodOfProof? env e).isNone)

def isProjectionProof (e : Expr) : Bool :=
  let e := e.consumeMData.headBeta
  let fn := e.getAppFn
  fn.isConstOf ``And.left || fn.isConstOf ``And.right ||
  match e with
  | .proj ``And _ _ => true
  | _ => false

partial def isPureLambdaToMVar (e : Expr) : Bool :=
  match e.consumeMData.headBeta with
  | .lam _ _ b _ => isPureLambdaToMVar b
  | .mvar _ => true
  | .app f _ =>
    let fn := f.consumeMData.getAppFn.consumeMData
    fn.isMVar || (fn.isLambda && isPureLambdaToMVar fn)
  | _ => false

def isExtLambdaToMVar (env : Environment) (e : Expr) : Bool :=
  let e := e.consumeMData
  match e.getAppFn.consumeMData.constName? with
  | some c =>
    isExtLemma env c &&
    e.getAppArgs.any (fun a => a.consumeMData.isLambda && isPureLambdaToMVar a)
  | none => false

/-- The extensionality theorem that `proof` starts with, by Lean's own `@[ext]`. -/
def extTheoremUsed? (goal proof : Expr) : MetaM (Option Name) := do
  let some declName := proof.consumeMData.headBeta.getAppFn.constName? | return none
  let some (type, _) := (← whnfR (← instantiateMVars goal)).eq? | return none
  return if (← Ext.getExtTheorems type).any (·.declName == declName) then some declName else none

/-- The proof of the fact that a step adds. `rw [a, b] at h` adds one for each rewrite, and the last
one is what the step is for. -/
partial def extractHaveProof? (e : Expr) : Option Expr :=
  match e.consumeMData with
  | .app (.lam _ _ body _) v =>
    if !isPureLambdaToMVar body then none
    else match extractHaveProof? (body.instantiate1 v) with
      | some last => if isRewriting last && body.hasLooseBVars then some last else some v
      | none => some v
  | .letE _ _ v body _ => if isPureLambdaToMVar body then some v else none
  | _ => none

/-- Proofs that say only that something is true by definition, which is not a theorem to cite. -/
def reflProofs : Array Name := #[``trivial, ``Eq.symm, ``Iff.symm, ``Ne.symm, ``True.intro, ``rfl, ``Eq.refl, ``Iff.rfl,
  ``Iff.refl, ``HEq.refl, ``HEq.rfl]

/-- What `rw`, `simp` and `▸` use to move a fact or a theorem to its place. -/
def rewritingLemmas : Array Name := #[``Eq.mpr, ``Eq.mp, ``of_eq_true, ``of_eq_false, ``eq_true,
  ``eq_false, ``eq_false', ``eq_self, ``propext, ``funext, ``congrArg, ``congrFun, ``congrFun', ``congr,
  ``implies_congr, ``forall_congr, ``implies_congr_ctx, ``implies_dep_congr_ctx, ``forall_prop_congr_dom,
  ``Eq.symm, ``Eq.trans, ``ite_congr, ``dite_congr]

/-- Whether `e` is about `True` or `False` when `claim` is not. Such steps only tidy up what other
rewrites leave. -/
def isTidying (claim e : Expr) : Bool :=
  let mentions (e : Expr) := (e.find? fun e => e.isConstOf ``True || e.isConstOf ``False).isSome
  mentions e && !mentions claim

/-- Lemmas that say nothing to a reader: equal things can take each other's place. -/
def congruences : Array Name := #[``congrArg, ``congrFun, ``congr, ``ne_eq, ``eq_of_heq, ``heq_of_eq, ``Trans.trans]

/-- Whether a theorem only says how "and", "or", "not" and "there is" go together. Rewriting uses such laws by names that nobody knows, such as `exists_or`. -/
def isLawOfLogic (env : Environment) (c : Name) : Bool :=
  let words : List Name := [``And, ``Or, ``Not, ``Iff, ``Exists, ``Eq, ``Ne, ``True, ``False]
  match env.find? c with
  | some (.thmInfo info) => isOfLibrary env c && info.type.getUsedConstants.all words.contains
  | _ => false

/-- Which arguments Lean found by instance resolution. One that is a variable was given to it. -/
def foundByLean (fn : Expr) (args : Array Expr) : MetaM (Array Bool) := do
  let info ← try pure (← getFunInfoNArgs fn args.size).paramInfo catch _ => pure #[]
  return args.mapIdx fun i arg => info[i]?.any (·.isInstImplicit) && !arg.consumeMData.isFVar

/-- Which arguments of the constant `fn` a tactic filled in because they were not given. A term in such a
place is the author's. -/
def filledByTactic (fn : Expr) (args : Array Expr) : MetaM (Array Bool) := do
  let mut type := (fn.constName?.bind (← getEnv).find?).elim fn (·.type)
  let mut found := #[]
  for arg in args do
    found := found.push (type.isForall && type.bindingDomain!.isAutoParam && isTacticProof arg)
    type := if type.isForall then type.bindingBody! else type
  return found

/-- Which arguments of a proof by `fn` do not say why it holds: what Lean found by instance resolution,
and for a congruence lemma, what is not an equation between two of the others. -/
def saysNothing (fn : Expr) (args : Array Expr) : MetaM (Array Bool) := do
  let found ← foundByLean fn args
  if !isMadeUpCongruence (← getEnv) fn then return found
  let isEquation ← forallBoundedTelescope (← inferType fn) args.size fun xs _ => xs.mapM fun x => do
    let type ← inferType x
    let sides? := (type.eq?.map fun (_, a, b) => (a, b)) <|> (type.heq?.map fun (_, a, _, b) => (a, b))
    return sides?.any fun (a, b) => xs.contains a && xs.contains b
  return found.mapIdx fun i isFound => isFound || !(isEquation[i]?.getD true)

/-- `simp` uses copies of lemmas that it has rewritten. This gives the lemma itself. -/
def withoutSimpCopy (e : Expr) : MetaM Expr := do
  let .const c us := e.getAppFn | return e
  let .str _ last := c.eraseMacroScopes | return e
  if !last.startsWith "_simp_" then return e
  let some value := (← getEnv).find? c |>.bind (·.value? (allowOpaque := true)) | return e
  let levels := ((← getEnv).find? c).elim [] (·.levelParams)
  return (value.instantiateLevelParams levels us).beta e.getAppArgs

/-- Whether `e` applies the theorem that is being proved. -/
def isRecursiveCall (e : Expr) : MetaM Bool := do
  let some fn := e.getAppFn.fvarId? | return false
  return ((← getLCtx).find? fn).any (·.isAuxDecl)

/-- What `supportOf` found so far. -/
structure Support where
  found : Array Expr := #[]
  visited : Std.HashSet Expr := {}

/-- `omega` gives a number to everything that a fact says exists, and lists it, also if it does not need it. The fact is only used where something is done with what it says of the
object, and not where the object is one of those numbers. Lean puts such proofs into theorems of their own, and there is nothing to see in the use of one. -/
private partial def withoutIdleObjects (env : Environment) (proof : Expr) : Expr :=
  proof.replace fun e =>
    match e.getAppFn with
    | .const ``Exists.choose _ => if e.getAppNumArgs ≥ 3 then some (mkConst ``True) else none
    | .const c us =>
      if !c.isInternalDetail then none else match env.find? c with
        | some (.thmInfo info) => some <| withoutIdleObjects env ((info.value.instantiateLevelParams info.levelParams us).beta e.getAppArgs)
        | _ => none
    | _ => none

/-- A part of a fact that says "P and Q" in so many words, or such parts together. A reader sees it there. What a definition says is not visible, so
taking a part of that is a step. -/
partial def isVisiblePart (e : Expr) : MetaM Bool := do
  if let (``And.intro, #[_, _, a, b]) := e.consumeMData.getAppFnArgs then return (← isVisiblePart a) && (← isVisiblePart b)
  let inner? := match e.consumeMData with
    | .proj ``And _ inner => some inner
    | e => if e.isAppOfArity ``And.left 3 || e.isAppOfArity ``And.right 3 then some e.appArg! else none
  let some inner := inner? | return e.consumeMData.isFVar
  return (← instantiateMVars (← inferType inner)).consumeMData.isAppOf ``And && (← isVisiblePart inner)

/-- Which of its hypotheses `omega` needs for the statement `type`. Its proof has everything that it came across on the way, and a reader takes each of them for a reason. So
it is asked again without one after the other, the first one first. -/
private def findNeeded (type : Expr) : MetaM (Array Bool) := do
  let around ← getLCtx
  forallTelescope type fun xs claim => withoutModifyingState do
    let isFact ← xs.mapM fun x => do isProp (← inferType x)
    let shows (facts : Array Expr) : MetaM Bool := withoutModifyingState do
      let g ← mkFreshExprSyntheticOpaqueMVar claim
      tryCatchRuntimeEx (withTimeLimit 3000 do
        let some g ← g.mvarId!.falseOrByContra | return true
        g.withContext do
          -- What was supposed for the contradiction is there, too. Nothing else is: what the proof around it knows must not stand in for a fact.
          let others := (← getLocalHyps).filter fun h => !xs.contains h && !around.contains h.fvarId!
          Lean.Elab.Tactic.Omega.omega (facts ++ others).toList g {}
        return true) fun _ => return false
    let all := (xs.zip isFact).filterMap fun (x, isFact) => if isFact then some x else none
    if all.isEmpty || all.size > 12 then return xs.map fun _ => true
    unless ← shows all do return xs.map fun _ => true
    -- Several at once, and only one by one what does not go together. What goes alone goes with the others, so the result is the same as one after the other.
    let rec without (needed some_ : Array Expr) (fuel : Nat) : MetaM (Array Expr) := do
      let rest := needed.filter (!some_.contains ·)
      if ← shows rest then return rest
      let fuel + 1 := fuel | return needed
      if some_.size < 2 then return needed
      let half := some_.size / 2
      without (← without needed (some_.extract 0 half) fuel) (some_.extract half) fuel
    -- All together are not enough, except for a claim that needs none.
    let needed ← without all all 5
    return (xs.zip isFact).map fun (x, isFact) => !isFact || needed.contains x

@[inherit_doc findNeeded]
private def neededByOmega (type : Expr) : MetaM (Array Bool) :=
  -- Variables mean something else in another step.
  if type.hasFVar || type.hasMVar then findNeeded type else cached (·.needed) type (findNeeded type)

/-- `omega` puts its proof into a theorem of its own. If `e` is the use of one, these are the objects in it and the facts that it needs. -/
private def neededOf? (e : Expr) : MetaM (Option (Array Expr)) := do
  let env ← getEnv
  let isOfOmega (e : Expr) : Option ConstantVal := do
    let .const c _ := e.getAppFn | none
    guard (c.isInternalDetail && e.isApp)
    let some (.thmInfo info) := env.find? c | none
    guard (info.value.getUsedConstants.any ((`Lean.Omega).isPrefixOf ·))
    return info.toConstantVal
  let keep (all : Array Expr) (needed : Array Bool) := (all.zip needed).filterMap fun (a, isNeeded) => if isNeeded then some a else none
  -- Where the facts contradict each other, `omega` does not look at the claim. It may need none of them for that.
  if let (some (.lam _ _ body _), some c) := (e.getAppArgs.back?, e.getAppFn.constName?) then
    if [``Decidable.byContradiction, ``Classical.byContradiction].contains c && (isOfOmega body).isSome then
      let facts ← (body.getAppArgs.filter (!·.hasLooseBVars)).filterM fun a => try isProof a catch _ => return false
      let type ← facts.foldrM (init := ← inferType e) fun a type => do mkArrow (← instantiateMVars (← inferType a)) type
      let needed ← neededByOmega type
      if needed.size == facts.size then return some (keep facts needed)
  let some info := isOfOmega e | return none
  let needed ← neededByOmega (info.type.instantiateLevelParams info.levelParams e.getAppFn.constLevels!)
  return if needed.size ≥ e.getAppNumArgs then some (keep e.getAppArgs needed) else none

/-- Each proof by `omega` in `proof`, with only what it needs. The result is no proof. -/
private def onlyNeeded (proof : Expr) : MetaM Expr :=
  Meta.transform proof fun e => return match ← neededOf? e with
    | some needed => .visit (mkAppN (mkConst ``True) needed)
    | none => .continue

/-- There is an object of this type anyway. Of any other, a fact has to say that there is one before a step can use it: what holds "for every x ∈ A" says nothing if A is empty. -/
private def hasObjects (type : Expr) : Bool := type.consumeMData.isConstOf ``Nat || type.consumeMData.isConstOf ``Int

/-- A fact is taken apart, and then nothing that it says is used: only what comes after that is left. This is for a proof that has lost what it does not need, so the result
is no proof either. -/
private partial def withoutIdleParts (proof : Expr) : Expr :=
  proof.replace fun e => do
    let body ← match e.getAppFnArgs with
      | (``Exists.casesOn, #[_, _, _, _, body]) | (``And.casesOn, #[_, _, _, _, body]) => some body.consumeMData
      | _ => none
    let .lam _ type (.lam _ _ inner _) _ := body | none
    let inner := withoutIdleParts inner
    guard (!inner.hasLooseBVar 0 && (!inner.hasLooseBVar 1 || (e.isAppOf ``Exists.casesOn && hasObjects type)))
    return inner.instantiate #[mkConst ``True, mkConst ``True]

/-- A proof that takes "P and Q" apart, with `h.1` and `h.2` for the names that it gives to the parts -/
private def throughParts? (e : Expr) : Option Expr := do
  let args := e.getAppArgs
  let (whole, body) ← match e.getAppFn.constName? with
    | some ``And.casesOn => if args.size ≥ 5 then some (args[3]!, args[4]!) else none
    | some ``And.rec => if args.size ≥ 5 then some (args[4]!, args[3]!) else none
    | _ => none
  -- A tactic leaves marks between the two names.
  let .lam _ _ body _ := body.consumeMData | none
  let .lam _ _ body _ := body.consumeMData | none
  let part (side : Name) := mkApp3 (.const side []) args[0]! args[1]! whole
  return (body.instantiate #[part ``And.right, part ``And.left]).beta (args.extract 5)

/-- What a proof rests on: the facts and theorems in it, each theorem with the arguments that it is
used with. What Lean found by instance resolution is left out, unless it was given. Of a condition that
a tactic can fill in, such as that a limit superior is bounded, only the facts are kept. -/
partial def supportOf (e : Expr) (isByMethod := false) : MetaM (Array Expr) :=
  return (← (if isByMethod then visitMethod e else visit e).run {}).2.found
where
  /-- Look at `e` only once, since a proof uses many parts again and again. -/
  visit (e : Expr) : StateRefT Support MetaM Unit := do
    if (← get).visited.contains e then return
    modify fun s => { s with visited := s.visited.insert e }
    look e
  add (e : Expr) : StateRefT Support MetaM Unit :=
    modify fun s => if s.found.contains e then s else { s with found := s.found.push e }
  /-- The theorems that a method uses are its own business. The facts, also about something smaller in a
  proof by recursion, are the reader's. -/
  onlyFacts (inside : StateRefT Support MetaM Unit) : StateRefT Support MetaM Unit := do
    let (_, inside) ← inside.run {}
    for e in inside.found do if e.isFVar || (← isRecursiveCall e) then add e
  /-- What `omega` does inside can be long, and only the facts that it starts from are of interest. -/
  visitMethod (inner : Expr) : StateRefT Support MetaM Unit := do
    let parts ← IO.mkRef (#[] : Array Expr)
    let inner ← Meta.transform (withoutIdleParts (withoutIdleObjects (← getEnv) (← onlyNeeded (← instantiateMVars inner)))) fun e => do
      unless (e.isAppOfArity ``And.left 3 || e.isAppOfArity ``And.right 3) && (← isVisiblePart e) do return .continue
      parts.modify (·.push e)
      return .done (mkConst ``True)
    -- What a method supposes on its way is its own.
    let here ← getLCtx
    for part in ← parts.get do if (collectFVars {} part).fvarIds.all here.contains then add part
    let facts := (collectFVars {} inner).fvarIds
    let known ← getLCtx
    if facts.any fun x => (known.find? x).any (·.isAuxDecl) then onlyFacts (visit inner) else facts.forM (add ∘ .fvar)
  look (e : Expr) : StateRefT Support MetaM Unit := do
    match e with
    | .mdata _ inner =>
      if (methodOfProof? (← getEnv) e).isNone then return ← visit inner
      visitMethod inner
    | .proj ``And i inner =>
      if ← isVisiblePart e then add (← mkAppM (if i == 0 then ``And.left else ``And.right) #[inner]) else visit inner
    | .proj _ _ e => visit e
    | .fvar _ | .mvar _ => add e
    | .const .. | .app .. =>
      -- From "x ∈ A and y ∈ B", a step can need only one.
      if e.getAppNumArgs ≥ 3 && (e.getAppFn.isConstOf ``And.left || e.getAppFn.isConstOf ``And.right) then
        let part := mkAppN e.getAppFn (e.getAppArgs.extract 0 3)
        if ← isVisiblePart part then
          add part
          return ← (e.getAppArgs.extract 3).forM visit
      -- An object that is taken out of a fact, and nothing that is said of it is used: then neither is the fact.
      if let (``Exists.casesOn, #[_, _, _, _, body]) := e.getAppFnArgs then
        let idle? ← lambdaTelescope body fun xs inner => do
          let (_, inside) ← (visit inner).run { visited := (← get).visited }
          let isObjectFree ← xs[0]?.elim (pure true) fun x => return hasObjects (← inferType x)
          let isAboutIt ← inside.found.anyM fun e => pure (e.hasAnyFVar (xs.contains <| .fvar ·)) <&&> (pure !isObjectFree <||> isProof e)
          return if isAboutIt then none else some (inside.found.filter (!·.hasAnyFVar (xs.contains <| .fvar ·)))
        if let some found := idle? then return ← found.forM add
      -- `obtain ⟨_, h⟩ := k`: what it goes on with are the parts of `k`.
      if let some whole := throughParts? e then return ← visit whole
      -- `(fun congr => congr … h) lemma`, where Lean made up the lemma.
      if e.isHeadBetaTarget && e.getAppArgs.any (isMadeUpCongruence (← getEnv)) then return ← visit e.headBeta
      -- `(fun h => …) h`, which a tactic leaves that puts a fact into the goal and takes it back
      if e.isHeadBetaTarget && e.getAppArgs.all (·.consumeMData.isFVar) then return ← visit e.headBeta
      let original ← withoutSimpCopy e
      if original != e then return ← visit original
      let fn := e.getAppFn
      let args := e.getAppArgs
      if let some needed ← neededOf? e then return ← onlyFacts (needed.forM visit)
      -- What a proof by recursion says about something smaller.
      if ← isRecursiveCall e then return ← add e
      -- What a method has a name for, such as "divisibility of powers", is one reason, however it is applied.
      if let some c := fn.constName? then if isTheorem (← getEnv) c && (methodExplaining? (← getEnv) c).isSome then
        add e
        return ← onlyFacts (args.forM visit)
      if fn.constName?.any (isTacticInternal (← getEnv)) then return ← onlyFacts (args.forM visit)
      if fn.isConst then add e else if isMadeUpCongruence (← getEnv) fn then onlyFacts (visit fn) else visit fn
      for arg in args, isFound in ← saysNothing fn args, isFilled in ← filledByTactic fn args do
        if isFilled then onlyFacts (visit arg) else if !isFound then visit arg
    | .lam .. => lambdaTelescope e fun xs body => do
      let before := (← get).found.size
      visit body
      close xs before
    | .letE n t v b _ =>
      visit v
      let before := (← get).found.size
      withLetDecl n t v fun x => do visit (b.instantiate1 x); close #[x] before
    | _ => return
  /-- Outside a binder, its variable means nothing, so a theorem that is used with it stands alone. What
  was found `before` the binder does not have the variable. -/
  close (xs : Array Expr) (before : Nat) : StateRefT Support MetaM Unit :=
    modify fun s =>
      let inside := (s.found.extract before).filterMap fun e =>
        if !e.hasAnyFVar (xs.contains <| .fvar ·) then some e
        else if e.getAppFn.isConst then some e.getAppFn else none
      { s with found := inside.foldl (init := s.found.take before) fun out e => if out.contains e then out else out.push e }

/-- How to name a theorem in the reason for `claim`: in English, by what it says about these
objects, or in Lean. What it says is no reason if it is the claim itself. -/
def nameTheorem (declName : Name) (used claim : Expr) : MetaM TheoremName := do
  let env ← getEnv
  if let some entry := findByDecl? env declName then return .named entry.phrase
  if let some method := methodExplaining? env declName then return .named method.name
  if let some sentence := citedFact? env declName then return .fact sentence
  -- A theorem of this file is called what its title says: "injective comp" for `injective_comp`.
  let lean : TheoremName ← do
    let .str _ last := privateToUserName declName | pure .leanName
    let isShown := (env.getModuleIdxFor? declName).isNone && last.contains '_'
    let found ← if isShown then try resolveGlobalConst (mkIdent (.mkSimple last)) catch _ => pure [] else pure []
    pure (if found == [declName] then .named (last.replace "_" " ") else .leanName)
  -- The reader has just read what it says, and the name leads back to it.
  if lean matches .named _ then return lean
  let says ← instantiateMVars (← inferType used)
  if says.hasMVar || says.isForall || exprHasRawLeanConst env says then return lean
  if ← withReducible (isDefEq says claim) then return lean
  -- "P ↔ Q and P, so Q" says less than the name of the theorem.
  if let some (p, q) := says.iff? then
    if (← readsTheSame p claim) || (← readsTheSame q claim) then return lean
    if (← getLCtx).any fun d => d.type == p || d.type == q then return lean
  return .statement (← Formula.of says)

/-- A theorem of Distill itself -/
def isFromDistill (env : Environment) (c : Name) : Bool :=
  isTheorem env c && (env.getModuleIdxFor? c).any fun i => (env.header.moduleNames[i.toNat]?).any ((`Distill).isPrefixOf ·)

/-- A lemma that Distill has for its own search, and has no words for. Its name says nothing to a reader, and it is a small step: "since 0 < d and 0 < d * a, 0 < a". -/
def isOwnLemma (env : Environment) (c : Name) : Bool :=
  (findByDecl? env c).isNone && (citedFact? env c).isNone && isFromDistill env c

/-- The theorem that `used` is an application of, if a reader should hear about it. -/
def cite? (declName : Name) (used claim : Expr) : MetaM (Option Citation) := do
  let env ← getEnv
  let some c := used.getAppFn.constName? | return none
  if isObvious env c || (isCommonFact env c && (findByDecl? env c).isNone) || ((findByDecl? env c).isNone && congruences.contains c) then return none
  if let some (definition, _) := declFromEqLikeName env c then
    if definition == ``Ne then return none
    let phrase := (findByDecl? env definition).elim (toString <| privateToUserName definition) (·.phrase)
    return some { declName := definition, name := .named s!"the definition of {phrase}" }
  if isTacticInternal env c || isOwnLemma env c || !isCitableConst env declName c || reflProofs.contains c then return none
  let isProof ←
    match env.find? c with
    | some (.thmInfo _) | some (.axiomInfo _) => isProof used
    | some (.defnInfo _) => if env.isProjectionFn c then isProof used else pure false
    | _ => pure false
  if !isProof then return none
  -- A law of the author's own definition: a reader knows it from there, and not by the name that Lean needs for it.
  if let some info := env.getProjectionFnInfo? c then
    if let some (.ctorInfo ctor) := env.find? info.ctorName then if !isOfLibrary env ctor.induct then
      if let some words := (findByDecl? env ctor.induct).map (·.phrase) <|> (conceptOfName? env ctor.induct).map (·.words) then
        return some { declName := ctor.induct, name := .named s!"the definition of {words}" }
  return some { declName := c, name := ← nameTheorem c used claim }

/-- The method of a proof. `fun x hx => by linarith` is by linear arithmetic, too. -/
private def methodUnderBinders? (env : Environment) : Expr → Option Method
  | .lam _ _ body _ => methodUnderBinders? env body
  | proof => methodOfProof? env proof

private partial def conjunctsOf (e : Expr) : Array Expr :=
  match e.consumeMData.and? with
  | some (p, q) => conjunctsOf p ++ conjunctsOf q
  | none => #[e]

/-- The facts among `known` that say all of `fact`: beside "n^2 = 4k", nobody has to be reminded that "there is an integer y with n^2 = 4y", and beside "a ∣ b" and
"b ∣ c" not of "a ∣ b and b ∣ c". Arithmetic looks at all of them, and so its proof has all. They have to say which object it is that there is.
`∃ _ : i < n, m = 2i` also says that i < n, and nothing else has to. That object has to be in what the step is `about`: when a step chooses one, it is not there yet. -/
private def partsSaidBy? (fact : Expr) (known about : Array Expr) : MetaM (Option (Array Expr)) := do
  let whole := fact.consumeMData
  unless whole.isAppOfArity ``Exists 2 || whole.isAppOfArity ``And 2 do return none
  withoutModifyingState do
    let mut body := whole
    let mut objects := #[]
    let mut parts := []
    repeat
      let (``Exists, #[T, p]) := body.getAppFnArgs | break
      let object ← mkFreshExprMVar T
      objects := objects.push object
      if ← isProp T then parts := T :: parts
      body := (mkApp p object).headBeta.consumeMData
    -- A proof is no object, and its statement is a part.
    parts := body :: parts
    let mut said := #[]
    for _ in [0:20] do
      let part :: rest := parts |
        let isKnown ← objects.allM fun object => do
          if ← isProof object then return true
          let value ← instantiateMVars object
          if value.hasExprMVar then return false
          return !value.hasFVar || about.any fun e => e != fact && (e.find? (· == value)).isSome
        return if isKnown then some said else none
      if let some (p, q) := part.and? then parts := p :: q :: rest
      else
        let some e ← known.findM? fun e => pure (e != fact) <&&> (conjunctsOf e).anyM fun e => withReducible (isDefEq part e) | return none
        said := said.push e
        parts := rest
    return none

/-- These facts, with the parts that the proof has names for in place of each that says no more than they do. What is `open_` is still to be shown, and stays as it is.
They are looked at one after the other, and what has been replaced stands for nothing any more: of two facts that say the same, one stays. -/
private def inParts (known : LocalContext) (claim : Expr) (cited open_ : Array Expr) : MetaM (Array Expr) := do
  let mut named := #[]
  for d in known do if !d.isImplementationDetail then if ← isProp d.type then named := named.push (← instantiateMVars d.type)
  let mut facts := cited
  let mut gone := #[]
  for fact in cited do
    if open_.contains fact then continue
    -- What is cited anyway comes first.
    let some parts ← partsSaidBy? fact ((facts ++ named).filter (!gone.contains ·)) (cited.push claim) | continue
    gone := gone.push fact
    facts := facts.flatMap fun e => if e == fact then parts.foldl (fun new p => if new.contains p || facts.contains p then new else new.push p) #[] else #[e]
  return facts

/-- Read from a proof of `claim` which facts it uses and the reason to give: the method that made it,
the theorems in it, or else the definition that it unfolds. -/
def analyzeProofTerm (declName : Name) (lctxBefore : LocalContext) (claim val : Expr)
    (method? : Option Method := none) (inRewriting := false) (withOpen := true) : MetaM (Array Expr × Reason) := do
  let val ← instantiateMVars val
  let val := (extractHaveProof? val).getD val
  let isByMethod := method?.any (!·.unfolds) && !val.hasMVar && !isTacticProof val
  let method? := method? <|> methodUnderBinders? (← getEnv) val
  -- "Since x ∈ A and x ∈ B, x ∈ A" says where it is from.
  let isPart ← pure !val.consumeMData.isFVar <&&> isVisiblePart val <&&> withReducible do isDefEq (← inferType val) claim
  let env ← getEnv
  let support ← if isPart then pure ((collectFVars {} val).fvarIds.map .fvar) else supportOf val isByMethod
  -- Nobody writes these, so `simp` did, also if its proof is inside of something else, such as a case.
  let isSimp := support.any fun e => e.getAppFn.constName?.any [``of_eq_true, ``of_eq_false, ``congrFun', ``eq_self].contains
  let isRewriting := inRewriting || isSimp || isRewriting val
  let mut facts : Array LocalDecl := #[]
  let mut claims : Array Expr := #[]
  let mut theorems : Array Citation := #[]
  let mut parts : Array Expr := #[]
  for used in support do
    if (used.isAppOfArity ``And.left 3 || used.isAppOfArity ``And.right 3) && (← isVisiblePart used) then
      if (collectFVars {} used).fvarIds.all lctxBefore.contains then parts := parts.push (← instantiateMVars (← inferType used))
    else if ← isRecursiveCall used then claims := claims.push (← instantiateMVars (← inferType used)).headBeta
    else if let some d := used.fvarId?.bind lctxBefore.find? then
      -- "Let R be a ring" is no fact that somebody has to be reminded of.
      if !d.isImplementationDetail && (← isProp d.type) && (← conceptOf? d.type [.ofType]).isNone then facts := facts.push d
    else if used.isMVar then
      if withOpen && (← isProof used) then claims := claims.push (← inferType used)
    else if method?.isSome then continue
    else if isRewriting && used.getAppFn.constName?.any rewritingLemmas.contains then continue
    else if isRewriting && used.getAppFn.constName?.any fun c => isLawOfLogic env c && (citedFact? env c).isNone && (findByDecl? env c).isNone then continue
    else if let some citation ← cite? declName used claim then
      let isNews := !isRewriting || !isTidying claim (← instantiateMVars (← inferType used))
      if isNews && !theorems.any (·.declName == citation.declName) then theorems := theorems.push citation
  let types := (facts.qsort (·.index < ·.index)).map (·.type) ++ parts ++ claims
  let cited ← types.foldlM (init := #[]) fun out type => do
    let type ← instantiateMVars type
    return if out.contains type then out else out.push type
  let cited ← inParts lctxBefore (← instantiateMVars claim) cited (← claims.mapM (instantiateMVars ·))
  -- "Since x is odd and y is odd, and x is odd"
  let cited := cited.filter fun part => !cited.any fun whole => whole != part && (conjunctsOf whole).contains part.consumeMData
  let definition? ← if !theorems.isEmpty then pure none else
    if method?.any (!·.unfolds) || (isRewriting && !cited.isEmpty) then pure none else
    unfoldedConcept? val claim (support.filterMap (·.getAppFn.constName?)) cited
  let method? ← method?.filterM fun m => do
    if !m.unfolds then return true
    -- "x = x" needs no reason.
    return definition?.isNone && !(← readsTheSame (← inferType val) claim)
  return (cited, { theorems, definition?, method? })

/-- The facts and the theorems in a proof that there are no words for. They say what the step rests on, whatever it is about. What is still open in it is the rest of the
proof, and no fact. Nothing is said if that would leave out what the proof rests on: a theorem of the author's that nobody can cite, such as a private one, or the theorem
itself, since without the induction that this stands for it would be circular. -/
def usesOf (declName : Name) (lctx : LocalContext) (claim proof : Expr) : MetaM (Array Formula × Reason) := do
  if proof.getUsedConstants.contains declName || hasSorry proof then return (#[], {})
  let (facts, reason) ← analyzeProofTerm declName lctx claim proof (withOpen := false)
  let env ← getEnv
  let isUncited (used : Expr) : MetaM Bool := do
    let some c := used.getAppFn.constName? | return false
    if isOfLibrary env c || reason.theorems.any (·.declName == c) then return false
    if env.find? c matches some (.ctorInfo _) | some (.recInfo _) | some (.inductInfo _) then return false
    -- What belongs to taking an object or a fact apart, which Lean makes for every type
    if isAuxRecursor env c || isNoConfusion env c || Meta.isMatcherCore env c then return false
    isProof used
  if ← (← supportOf proof).anyM isUncited then return (#[], {})
  return (← (facts.filter (· != claim)).mapM (Formula.of ·), { reason with definition? := none })
where
  hasSorry (e : Expr) := e.hasSorry || e.getUsedConstants.contains ``sorryAx

/-- Whether tactics inside a proof found more theorems than a reader can follow. What the author named
does not count, nor what a method uses. -/
def hidesTheorems (declName : Name) (claim proof : Expr) (reason : Reason) : MetaM Bool := do
  if reason.theorems.size ≤ 3 then return false
  let env ← getEnv
  let written := proof.replace fun e =>
    if isTacticProof e && (methodOfProof? env e).isNone then some (mkConst ``True.intro) else none
  let (_, named) ← analyzeProofTerm declName (← getLCtx) claim written
  return reason.theorems.size > named.theorems.size + 3

/-- Whether a proof needs no step of its own: a fact, or a theorem that is used without any. Neither
does a comparison of numbers, such as `0 < 1`, that a tactic checked. -/
def isTrivialProofArg (e : Expr) : MetaM Bool := do
  if !e.hasFVar && e.consumeMData.getAppFn.constName?.any (isTacticInternal (← getEnv)) then return true
  if (methodOfProof? (← getEnv) e).isSome then return false
  let e := e.consumeMData
  if e.isFVar || e.isConst || (← isRecursiveCall e) then return true
  -- What holds by definition says which example `⟨0, rfl⟩` is about.
  if e.getAppFn.constName?.any reflProofs.contains then return false
  -- `h a b` is the fact h about a and b.
  unless e.isApp && (e.getAppFn.isConst || e.getAppFn.isFVar) do return false
  return !(← e.getAppArgs.anyM fun a => return !a.hasLooseBVars && (← isProof a))

def collectDirectProofArgs (e : Expr) : MetaM (Array (Expr × Expr)) := do
  let e := e.consumeMData
  if !e.isApp then return #[]
  let fn := e.getAppFn.consumeMData
  let args := e.getAppArgs
  if fn.isConstOf ``And.intro && args.size == 4 then
    return #[(args[2]!, ← instantiateMVars args[0]!), (args[3]!, ← instantiateMVars args[1]!)]
  if fn.isConstOf ``Or.inl && args.size == 3 then
    return #[(args[2]!, ← instantiateMVars args[0]!)]
  if fn.isConstOf ``Or.inr && args.size == 3 then
    return #[(args[2]!, ← instantiateMVars args[1]!)]
  let mut out : Array (Expr × Expr) := #[]
  for a in args, i in [0:args.size], isFound in ← saysNothing fn args, isFilled in ← filledByTactic fn args do
    if isFound || isFilled then continue
    let aTy ← try instantiateMVars (← inferType a) catch _ => continue
    -- `⟨k, h⟩` is written for what is asked for, which is that a is even, and not that there is a k.
    let aTy ← if !a.consumeMData.isAppOf ``Exists.intro then pure aTy else
      try let .forallE _ asked _ _ ← whnf (← inferType (mkAppN fn (args.extract 0 i))) | pure aTy
          pure (← instantiateMVars asked).headBeta
      catch _ => pure aTy
    if ← try isProp aTy catch _ => pure false then
      out := out.push (a, aTy)
  return out

end Distill.Informalize
