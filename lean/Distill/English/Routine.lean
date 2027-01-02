import Distill.Core.Arithmetic
import Distill.Core.TimeLimit
import Distill.Core.Connectives
import Distill.Core.Phrase
import Distill.English.Methods
import Distill.English.Script
import Distill.English.Polynomial
import Distill.English.Powers

/-!
# Routine steps

What a textbook leaves to the reader between two claims: unfold the definitions that they are about,
name the objects that a fact says exist, say which object shows that something exists, and do algebra.

    from `odd x` to `∃ a, x = 2 * a + 1`, or from `x * y = 2 * (2 * a * b + a + b) + 1` to `odd (x * y)`

The search is small and always the same: a definition is unfolded, a fact is taken apart, and an object
is one that the facts and the claim already mention. Each part is closed by a tactic of Lean. The result
is a script of ordinary tactics, for Code view.
-/

namespace Distill

/-! "n = 2 * k + 1 for some k" says what remainder `n` has. In this form, arithmetic can compare "odd" with "not even". -/

theorem exists_eq_mul (n c : Int) : (∃ k, n = c * k) ↔ c ∣ n := Iff.rfl
theorem exists_eq_mul_add (n c d : Int) : (∃ k, n = c * k + d) ↔ c ∣ n - d := by
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, by omega⟩
  · rintro ⟨k, h⟩; exact ⟨k, by omega⟩

end Distill

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

def expandUnfoldNames (env : Environment) (declName : Name) : List Name :=
  ((getUnfoldAliases env declName).toList ++ [declName]).eraseDups

/-- Run `dsimp` on the goal target and propositional hypotheses using registered definitions, returning unfolded names. -/
def dsimpGoalWithRegistryTracked (g : MVarId) : TacticM (MVarId × Array Name) := do
  let env ← getEnv
  let mentioned ← g.withContext do
    let facts ← (← getLCtx).decls.toArray.filterMapM fun d? => do
      let some d := d? | return none
      return if !d.isImplementationDetail && (← isProp d.type) then some d.type else none
    (facts.push (← g.getType)).mapM (instantiateMVars ·)
  let mut simpThms : SimpTheorems := {}
  let mut allUnfold : Array Name := #[]
  for concept in reachableConcepts env mentioned do
    for u in expandUnfoldNames env concept do
      if !allUnfold.contains u then
        allUnfold := allUnfold.push u
        try simpThms ← simpThms.addDeclToUnfold u catch _ => pure ()
  let ctx ← Simp.mkContext (config := {}) (simpTheorems := #[simpThms])
    (congrTheorems := ← getSimpCongrTheorems)
  let (tgt', stats0) ← g.withContext (Meta.dsimp (← g.getType) ctx)
  let mut stats := stats0
  let mut cur ← g.replaceTargetDefEq tgt'
  for decl in (← cur.withContext getLCtx).decls.toList.filterMap id do
    if !decl.isImplementationDetail && (← cur.withContext (isProp decl.type)) then
      let (ty', st') ← cur.withContext (Meta.dsimp decl.type ctx #[] stats)
      stats := st'
      try cur ← cur.replaceLocalDeclDefEq decl.fvarId ty' catch _ => pure ()
  let tgtWhnf ← cur.withContext (whnf (← cur.getType))
  if tgtWhnf.isAppOfArity ``And 2 || tgtWhnf.isAppOfArity ``Or 2 ||
     tgtWhnf.isAppOfArity ``Exists 2 || tgtWhnf.isForall || tgtWhnf.isConstOf ``False then
    try cur ← cur.replaceTargetDefEq tgtWhnf catch _ => pure ()
  let mut usedUnfolds : Array Name := #[]
  for orig in stats.usedTheorems.toArray do
    if let .decl d _ _ := orig then
      for u in allUnfold do
        if (d == u || d.getPrefix == u) && !usedUnfolds.contains u then
          usedUnfolds := usedUnfolds.push u
  return (cur, usedUnfolds)

/-! ## The search -/

/-- Run a tactic that is written as text, on `g` alone. `none` if it fails. -/
private def run? (g : MVarId) (lean : String) (heartbeats : Nat := 4000) : TacticM (Option (List MVarId)) := do
  let .ok stx := Parser.runParserCategory (← getEnv) `tactic lean | return none
  let saved ← saveState
  let goals ← getGoals
  let act : TacticM (Option (List MVarId)) := do
    setGoals [g]
    let messages ← Core.getMessageLog
    Term.withoutErrToSorry <| withoutRecover <| withEnableInfoTree false <| evalTactic stx
    Core.setMessageLog messages
    let left ← getGoals
    setGoals goals
    return some left
  let left? ← tryCatchRuntimeEx (withTimeLimit heartbeats act) fun _ => return none
  if left?.isNone then restoreState saved
  return left?

/-- Whether a tactic that is written as text closes `g`. -/
def closes (g : MVarId) (lean : String) (heartbeats : Nat := 4000) : TacticM Bool := do
  let close (g : MVarId) : TacticM Bool := do
    let saved ← saveState
    let done := (← run? g lean heartbeats) == some []
    if !done then restoreState saved
    return done
  if ["omega", "grind", "grobner"].contains lean then closesDirectly g close else close g

/-- Putting one thing in place of another changes every fact about it, so all of them look as if they were needed. This is `g` without those that are not, if
`lean` closes it. -/
private def withoutIdle (g : MVarId) (lean : String) : TacticM MVarId := do
  let before ← saveState
  let isEnough ← closes g lean
  restoreState before
  unless isEnough do return g
  let mut g := g
  let facts ← g.withContext do (← getLCtx).decls.toArray.reverse.filterMap id |>.filterM fun d => return !d.isImplementationDetail && (← isProp d.type)
  for d in facts.extract 0 12 do
    let known ← saveState
    let fewer ← g.tryClear d.fvarId
    if fewer == g then continue
    let tried ← saveState
    if ← closes fewer lean then
      restoreState tried
      g := fewer
    else restoreState known
  return g

/-- Close `g` with one of the tactics. Returns it, with the facts that it used. -/
private def closeWith? (g : MVarId) (tactics : List String) : TacticM (Option Line) := g.withContext do
  for lean in tactics do
    let g ← if lean.startsWith "(subst " then withoutIdle g lean else pure g
    if ← closes g lean then
      let proof := (← instantiateMVars (.mvar g)).consumeMData
      let isShadowed (d : LocalDecl) : MetaM Bool := return d.userName.hasMacroScopes ||
        ((← getLCtx).findFromUserName? d.userName).any (·.fvarId != d.fvarId)
      if let .fvar x := proof then
        let d ← x.getDecl
        if !(← isShadowed d) then return some <| .give (.term (toString d.userName) #[d.userName])
      let mut uses := #[]
      for x in (collectFVars {} proof).fvarIds do
        if let some d := (← getLCtx).find? x then
          -- A proof by `omega` lists every number that it knows of.
          if !d.isImplementationDetail && (lean != "omega" || (← isProp d.type)) then uses := uses.push d.userName
      if lean.startsWith "apply " || lean.startsWith "(refine " then
        if ← isSimpleProofExpr proof then
          return some <| .give (.term (← formatCleanProofTerm proof) uses)
      return some (.tactic lean uses)
  return none

/-- `e`, where `a ∣ b` says that `b = a * k` for some `k`, and `y ∈ {f x | x ∈ A}` that there is such an `x`. -/
private def asExistence (e : Expr) : MetaM Expr := do
  let e := (← instantiateMVars e).consumeMData
  if !(e.isAppOf ``Dvd.dvd || e.isAppOf ``Membership.mem) then return e
  let e' ← whnf e
  return if e'.isAppOfArity ``Exists 2 then e' else e

/-- The facts that say that something exists, or say two things. -/
private def composite? (g : MVarId) (done : Array Name := #[]) : MetaM (Option LocalDecl) := g.withContext do
  (← getLCtx).decls.toArray.filterMap id |>.findM? fun d => do
    if d.isImplementationDetail || done.contains d.userName || !(← isProp d.type) then return false
    let type ← asExistence d.type
    return type.isAppOfArity ``Exists 2 || type.isAppOfArity ``And 2

/-- A name that is not used, also not by a fact that was taken apart before. -/
private def freshName (base : String) (taken : Array Name) : MetaM Name := do
  let lctx ← getLCtx
  let free (n : Name) := !lctx.usesUserName n && !taken.contains n
  return ((List.range 60).map fun i => Name.mkSimple (if i == 0 then base else s!"{base}{i}")).find? free
    |>.getD (.mkSimple base)

/-- Take apart what the facts say, as far as it goes without cases. `taken` are names that are not to be used
again: a script is easier to read, and to shorten, if a name always means the same. -/
private partial def takeApart (g : MVarId) (taken : Array Name) (fuel : Nat := 12) (done : Array Name := #[]) :
    TacticM (MVarId × Script) := do
  let some d ← composite? g done | return (g, #[])
  if fuel == 0 then return (g, #[])
  let type ← g.withContext (asExistence d.type)
  let taken := taken.push d.userName
  let (a, b) ← g.withContext do
    if type.isAppOfArity ``Exists 2 then
      let x := match type.appArg! with
        | .lam x .. => cleanBinderName x false
        | _ => "x"
      return (← freshName x taken, ← freshName "h" taken)
    let a ← freshName "h" taken
    return (a, ← freshName "h" (taken.push a))
  -- `a ∣ b` can be needed as it is, too.
  let isKept := (← instantiateMVars d.type).consumeMData.isAppOf ``Dvd.dvd
  let line := Line.obtain (.parts #[.name a, .name b]) d.userName isKept
  let some [g'] ← run? g (Script.write #[line]) | return (g, #[])
  let (g', more) ← takeApart g' (taken ++ #[a, b]) (fuel - 1) (if isKept then done.push d.userName else done)
  return (g', #[line] ++ more)

/-- The facts that are known, by name. -/
private def factsOf : MetaM (Array (Name × Expr)) := do
  (← getLCtx).decls.toArray.filterMap id |>.filterMapM fun d => do
    if d.isImplementationDetail || !(← isProp d.type) then return none
    return some (d.userName, ← instantiateMVars d.type)

/-- Run a tactic that changes facts, and say which ones and whether it changed the goal. `none` if it changes
nothing, and `some none` if that closes the goal. -/
private def rewriteAll? (g : MVarId) (lean : String) : TacticM (Option (Option (MVarId × Line))) := do
  let before ← g.withContext factsOf
  match ← run? g s!"{lean} at *" with
  | some [g'] =>
    let after ← g'.withContext factsOf
    let changed := after.filterMap fun (n, type) => if before.contains (n, type) then none else some n
    let goal := (← instantiateMVars (← g.getType)) != (← instantiateMVars (← g'.getType))
    return some (some (g', .rewrite lean changed goal))
  | some [] => return some none
  | _ => return none

/-- The terms of type `type` in `e` that could be the object that is asked for. -/
private partial def termsOf (type : Expr) (e : Expr) : MetaM (Array Expr) := do
  let mut found := #[]
  let mut left := #[e]
  repeat
    let some e := left.back? | break
    left := left.pop
    if found.size > 60 then break
    let e := e.consumeMData
    match e with
    | .app .. | .fvar _ =>
      if !e.hasLooseBVars && !found.contains e then
        if ← try withReducible (isDefEq (← inferType e) type) catch _ => pure false then
          if !e.isAppOf ``OfNat.ofNat then found := found.push e
      -- Instances and types are arguments too, but have no such terms.
      for a in e.getAppArgs do if a.isApp || a.isFVar then left := left.push a
    | .lam _ _ b _ | .forallE _ _ b _ => left := left.push b
    | _ => pure ()
  return found

/-- `1` for `2 * 0 + 1`, and `a` for `a + 0`. -/
private partial def withoutZeros (e : Expr) : MetaM Expr := do
  let (f, #[_, _, _, _, a, b]) := e.getAppFnArgs | return e
  let (a, b) := (← withoutZeros a, ← withoutZeros b)
  let e := mkAppN e.getAppFn (e.getAppArgs.set! 4 a |>.set! 5 b)
  match f, a.nat?, b.nat? with
  | ``HMul.hMul, some 0, _ => return a
  | ``HMul.hMul, _, some 0 => return b
  | ``HMul.hMul, some 1, _ => return b
  | ``HMul.hMul, _, some 1 => return a
  | ``HAdd.hAdd, some 0, _ => return b
  | ``HAdd.hAdd, _, some 0 | ``HSub.hSub, _, some 0 => return a
  | ``HAdd.hAdd, some m, some n => mkNumeral (← inferType e) (m + n)
  | ``HMul.hMul, some m, some n => mkNumeral (← inferType e) (m * n)
  | _, _, _ => return e

/-- `(l - r) / c` for `l = c * k + r`, which is what `k` has to be if there is one. -/
private def solved? (x : Expr) (equation : Expr) : MetaM (Option Expr) := do
  let some (type, l, r) := equation.eq? | return none
  unless type.isConstOf ``Int || type.isConstOf ``Nat do return none
  let (l, r) := if l.containsFVar x.fvarId! then (r, l) else (l, r)
  if l.containsFVar x.fvarId! then return none
  let zero ← mkNumeral type 0
  let some product := r.find? fun s => s.isAppOfArity ``HMul.hMul 6 && (s.appArg! == x || s.appFn!.appArg! == x)
    | do
      -- `l = k + 2`
      unless r.isAppOfArity ``HAdd.hAdd 6 do return none
      let isSum := (r.appArg! == x) != (r.appFn!.appArg! == x)
      let other := if r.appArg! == x then r.appFn!.appArg! else r.appArg!
      if isSum && !other.containsFVar x.fvarId! then return some (← mkAppM ``HSub.hSub #[l, other])
      return none
  let c := if product.appArg! == x then product.appFn!.appArg! else product.appArg!
  if c.containsFVar x.fvarId! || c.nat?.isNone then return none
  let rest ← withoutZeros (r.replaceFVar x zero)
  let top ← if rest.nat? == some 0 then pure l else mkAppM ``HSub.hSub #[l, rest]
  return some (← mkAppM ``HDiv.hDiv #[top, c])

/-- What `x` has to be in `l = c * x + r`, as a sum of products: `2 * k * k + 2 * k` for `a * a = 2 * x + 1`, where
`a = 2 * k + 1`. -/
private def solvedByAlgebra? (x : Expr) (equation : Expr) : MetaM (Option Expr) := do
  let some (type, l, r) := equation.eq? | return none
  unless type.isConstOf ``Int || type.isConstOf ``Nat do return none
  if l.containsFVar x.fvarId! then return none
  let some product := r.find? fun s => s.isAppOfArity ``HMul.hMul 6 && (s.appArg! == x || s.appFn!.appArg! == x)
    | return none
  let c := if product.appArg! == x then product.appFn!.appArg! else product.appArg!
  if c.containsFVar x.fvarId! then return none
  polynomialQuotient? type l (r.replaceFVar x (← mkNumeral type 0)) c

/-- The products of two objects that facts name: `c = m * n * a` from `b = m * a` and `c = n * b`. -/
private def productsOf (type : Expr) (vars : Array Expr) : MetaM (Array Expr) := do
  unless type.isConstOf ``Int || type.isConstOf ``Nat do return #[]
  let vars := (vars.reverse.toList.take 4).toArray
  let mut found := #[]
  for a in vars, i in [0:vars.size] do
    for b in vars.extract (i + 1) vars.size do found := found.push (← mkAppM ``HMul.hMul #[a, b])
  return found

/-- The parts of "there are y and z such that P and Q", for any `y` and `z`. -/
private partial def partsOf (e : Expr) : MetaM (Array Expr) := do
  if e.isAppOfArity ``Exists 2 then
    return ← partsOf (mkApp e.appArg! (← mkFreshExprMVar e.appFn!.appArg!)).headBeta
  if let some (p, q) := e.and? then return (← partsOf p) ++ (← partsOf q)
  return #[e]

/-- What `x` could be, so that `body` holds: the likeliest first. -/
private def candidates (type : Expr) (body : Expr → MetaM Expr) : MetaM (Array Expr) := do
  let facts := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail)
  let mut found := #[]
  -- What makes a part of the claim one of the facts.
  let x ← mkFreshExprMVar type
  for part in ← partsOf (← body x) do
    -- A part that does not mention the object says nothing about what it is.
    if (part.find? (· == x)).isNone then continue
    for d in facts do
      let saved ← saveState
      if ← (withReducible (isDefEq part d.type)) then
        let v ← instantiateMVars x
        if !v.hasExprMVar then found := found.push v
      saved.restore
  -- What the first part says is the likeliest. A later one, as in "b = a + k for some k ≥ 0", comes after everything that has a name.
  let solve (which : List Expr → List Expr) (solved? : Expr → Expr → MetaM (Option Expr)) : MetaM (Option Expr) := withLocalDeclD `x type fun x => do
    for part in which (ConnTree.ofVisible ``And (← body x)).leaves.toList do
      if let some v ← solved? x part then return if v.containsFVar x.fvarId! then none else some v
    return none
  let equation? ← solve (·.take 1) solved?
  let algebra? ← solve (·.take 1) solvedByAlgebra?
  let later? := (← solve (·.drop 1) solved?) <|> (← solve (·.drop 1) solvedByAlgebra?)
  let mut others := #[]
  for d in facts.reverse do
    if ← isProp d.type then others := others ++ (← termsOf type (← instantiateMVars d.type))
    else if ← withReducible (isDefEq d.type type) then others := others.push d.toExpr
  let vars ← facts.filterM fun d => withReducible (isDefEq d.type type)
  others := others ++ (← termsOf type (← body x)) ++ (← productsOf type (vars.map (·.toExpr)))
  -- `n ∣ 0`, because `0 = n * 0`, and `n ∣ n`
  if type.isConstOf ``Int || type.isConstOf ``Nat then
    others := others ++ #[← mkNumeral type 0, ← mkNumeral type 1]
  let all := found ++ equation?.toArray ++ algebra?.toArray ++ others ++ later?.toArray
  return (all.filter (!·.hasExprMVar)).foldl (init := #[]) fun out e => if out.contains e then out else out.push e

/-- A general fact, such as `∀ x y, R x y → R y x`, for the facts that are known. -/
private def generalFacts (goal : Expr) : MetaM (List String) := do
  let mut general := []
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← isProp d.type) then
      let type := (← instantiateMVars d.type).consumeMData
      if type.isForall && type.getForallBody.getAppFn == goal.getAppFn then
        general := s!"apply {d.userName} <;> first | assumption | omega | (and_intros <;> assumption)" :: general
  return general

/-- All parts of `e`, up to a limit -/
private def subterms (e : Expr) : Array Expr := Id.run do
  let mut found := #[]
  let mut left := #[e]
  repeat
    let some e := left.back? | break
    left := left.pop
    if found.size > 200 then break
    found := found.push e
    match e with
    | .app f a => left := left ++ #[f, a]
    | .mdata _ e | .proj _ _ e => left := left.push e
    | .lam _ t b _ | .forallE _ t b _ => left := left ++ #[t, b]
    | _ => pure ()
  return found

/-- Whether arithmetic shows `claim` from what is known -/
private def byArithmetic (claim : Expr) : MetaM Bool := withoutModifyingState do
  let g ← mkFreshExprMVar claim
  try
    let some g' ← g.mvarId!.falseOrByContra | return true
    g'.withContext do Lean.Elab.Tactic.Omega.omega (← getLocalHyps).toList g' {}
    return true
  catch _ => return false

/-- "2^n = 8·2^(n-3)": of two powers of one number, the larger is a multiple of the other, if it is known by how much their exponents differ. Lean for these
facts, one for each such pair in `claims`. -/
private def powersOfSameBase (claims : Array Expr) : MetaM (Array String) := do
  let mut powers : Array (Expr × Expr) := #[]
  for e in claims.flatMap subterms do
    let (``HPow.hPow, #[T, _, _, _, b, n]) := e.getAppFnArgs | continue
    if e.hasLooseBVars || !(T.isConstOf ``Int || T.isConstOf ``Nat) || !n.hasFVar || powers.contains (b, n) then continue
    powers := powers.push (b, n)
  let all := powers
  powers := all.filter fun (b, n) => all.any fun (c, m) => b == c && n != m
  if powers.size > 6 then return #[]
  let mut facts : Array String := #[]
  for (b, n) in powers do for (c, m) in powers do
    if b != c || n == m || facts.size ≥ 3 then continue
    for k in [1:9] do
      if ← byArithmetic (← mkEq n (← mkAdd m (mkNatLit k))) then
        let suffix := if (← inferType b).isConstOf ``Nat then "_nat" else ""
        facts := facts.push s!"have := Distill.pow_add_eq{suffix} ({← ppExprClean b}) {k} ({← ppExprClean m}) ({← ppExprClean n}) (by omega)"
        break
  return facts

/-- For an equation of integers with powers such as `b ^ n`, where `b = 2 * y` is known: `b ^ n = 2 ^ n * y ^ n`, and the same for `b / 3` if 3 divides `b`.
With these, it is algebra, also if both sides have to be divided by the common factor `2 ^ n`. -/
def powersOfMultiples (goal : Expr) : MetaM (List String) := do
  let some (T, _) := goal.eq? | return []
  unless T.isConstOf ``Int do return []
  let facts ← (← getLCtx).decls.toArray.filterMap id |>.filterM fun d => return !d.isImplementationDetail && (← isProp d.type)
  let known ← facts.mapM fun d => return (d.userName, (← instantiateMVars d.type).consumeMData)
  let equations := (known.filterMap fun (_, type) => if type.eq?.isSome || type.and?.isSome then some type else none).push goal
  let mut powers : Array (Expr × Expr) := #[]
  for e in equations.flatMap subterms do
    let (``HPow.hPow, #[T, _, _, _, b, n]) := e.getAppFnArgs | continue
    -- Of `b ^ 2`, other methods know enough, and not of `(b / 3) ^ 2`.
    if e.hasLooseBVars || !T.isConstOf ``Int || !(n.hasFVar || b.isAppOf ``HDiv.hDiv) || powers.contains (b, n) then continue
    powers := powers.push (b, n)
  if powers.size > 12 then return []
  let mut lines : Array String := #[]
  let mut factors : Array String := #[]
  for (b, n) in powers do
    let exponent ← ppExprClean n
    let base ← ppExprClean b
    -- `b / 3`
    if let (``HDiv.hDiv, #[_, _, _, _, whole, k]) := b.getAppFnArgs then
      if (k.nat?.any (· > 1)) && (← byArithmetic (← mkAppM ``Dvd.dvd #[k, whole])) then
        let (whole, k) := (← ppExprClean whole, ← ppExprClean k)
        lines := lines.push s!"have : ({whole}) ^ ({exponent}) = {k} ^ ({exponent}) * ({base}) ^ ({exponent}) := (by rw [← Int.mul_pow, Int.mul_ediv_cancel' (show ({k} : Int) ∣ {whole} by omega)])"
        factors := factors.push s!"({k} : Int) ^ ({exponent})"
      continue
    -- `2 * y`
    if let (``HMul.hMul, #[_, _, _, _, k, _]) := b.getAppFnArgs then
      if k.nat?.any (· > 1) then
        lines := lines.push s!"have : ({base}) ^ ({exponent}) = _ := Int.mul_pow"
        factors := factors.push s!"({← ppExprClean k} : Int) ^ ({exponent})"
      continue
    -- `b`, where `b = 2 * y`
    let some (h, k, _) := known.findSome? fun (h, type) => do
        let (_, l, r) ← type.eq?
        guard (l == b)
        let (``HMul.hMul, #[_, _, _, _, k, y]) := r.getAppFnArgs | none
        guard !(r.containsFVar (← b.fvarId?))
        return (h, k, y)
      | continue
    lines := lines.push s!"have : ({base}) ^ ({exponent}) = _ := (by rw [{h}, Int.mul_pow])"
    if k.nat?.any (· > 1) then factors := factors.push s!"({← ppExprClean k} : Int) ^ ({exponent})"
  if lines.isEmpty then return []
  let same ← powersOfSameBase equations
  let start := "; ".intercalate (lines ++ same).toList
  let divided := factors.toList.eraseDups.map fun k => s!"({start}; refine Int.eq_of_mul_eq_mul_left (a := {k}) (Int.pow_ne_zero (by decide)) ?_; grobner)"
  return s!"({start}; grobner)" :: divided

/-- "8 divides 2^(n+1) x^n + 3 · 2^n y^n", where `n ≥ 3`: it divides a factor of each part, which is a number or the power of one. -/
private partial def divisibleParts (goal : Expr) : MetaM (List String) := do
  let (``Dvd.dvd, #[.const ``Int _, _, d, e]) := goal.consumeMData.getAppFnArgs | return []
  let some d := d.nat? | return []
  unless d > 1 && d < 1000 do return []
  let rec go (e : Expr) : MetaM (Option String) := do
    match e.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``HSub.hSub, #[_, _, _, _, a, b]) =>
      let some p ← go a | return none
      let some q ← go b | return none
      return some s!"(Int.dvd_{if e.isAppOf ``HAdd.hAdd then "add" else "sub"} {p} {q})"
    | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      if let some p ← go a then return some s!"(Int.dvd_mul_of_dvd_left {p})"
      return (← go b).map fun q => s!"(Int.dvd_mul_of_dvd_right {q})"
    | (``HPow.hPow, #[_, _, _, _, b, n]) =>
      let some c := b.nat? | return none
      if c < 2 || !n.hasFVar then return none
      let some k := (List.range 11).find? fun k => c ^ k % d == 0 | return none
      unless ← byArithmetic (← mkAppM ``LE.le #[mkNatLit k, n]) do return none
      return some s!"(Int.dvd_trans (show ({d} : Int) ∣ {c} ^ {k} by decide) (Distill.pow_dvd_pow {c} {c} {k} ({← ppExprClean n}) (by omega) (Int.dvd_refl _)))"
    | _ =>
      let some c := e.nat? | return none
      return if c % d == 0 then some s!"(show ({d} : Int) ∣ {c} by decide)" else none
  let some proof ← go e.consumeMData | return []
  return [s!"exact {proof}"]

/-- The tactics that can close what is left of a routine step. -/
private def closers (goal : Expr) : MetaM (List String) := do
  let isEquation := goal.isAppOfArity ``Eq 3
  let general ← generalFacts goal
  -- Orders on other numbers than `omega` knows.
  let equations ← rewritings goal
  let isOrder := [``LE.le, ``LT.lt, ``GE.ge, ``GT.gt].any goal.isAppOf
  if goal.isConstOf ``True then return ["trivial"]
  -- `¬ P a`, and "for every x, P x"
  let mut refuting := []
  if goal.isConstOf ``False then
    for d in ← getLCtx do
      if d.isImplementationDetail || !(← isProp d.type) then continue
      let some P ← negated? (← instantiateMVars d.type) | continue
      if (← instantiateMVars d.type).isForall then continue
      for lean in ← generalFacts P do refuting := s!"(refine {d.userName} ?_; {lean})" :: refuting
      -- "0 is not a value of f", where every number is one: what both mean only shows once they are compared.
      if refuting.length < 6 then for h in ← getLCtx do
        if h.isImplementationDetail || !(← isProp h.type) then continue
        let general ← whnf (← instantiateMVars h.type)
        if general.isForall && general.getForallBody.isAppOf ``Exists && !(general.bindingDomain!.isProp) then
          refuting := refuting ++ [s!"exact {d.userName} ({h.userName} _)"]
  let products ← if isOrder then products goal else pure []
  -- "(2y)^n = 2^n y^n"
  let hasPowers := isEquation && (goal.find? fun e => e.isAppOfArity ``HPow.hPow 6 && e.appArg!.nat?.isNone).isSome
  let sameBases ← if hasPowers then pure <| (match ← powersOfSameBase #[goal] with | #[] => [] | facts => [s!"({"; ".intercalate facts.toList}; grobner)"]) ++ (← powersOfMultiples goal) else pure []
  let ofProducts := if hasPowers then ["(simp only [Int.mul_pow, Nat.mul_pow, Int.pow_succ, Nat.pow_succ] <;> grobner)"] else []
  return ["assumption", "rfl", "omega"] ++ ofProducts ++ sameBases ++ (← withPowers goal) ++ (← substitutions goal) ++ (← sameUpToArithmetic goal) ++ (if goal.isConstOf ``False then ["contradiction"] else []) ++ refuting ++ (if isEquation then ["grobner"] else []) ++ general ++
    (if isOrder then ["grind"] ++ products else []) ++ equations
where
  /-- From `5 ^ k - 1 = 4 * m` to `5 ^ k = 4 * m + 1`: such a power is positive, which arithmetic does not know. -/
  withPowers (goal : Expr) : MetaM (List String) := do
    let mut facts : Array String := #[]
    let isNumber (e : Expr) := e.nat?.any (· > 0) || e.int?.any (· > 0)
    let mut types := #[]
    for d in ← getLCtx do
      if !d.isImplementationDetail && (← isProp d.type) then types := types.push (← instantiateMVars d.type)
    for type in types.push goal do
      for e in subterms type do
        let (``HPow.hPow, #[base, _, _, _, b, n]) := e.getAppFnArgs | continue
        unless isNumber b && n.hasFVar && !e.hasLooseBVars do continue
        let some lemma_ := if base.isConstOf ``Nat then some "Nat.pow_pos" else if base.isConstOf ``Int then some "Int.pow_pos" else none | continue
        -- Of `5 ^ (k + 1)`, arithmetic only knows what it knows of `5 ^ k`.
        let n := match n.getAppFnArgs with | (``HAdd.hAdd, #[_, _, _, _, m, c]) => if c.nat?.isSome then m else n | _ => n
        let fact := s!"have := {lemma_} (n := {← ppExprClean n}) (show 0 < ({← ppExprClean b} : {← ppExprClean base}) by decide)"
        unless facts.contains fact || facts.size > 3 do facts := facts.push fact
    return if facts.isEmpty then [] else [s!"({"; ".intercalate facts.toList}; omega)"]
  /-- From `a < b` and `0 < a` to `a * a < a * b`: two inequalities can be multiplied if both say what is positive. -/
  products (goal : Expr) : MetaM (List String) := do
    let isProduct (e : Expr) := (e.isAppOfArity ``HMul.hMul 6 && (e.getArg! 4).hasFVar && (e.getArg! 5).hasFVar) ||
      (e.isAppOfArity ``HPow.hPow 6 && (e.getArg! 4).hasFVar)
    let type := goal.getArg! 0
    let some lib := if type.isConstOf ``Int then some "Int" else if type.isConstOf ``Rat then some "Rat" else none | return []
    if (goal.find? isProduct).isNone then return []
    let mut known : Array (String × Bool) := #[]
    for d in (← getLCtx).decls.toArray.filterMap id |>.reverse do
      if d.isImplementationDetail || known.size ≥ 4 then continue
      let fact := (← instantiateMVars d.type).consumeMData
      if (fact.find? isProduct).isSome || fact.getAppNumArgs != 4 || fact.getArg! 0 != type then continue
      if fact.isAppOf ``LT.lt || fact.isAppOf ``GT.gt then known := known.push (toString d.userName, true)
      else if fact.isAppOf ``LE.le || fact.isAppOf ``GE.ge then known := known.push (toString d.userName, false)
    if known.isEmpty then return []
    let above (h : String) (isStrict : Bool) := if lib == "Int" then s!"({lib}.{if isStrict then "sub_pos" else "sub_nonneg"}.2 {h})"
      else s!"(({lib}.{if isStrict then "lt_iff_sub_pos" else "le_iff_sub_nonneg"} _ _).1 {h})"
    let weak (h : String) (isStrict : Bool) := above (if isStrict then s!"({lib}.le_of_lt {h})" else h) false
    let mut facts := []
    for (h, s) in known, i in [0:known.size] do
      for (k, t) in known.extract i known.size do
        facts := (if s && t then s!"have := {lib}.mul_pos {above h s} {above k t}" else s!"have := {lib}.mul_nonneg {weak h s} {weak k t}") :: facts
    return [s!"({"; ".intercalate facts.reverse}; grind)"]
  /-- From `P 0` and `n = 0` to `P n`. Relations between numbers are left to arithmetic. -/
  substitutions (goal : Expr) : MetaM (List String) := do
    let isProperty (e : Expr) := !e.isConstOf ``False && (e.getAppFn.isFVar || e.getAppFn.isConst) &&
      ![``Eq, ``Ne, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``Dvd.dvd, ``Not, ``And, ``Or, ``Exists].any e.isAppOf
    -- `f n = f (k + 1) + f k` for `n = k + 2` is about a function, and arithmetic does not know what `f n` is.
    let isAboutValue (x : FVarId) := (goal.find? fun e => e.isApp && e.getAppFn.isFVar && e.containsFVar x).isSome
    -- Nor what `a ^ n` is, before `n` is a number.
    let isExponent (x : FVarId) := (goal.find? fun e => e.isAppOfArity ``HPow.hPow 6 && e.appArg!.containsFVar x).isSome
    unless isProperty goal || goal.eq?.isSome || (goal.find? (·.isAppOfArity ``HPow.hPow 6)).isSome do return []
    -- "n = 2, so a^2 + b^2 = c^2", where a^n + b^n = c^n is known
    let hasPower (e : Expr) := (e.find? (·.isAppOfArity ``HPow.hPow 6)).isSome
    let types ← (← getLCtx).decls.toArray.filterMap id |>.mapM fun d => instantiateMVars d.type
    let isExponentAbove (x : FVarId) := hasPower goal && types.any fun type =>
      (type.find? fun e => e.isAppOfArity ``HPow.hPow 6 && e.appArg!.containsFVar x).isSome
    let general := ((← generalFacts goal).take 3).map (s!" | ({·})")
    let mut found := []
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let some (_, a, b) := (← instantiateMVars d.type).consumeMData.eq? | continue
      let isHere (e : Expr) := e.isFVar && isExponentAbove e.fvarId! || e.isFVar && goal.containsFVar e.fvarId! && (isProperty goal || isAboutValue e.fvarId! || isExponent e.fvarId!)
      if isHere a || isHere b then
        found := s!"(subst {d.userName}; first | assumption | rfl{if hasPower goal then " | omega | grobner" else ""}{String.join general})" :: found
    return found
  /-- From `P (n - 2 + 2)` to `P n`, where `omega` shows that the numbers are the same. -/
  sameUpToArithmetic (goal : Expr) : MetaM (List String) := do
    if goal.getAppNumArgs == 0 || [``Eq, ``Dvd.dvd, ``LE.le, ``LT.lt, ``And, ``Or, ``Not, ``Exists].any goal.isAppOf then return []
    let mut found := []
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let type := (← instantiateMVars d.type).consumeMData
      unless type.getAppFn == goal.getAppFn && type.getAppNumArgs == goal.getAppNumArgs do continue
      let others := (type.getAppArgs.zip goal.getAppArgs).filter fun (a, b) => a != b
      let #[(a, b)] := others | continue
      let T ← inferType a
      unless T.isConstOf ``Nat || T.isConstOf ``Int do continue
      found := s!"(rw [show {← ppExprClean a} = {← ppExprClean b} by omega] at {d.userName}; exact {d.userName})" :: found
    return found
  /-- Putting equal things in place of each other: from `A ∩ B = A` and `x ∈ A` to `x ∈ A ∩ B`, or from
  `S = ∅` and `x ∈ S` to a contradiction. Numbers are left to arithmetic. -/
  rewritings (goal : Expr) : MetaM (List String) := do
    let mut facts := #[]
    for d in ← getLCtx do
      if !d.isImplementationDetail && (← isProp d.type) then
        facts := facts.push (d.userName, (← instantiateMVars d.type).consumeMData)
    let equations := facts.filter fun (_, type) => match type.eq? with
      | some (T, _) => !(T.isConstOf ``Nat || T.isConstOf ``Int || T.isConstOf ``Rat)
      | none => false
    let mut found := []
    for (e, _) in equations.toList.take 4 do
      for way in [s!"{e}", s!"← {e}"] do
        if goal.isConstOf ``False then
          for (h, type) in facts.toList.take 12 do
            if h != e && !type.isForall && type.eq?.isNone then
              found := s!"(rw [{way}] at {h}; first | contradiction | exact {h})" :: found
        else found := s!"(rw [{way}]; first | done | assumption)" :: found
    return found.reverse

/-- When a step can use what divides a power without saying so -/
inductive NumberFacts where
  /-- The author has to name it. -/
  | cited
  /-- Never, but the author is told what to name. -/
  | asked
  | free
  deriving BEq

register_option distill.numberFacts : String := {
  defValue := "cited"
  descr := "whether a step can use facts about divisibility and remainders that it does not name. Distill sets this for each step."
}

def getNumberFacts : CoreM NumberFacts := return match distill.numberFacts.get (← getOptions) with
  | "free" => .free
  | "asked" => .asked
  | _ => .cited

/-- What a step uses of what is known about divisibility -/
inductive NumberMethod where
  /-- What divides a power divides the number, and the other way round. -/
  | divisibility
  /-- The same once, in a step that does not name it -/
  | oneStep
  /-- Only that `4` divides `b ^ 2` if `b` is even -/
  | multiples
  | remainders
  /-- Only that no number divides all of those whose common divisor is 1. -/
  | commonDivisor
  deriving BEq

/-- What divides what, where powers are in it: see `Powers.lean`. For the facts and the goal in a form with `m ∣ t` and not `∃ k, t = m * k`. -/
private def divisibility? (g : MVarId) (way : NumberMethod) : TacticM (Option Script) := g.withContext do
  let start ← saveState
  let whole := g
  let goal ← instantiateMVars (← g.getType)
  let mut facts : Array (Name × Expr) := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← isProp d.type) then facts := facts.push (d.userName, (← instantiateMVars d.type).consumeMData)
  let isWhole (e : Expr) : MetaM Bool := do
    let type ← instantiateMVars (← inferType e)
    return type.isConstOf ``Int || type.isConstOf ``Nat
  let mut powers : Array (Expr × Expr) := #[]
  let mut products : Array (Expr × Expr) := #[]
  let mut divisors : Array Nat := #[]
  for e in (facts.map (·.2)).push goal |>.flatMap subterms do
    if e.hasLooseBVars then continue
    match e.getAppFnArgs with
    | (``HPow.hPow, #[_, _, _, _, b, n]) => if (b.hasFVar || (n.hasFVar && (b.int? <|> b.nat?.map Int.ofNat).any (· > 1))) && !powers.contains (b, n) then if ← isWhole b then powers := powers.push (b, n)
    | (``HMul.hMul, #[_, _, _, _, a, b]) => if a.hasFVar && b.hasFVar && products.size < 3 && !products.contains (a, b) then if ← isWhole a then products := products.push (a, b)
    | (``Dvd.dvd, #[T, _, m, _]) => if T.isConstOf ``Int || T.isConstOf ``Nat then if let some m := m.int? <|> (m.nat?.map Int.ofNat) then
        if m > 1 && !divisors.contains m.toNat then divisors := divisors.push m.toNat
    | _ => pure ()
  let common := facts.filterMap fun (h, type) => do
    if type.isAppOfArity ``Nat.Coprime 2 then return (h, #[type.getArg! 0, type.getArg! 1])
    let (_, d, one) ← type.eq?
    guard (one.nat? == some 1)
    if d.isAppOfArity ``Nat.gcd 2 then
      let (a, b) := (d.getArg! 0, d.getArg! 1)
      return (h, if a.isAppOfArity ``Nat.gcd 2 then #[a.getArg! 0, a.getArg! 1, b] else #[a, b])
    guard (d.isAppOfArity ``Int.gcd 2)
    let (a, b) := (d.getArg! 0, d.getArg! 1)
    let whole := if a.isAppOfArity ``Nat.cast 3 || a.isAppOfArity ``IntCast.intCast 3 then a.appArg! else a
    return (h, if whole.isAppOfArity ``Int.gcd 2 then #[whole.getArg! 0, whole.getArg! 1, b] else #[a, b])
  -- Nobody says of a contradiction with gcd(a, b) = 1 which number divides both.
  if goal.isConstOf ``False && !common.isEmpty && divisors.isEmpty then divisors := #[2, 3]
  if divisors.isEmpty || (powers.isEmpty && common.isEmpty && products.isEmpty) then return none
  let isPrime (p : Nat) := p ≥ 2 && (List.range p).all fun d => d < 2 || p % d != 0
  let primes := (Array.range 50).filter fun p => isPrime p && divisors.any (· % p == 0)
  let write (e : Expr) : MetaM String := do
    let s ← ppExprClean e
    return if s.contains ' ' then s!"({s})" else s
  let bases := (powers.map (·.1)).toList.eraseDups.toArray ++ common.flatMap (·.2) |>.toList.eraseDups
  -- What divides a number such as the 2 of `2 ^ n` is no question. First come those that the step is about.
  let bases := bases.filter (·.hasFVar)
  let isInGoal (b : Expr) := (goal.find? (· == b)).isSome
  let bases := bases.filter isInGoal ++ bases.filter (!isInGoal ·)
  /- What divides the bases, and then what divides their powers, one after the other. As implications, `omega` would look at all cases of all of them. -/
  let isLast := way == .commonDivisor
  let chain (g : MVarId) (first : Array String) : TacticM (Option Script) := do
    let mut g := g
    let mut lines := first
    let mut known : Array (Nat × Expr) := #[]
    for _ in [0:3] do
      let before := known.size
      for b in bases.take 5 do for p in primes.extract 0 2 do
        if known.contains (p, b) then continue
        let base ← g.withContext (write b)
        let (T, suffix) ← g.withContext do return if (← instantiateMVars (← inferType b)).isConstOf ``Nat then ("Nat", "_nat") else ("Int", "")
        let exponents := (powers.filter (·.1 == b)).map (·.2)
        let ways ← exponents.mapM fun n => return s!"Distill.dvd_of_dvd_pow{suffix} {p} (by decide) {base} {← g.withContext (write n)} (by omega)"
        for way in #["by omega"] ++ (if way == .commonDivisor || way == .multiples then #[] else ways) do
          let line := s!"have : ({p} : {T}) ∣ {base} := {way}"
          let before ← saveState
          let some [g'] ← run? g line | continue
          known := known.push (p, b)
          -- What `omega` sees by itself needs no line.
          if way == "by omega" then restoreState before else
            g := g'
            lines := lines.push line
            if ← closes g "omega" then return ← finish whole start lines
          if known.back? == some (p, b) && way == "by omega" && isLast then break
          -- The largest power that is sure to divide it. More than the cube is never needed for these divisors.
          for n in exponents do for k in [3, 2, 1] do
            let exponent ← g.withContext (write n)
            let line := s!"have : ({p ^ k} : {T}) ∣ {base} ^ {exponent} := Distill.pow_dvd_pow{suffix} {p} {base} {k} {exponent} (by omega) (by omega)"
            if let some [g'] ← run? g line then
              g := g'
              lines := lines.push line
              if ← closes g "omega" then return ← finish whole start lines
              break
          break
      if way != .commonDivisor && way != .multiples then for (a, b) in products do for p in primes.extract 0 2 do
        let (T, suffix) ← g.withContext do return if (← instantiateMVars (← inferType a)).isConstOf ``Nat then ("Nat", "_nat") else ("Int", "")
        let (a, b) := (← g.withContext (write a), ← g.withContext (write b))
        let line := s!"have : ({p} : {T}) ∣ {a} ∨ ({p} : {T}) ∣ {b} := Distill.dvd_or_dvd_of_dvd_mul{suffix} (p := {p}) (by decide) (a := {a}) (b := {b}) (by omega)"
        if lines.contains line then continue
        let some [g'] ← run? g line | continue
        g := g'
        lines := lines.push line
        if ← closes g "omega" then return ← finish whole start lines
      if known.size == before then break
    -- Either what is to be shown, or that it is wrong, leads to a contradiction.
    if goal.isConstOf ``False || !first.isEmpty then for (h, numbers) in common do for p in primes do
      if numbers.all fun x => known.contains (p, x) then
        let isNat ← g.withContext do return (← instantiateMVars (← inferType numbers[0]!)).isConstOf ``Nat
        let all := " ∧ ".intercalate (← numbers.toList.mapM fun x => return s!"({p} : {if isNat then "Nat" else "Int"}) ∣ {← g.withContext (write x)}")
        let last := s!"have : ¬({all}) := Distill.{if numbers.size == 2 then "not_dvd_both" else "not_dvd_all"}{if isNat then "_nat" else ""} {h} {p} (by decide)"
        return ← finish whole start lines (last := s!"{last}; omega")
    return none
  if way != .remainders then if let some found ← chain g #[] then return found
  restoreState start
  if isLast || way == .multiples then return none
  unless way == .remainders || goal.isConstOf ``False do
    let contrary := "refine Decidable.byContradiction fun contrary => ?_"
    if let some [g'] ← run? g contrary then if let some found ← chain g' #[contrary] then return found
    restoreState start
  -- "Only 0 and 1 are squares modulo 3": try all remainders.
  unless way == .remainders do return none
  let some m := divisors.foldl (fun m? d => some (max d (m?.getD 0))) none | return none
  -- "The square of x" can be `x * x`.
  let squares := products.filterMap fun (a, b) => if a == b then some a else none
  let variables := (powers.filterMap (fun (b, n) => n.nat?.map fun _ => b) ++ squares).flatMap (fun b => (collectFVars {} b).fvarIds) |>.toList.eraseDups
  -- In `2 * a^2 + 3 * b^2 = 4 * c^2`, it makes no difference modulo 3 what `b` is.
  let withoutMultiples (e : Expr) : Expr := e.replace fun e => match e.getAppFnArgs with
    | (``HMul.hMul, #[_, _, _, _, k, _]) => if k.int?.any (· % (m : Int) == 0) then some (mkNatLit 0) else none
    | _ => none
  -- Remainders say nothing about `a ^ n`.
  facts := facts.filter fun (_, type) => (type.eq?.any (·.1.isConstOf ``Int) || type.isAppOfArity ``Dvd.dvd 4) &&
    (type.find? fun e => e.isAppOfArity ``HPow.hPow 6 && e.appArg!.nat?.isNone).isNone
  -- First with what is only about the numbers in the goal: that `b` is odd says nothing about `a^2`.
  let inGoal := variables.filter goal.containsFVar
  let known := variables
  let isOnlyAbout (e : Expr) := known.all fun x => inGoal.contains x || !e.containsFVar x
  let attempts := if inGoal.isEmpty then [(variables, facts)] else [(inGoal, facts.filter fun (_, type) => isOnlyAbout type), (variables, facts)]
  for (variables, known) in attempts do
    restoreState start
    if let some found ← allRemainders m variables known goal withoutMultiples then return found
  return none
where
  /-- Look at all remainders modulo `m` of these variables. -/
  allRemainders (m : Nat) (variables : List FVarId) (facts : Array (Name × Expr)) (goal : Expr) (withoutMultiples : Expr → Expr) :
      TacticM (Option Script) := do
  let seen := (facts.map (·.2)).push goal |>.map withoutMultiples
  let variables := variables.filter fun x => seen.any (·.containsFVar x)
  let isAbout (e : Expr) := variables.any e.containsFVar
  if variables.isEmpty || m ^ variables.length > 64 then return none
  let names ← variables.mapM (·.getUserName)
  let mut lines : Array String := #[]
  let mut rests := #[]
  for (h, type) in facts do
    if !isAbout type then continue
    if let some (T, _) := type.eq? then
      if T.isConstOf ``Int then
        lines := lines.push s!"have {h}m := congrArg (· % ({m} : Int)) {h}"
        rests := rests.push s!"{h}m"
    else if type.isAppOfArity ``Dvd.dvd 4 && (type.getArg! 2).int? == some (m : Int) then
      lines := lines.push s!"have {h}m := Int.emod_eq_zero_of_dvd {h}"
      rests := rests.push s!"{h}m"
  for x in names do
    let cases := " ∨ ".intercalate ((List.range m).map fun r => s!"{x} % {m} = {r}")
    lines := lines.push s!"have r{x} : {cases} := (by omega)"
  let split := " <;> ".intercalate (names.map fun x => s!"rcases r{x} with {" | ".intercalate (List.replicate m s!"r{x}")}")
  let simp := s!"simp [Int.dvd_iff_emod_eq_zero, Int.pow_succ, Int.add_emod, Int.sub_emod, Int.mul_emod, {", ".intercalate (names.map (s!"r{·}"))}] at {" ".intercalate rests.toList} ⊢"
  inLines? (lines.push s!"{split} <;> first | omega | ({simp}; done) | ({simp}; omega)")
  /-- Close the goal with these lines and `last`, without the lines that are not needed. -/
  finish (g : MVarId) (start : Tactic.SavedState) (lines : Array String) (last := "omega") : TacticM (Option Script) := do
    restoreState start
    let mut lines := lines
    for i in (List.range lines.size).reverse do
      let fewer := lines.eraseIdxIfInBounds i
      let before ← saveState
      if ← closes g s!"({"; ".intercalate (fewer.push last).toList})" then lines := fewer
      restoreState before
    -- Then it is only arithmetic, and a routine step says it better, unless the author wants to have it called this.
    if lines.isEmpty && last == "omega" && (← getNumberFacts) != .cited then return none
    if way == .oneStep && (lines.filter fun line => (line.splitOn "dvd_of_dvd_pow").length > 1).size > 1 then return none
    inLines? (lines ++ (last.splitOn "; ").toArray)
  /-- Whether these tactics, one after another, close the goal -/
  inLines? (lines : Array String) : TacticM (Option Script) := do
    let some (.tactic _ uses) ← closeWith? g [s!"({"; ".intercalate lines.toList})"] | return none
    return some (lines.map (.tactic · uses))
  subterms (e : Expr) : Array Expr := Id.run do
    let mut found := #[]
    let mut left := #[e]
    repeat
      let some e := left.back? | break
      left := left.pop
      if found.size > 300 then break
      found := found.push e
      match e with
      | .app f a => left := left ++ #[f, a]
      | .mdata _ e | .proj _ _ e => left := left.push e
      | .lam _ t b _ | .forallE _ t b _ => left := left ++ #[t, b]
      | _ => pure ()
    return found

/-- The facts that say what something means, as in `∀ x y, R x y ↔ P x y`, with the name of the fact and the left side. -/
private def equivalences : MetaM (Array (Name × String × Expr)) := do
  let mut found := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || !(← isProp d.type) then continue
    let type := (← instantiateMVars d.type).consumeMData
    let some (p, _) := type.getForallBody.iff? | continue
    if type.isForall then
      found := found.push (d.userName, s!"{d.userName}{String.join (List.replicate type.getForallBinderNames.length " _")}", p)
  return found

/-- Add what the facts mean by such an equivalence, if that names an object or says two things. -/
private def throughMeanings (g : MVarId) (taken : Array Name) : TacticM (MVarId × Script) := do
  let mut g := g
  let mut script : Script := #[]
  let (meanings, decls) ← g.withContext do return (← equivalences, (← getLCtx).decls.toArray.filterMap id)
  for (source, meaning, p) in meanings do
    for d in decls do
      if d.isImplementationDetail || !(← g.withContext (isProp d.type)) then continue
      let type := (← instantiateMVars d.type).consumeMData
      unless type.getAppFn == p.getAppFn && type.getAppNumArgs == p.getAppNumArgs do continue
      let name ← g.withContext (freshName "h" (taken ++ script.introduced))
      let line := Line.note name s!"({meaning}).1 {d.userName}" #[source, d.userName]
      if let some [g'] ← run? g (Script.write #[line]) then g := g'; script := script.push line
  return (g, script)

/-- Add what follows from the facts by "if P, then Q", where `P` is known, and by "for every x with P x, Q x". What
is added is not used for more: a chain of such steps is for the writer to say. -/
private partial def applyKnown (g : MVarId) (taken : Array Name) (fuel : Nat := 6) (added : Array Name := #[]) :
    TacticM (MVarId × Script) := do
  if fuel == 0 then return (g, #[])
  let decls ← g.withContext do return (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail)
  for d in decls do
    let line? ← g.withContext do
      let type := (← instantiateMVars d.type).consumeMData
      unless type.isForall && (← isProp type) && !type.isAppOf ``Not do return none
      let (args, _, conclusion) ← forallMetaTelescope type
      let premises ← args.filterM fun a => do isProp (← inferType a)
      let some premise := premises[0]? | return none
      unless args.back? == premises.back? do return none
      -- "Squares are 0 or 1 modulo 4" is about `x^2`, which needs no proof that it is a square.
      if let (#[x, _], .app (.app (.const ``Exists _) _) (.lam _ _ body _)) := (args, ← whnf (← inferType premise)) then
        if let some (_, y, power) := body.eq? then if y == x && power.isAppOfArity ``HPow.hPow 6 && power.getArg! 4 == .bvar 0 then
          let mut types := #[← instantiateMVars (← g.getType)]
          for k in decls do if (← isProp k.type) && k.fvarId != d.fvarId then types := types.push (← instantiateMVars k.type)
          for type in types do
            for e in subterms type do
              unless e.isAppOfArity ``HPow.hPow 6 && e.getArg! 5 == power.getArg! 5 && !e.hasLooseBVars && (e.getArg! 4).hasFVar do continue
              unless ← withReducible (isDefEq (← inferType e) (← inferType x)) do continue
              let new := (conclusion.abstract #[x]).instantiate1 e
              if ← decls.anyM fun k => withReducible (isDefEq k.type new) then continue
              let name ← freshName "h" (taken ++ added)
              return some (name, Line.note name s!"{d.userName} ({← ppExprClean e}) ⟨{← ppExprClean (e.getArg! 4)}, rfl⟩" #[d.userName])
      for h in decls do
        if h.fvarId == d.fvarId || added.contains h.userName || !(← isProp h.type) then continue
        let saved ← saveState
        let fits ← withReducible (isDefEq (← inferType premise) h.type)
        -- The other premises are facts too: "for every m with m < n and 2 ≤ m".
        let mut others := #[]
        let mut isKnown := fits
        for p in premises.extract 1 premises.size do
          if !isKnown then break
          let known? ← decls.findM? fun k => do
            if added.contains k.userName || !(← isProp k.type) then return false
            withReducible (isDefEq (← inferType p) k.type)
          match known? with
          | some k => others := others.push k
          | none => isKnown := false
        let new ← instantiateMVars conclusion
        saved.restore
        if !isKnown || new.hasExprMVar then continue
        if ← decls.anyM fun k => withReducible (isDefEq k.type new) then continue
        let name ← freshName "h" (taken ++ added)
        return some (name, Line.note name
          s!"{d.userName}{String.join (List.replicate (args.size - premises.size) " _")} \
            {" ".intercalate ((#[h] ++ others).toList.map (toString ·.userName))}"
          (#[d.userName, h.userName] ++ others.map (·.userName)))
      return none
    if let some (name, line) := line? then
      if let some [g'] ← run? g (Script.write #[line]) then
        let (g', more) ← applyKnown g' taken (fuel - 1) (added.push name)
        return (g', #[line] ++ more)
  return (g, #[])
where
  subterms (e : Expr) : Array Expr := match e with
    | .app f a => #[e] ++ subterms f ++ subterms a
    | .mdata _ e => subterms e
    | .forallE _ t b _ | .lam _ t b _ => subterms t ++ subterms b
    | _ => #[]

/-- Give each fact `¬ ∃ k, n = 2 * k` the only `k` that it could be, so that arithmetic can use it. -/
private def instantiateNegations (g : MVarId) (taken : Array Name) : TacticM (MVarId × Script) := do
  let mut g := g
  let mut script : Script := #[]
  let decls ← g.withContext do return (← getLCtx).decls.toArray.filterMap id
  for d in decls do
    if d.isImplementationDetail then continue
    let type := (← g.withContext (instantiateMVars d.type)).consumeMData
    unless type.isForall && type.getForallBody.isAppOf ``Not do continue
    let name ← g.withContext (freshName "h" (taken ++ script.introduced))
    -- "For every k, if a = 2 * k + 1, then for every l, not b = 2 * l + 1" has a `k` and an `l`.
    let line? ← g.withContext do forallTelescope type fun xs body => do
      let premises ← xs.filterM fun x => do isProp (← inferType x)
      let equations := (← premises.mapM (inferType ·)).push body.appArg!
      let mut args := #[]
      for x in xs do
        if let some i := premises.idxOf? x then args := args.push s!"e{i + 1}"; continue
        let some v ← equations.findSomeM? (solved? x ·) | return none
        if xs.any fun y => v.containsFVar y.fvarId! then return none
        args := args.push s!"({← ppExprClean v})"
      let applied := s!"{d.userName} {" ".intercalate args.toList}"
      let names := (List.range premises.size).map fun i => s!"e{i + 1}"
      return some <| Line.note name (if names.isEmpty then applied else s!"fun {" ".intercalate names} => {applied}") #[d.userName]
    if let some line := line? then
      if let some [g'] ← run? g (Script.write #[line]) then g := g'; script := script.push line
  return (g, script)

/-- Find a script that closes `g`. `taken` are the names that it must not use for something new. -/
private partial def close? (g : MVarId) (taken : Array Name) (fuel : Nat) : TacticM (Option Script) := g.withContext do
  let given ← g.getType
  let goal ← asExistence given
  if goal.isAppOfArity ``Exists 2 then
    -- "There is a y such that R x y", from "for every x there is a y such that R x y"
    if let some line ← closeWith? g (← generalFacts goal) then return some #[line]
    if !given.isAppOf ``Exists then
      if let some line ← closeWith? g (["assumption", "omega"] ++ (← divisibleParts given)) then return some #[line]
    if fuel == 0 then return none
    let type := goal.appFn!.appArg!
    let pred := goal.appArg!
    for w in (← candidates type fun x => return (mkApp pred x).headBeta).toList.take 24 do
      let saved ← saveState
      -- Of "there are x, y and z", a part that is only about `x` shows whether this `x` is right.
      let body := (mkApp pred w).headBeta
      if body.isAppOf ``Exists then
        let isWrong ← (← partsOf body).anyM fun part => do
          if part.hasExprMVar || part.isAppOf ``Exists then return false
          let known ← mkFreshExprSyntheticOpaqueMVar part
          for lean in ← closers part do if ← closes known.mvarId! lean then return false
          return true
        restoreState saved
        if isWrong then continue
      let rest ← mkFreshExprSyntheticOpaqueMVar body
      g.assign (mkApp4 (mkConst ``Exists.intro goal.getAppFn.constLevels!) type pred w rest)
      if let some more ← close? rest.mvarId! taken (fuel - 1) then
        return some #[.give (.tuple #[.term (← ppExprClean w) (← namesIn w), .shown more])]
      restoreState saved
    return none
  if goal.isAppOfArity ``And 2 then
    let saved ← saveState
    let (p, q) := (goal.appFn!.appArg!, goal.appArg!)
    let (left, right) := (← mkFreshExprSyntheticOpaqueMVar p, ← mkFreshExprSyntheticOpaqueMVar q)
    g.assign (mkApp4 (mkConst ``And.intro) p q left right)
    if let some first ← close? left.mvarId! taken fuel then
      if let some second ← close? right.mvarId! taken fuel then
        return some #[.give (.tuple #[.shown first, .shown second])]
      -- The first part can be what shows the second: "n = 2 * k + 1, and n is odd".
      let known ← freshName "h" taken
      let rest ← mkFreshExprSyntheticOpaqueMVar (mkForall known .default p q)
      right.mvarId!.assign (mkApp rest left)
      let (_, g') ← rest.mvarId!.intro known
      if let some second ← close? g' (taken.push known) fuel then
        let shown := byBlock (Script.write first)
        let uses := Script.uses first
        return some #[.tactic s!"have {known} : {← ppExprClean p} := {shown}" uses,
          .give (.tuple #[.term (toString known) #[known], .shown second])]
    restoreState saved
    return none
  if let some line ← closeWith? g (← closers goal) then return some #[line]
  if fuel > 0 then
    for (source, meaning, p) in ← equivalences do
      unless p.getAppFn == goal.getAppFn && p.getAppNumArgs == goal.getAppNumArgs do continue
      let saved ← saveState
      let lean := s!"refine ({meaning}).2 ?_"
      if let some [g'] ← run? g lean then
        if let some more ← close? g' taken fuel then
          return some #[.give (.apply s!"({meaning}).2" lean #[source] (.shown more))]
      restoreState saved
  if goal.isAppOfArity ``Or 2 then
    for (side, tactic, constructor) in [(goal.appFn!.appArg!, "left", "Or.inl"), (goal.appArg!, "right", "Or.inr")] do
      let saved ← saveState
      if let some [g'] ← run? g tactic then
        if !(← instantiateMVars side).isAppOf ``Or || fuel > 0 then
          if let some more ← close? g' taken (fuel - 1) then
            return some #[.give (.apply constructor tactic #[] (.shown more))]
      restoreState saved
    -- Neither is known to hold, but they cannot both fail: "n is even or odd".
    if fuel > 0 then
      let saved ← saveState
      let hno ← freshName "hno" taken
      let suppose := s!"refine Classical.byContradiction fun {hno} => ?_\nsimp only [not_or, not_exists] at {hno}"
      if let some [g'] ← run? g (asOneTactic suppose) then
        let (g', parts) ← takeApart g' (taken.push hno)
        let (g', more) ← instantiateNegations g' (taken.push hno ++ parts.introduced)
        if !more.isEmpty then
          if let some last ← closeWith? g' ["omega"] then
            return some (#[Line.tactic suppose] ++ parts ++ more |>.push last)
      restoreState saved
  -- "B ≠ C", since something is in one of them and not in the other
  if fuel > 0 && (goal.isAppOf ``Not || goal.isAppOf ``Ne) then
    let saved ← saveState
    let name ← freshName "h" taken
    if let some [g'] ← run? g s!"intro {name}" then
      let (g', parts) ← takeApart g' (taken.push name)
      let (g', more) ← applyKnown g' (taken.push name ++ parts.introduced)
      if let some last ← close? g' (taken.push name ++ parts.introduced ++ more.introduced) 0 then
        return some (#[Line.intro name] ++ parts ++ more ++ last)
    restoreState saved
  return none
where
  namesIn (e : Expr) : MetaM (Array Name) :=
    do (collectFVars {} (← instantiateMVars e)).fvarIds.mapM (·.getUserName)

/-- `close?`, or a proof for each case of a fact that says "P or Q". -/
private partial def closeInCases? (g : MVarId) (taken : Array Name) (fuel : Nat) : TacticM (Option Script) := do
  if let some lean ← close? g taken 3 then return some lean
  if fuel == 0 then return none
  let decls ← g.withContext do return (← getLCtx).decls.toArray.filterMap id |>.reverse
  for d in decls do
    if d.isImplementationDetail then continue
    if !(← g.withContext (instantiateMVars d.type)).consumeMData.isAppOfArity ``Or 2 then continue
    let saved ← saveState
    let split := s!"rcases {d.userName} with {d.userName} | {d.userName}"
    let inCase (g : MVarId) : TacticM (Option Script) := do
      let (g, parts) ← takeApart g taken
      -- This case cannot be, as for `P` in "P or Q", when `P` is false.
      if let some last ← closeWith? g ["contradiction"] then return some (parts.push last)
      let some last ← closeInCases? g (taken ++ parts.introduced) (fuel - 1) | return none
      return some (parts ++ last)
    if let some [left, right] ← run? g split then
      if let some first ← inCase left then
        if let some second ← inCase right then
          return some #[.cases d.userName first second]
    restoreState saved
  return none

/-- "Let S = {x ∈ A | x > 0}" gives the set a name, and `x ∈ S` says what `x ∈ {x ∈ A | x > 0}` does. Put what has a name in
place of the name, everywhere. Numbers are left to arithmetic. -/
private def withoutNames (g : MVarId) : TacticM (MVarId × Script) := do
  let mut g := g
  let mut script : Script := #[]
  let isName (d : LocalDecl) : MetaM Bool := do
    if d.isImplementationDetail || !(← isProp d.type) then return false
    let some (T, a, b) := (← instantiateMVars d.type).consumeMData.eq? | return false
    return ![``Nat, ``Int, ``Rat].any T.isConstOf && a.isFVar && !b.isFVar && !b.containsFVar a.fvarId!
  -- What is left has other facts each time: "Let A = {1, 2} and B = {x ∈ A | x > 1}".
  repeat
    let some d ← g.withContext do ((← getLCtx).decls.toArray.filterMap id).findM? (isName ·) | break
    let some [g'] ← run? g s!"subst {d.userName}" | break
    g := g'
    script := script.push (.tactic s!"subst {d.userName}" #[d.userName])
  return (g, script)

/-- The goal and the facts with `2 ∣ n` for "n is even", and `m ∣ t` for "t = m * k for some k", if anything says so. -/
def asDivisibility (g : MVarId) : TacticM (MVarId × Script) := do
  let given ← g.withContext do return (← factsOf).map (·.1)
  let start ← saveState
  let whole := g
  let (_, unfolded) ← dsimpGoalWithRegistryTracked g
  let unfold : Script := if unfolded.isEmpty then #[] else #[.tactic s!"simp only [{", ".intercalate (unfolded.toList.map toString)}] at *" given]
  -- What is written has to lead to the same goals: `3 ∣ a` stays, and is not opened to `∃ k, a = 3 * k`.
  let g ← if unfold.isEmpty then do start.restore; pure whole else do
    start.restore
    match ← run? whole (Script.write unfold) with
    | some [g'] => pure g'
    | _ => start.restore; return (whole, #[])
  let before ← saveState
  let some (some (_, line)) ← rewriteAll? g s!"simp only [exists_or, {``exists_eq_mul}, {``exists_eq_mul_add}]" | return (g, unfold)
  before.restore
  -- As it is written, it is only a step where it changes something.
  let some [g'] ← run? g (Script.write #[line]) | do before.restore; return (g, unfold)
  return (g', unfold.push line)

/-- Whether `g` says what divides something, or what the remainder is, in whatever words -/
def saysWhatDivides (g : MVarId) : TacticM Bool := do
  let before ← saveState
  let (g, _) ← asDivisibility g
  let goal ← instantiateMVars (← g.getType)
  restoreState before
  let isSaid (e : Expr) := e.isAppOfArity ``Dvd.dvd 4 || e.isAppOfArity ``HMod.hMod 6
  -- "a^2 = 4k + 1 for some k" is a calculation, whatever is divided in what is known.
  return (goal.find? isSaid).isSome && (goal.find? (·.isAppOf ``Exists)).isNone

/-- Whether `g` is only arithmetic, once "even", "divides" and "congruent" say what divides what -/
def isArithmetic (g : MVarId) : TacticM Bool := do
  let (g, _) ← asDivisibility (← withoutAuxDecls g)
  let g ← g.withContext do return (← g.intros).2
  closes g "omega"

/-- A script, for `recalling` -/
private structure FoundScript where
  script : Script
  deriving TypeName

/-- Close `g` by a routine step, and return the Lean for it. Definitions are unfolded only if it cannot
be done without. Where this is called, the facts in context are those that the Lean can be used with. -/
partial def routine? (g : MVarId) (heartbeats : Nat := 30000) : TacticM (Option Script) := do
  let found? ← recalling s!"routine {heartbeats}" #[] refusals g (Option.map FoundScript.mk <$> searchFor g)
  return found?.map (·.script)
where
  searchFor (g : MVarId) : TacticM (Option Script) := do
    let start ← saveState
    let taken := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail) |>.map (·.userName)
    -- A search that takes long has failed. What the sentence does next still has time. In all proofs of the tests, one that finds something needs less than
    -- 18000, and most need less than 200.
    tryCatchRuntimeEx (withTimeLimit heartbeats <| search g taken) fun _ => do
      restoreState start
      return none
  search (g : MVarId) (taken : Array Name) : TacticM (Option Script) := do
    -- From facts that contradict each other everything follows, but the writer does not mean that.
    let goal ← g.withContext do whnfR (← instantiateMVars (← g.getType))
    unless goal.isConstOf ``False do
      let start ← saveState
      let isAbsurd ← closes g "(exfalso; contradiction)"
      restoreState start
      if isAbsurd then return none
    let saved ← saveState
    let goals ← getGoals
    let g ← withoutAuxDecls g
    let given ← g.withContext do
      return (← getLCtx).decls.toArray.filterMap fun d? => d?.bind fun d =>
        if d.isImplementationDetail then none else some d.userName
    -- The goal can have fewer facts than the place where the script goes, and there a new fact must not hide one.
    let given := given ++ taken
    -- "Take n = 2": what `n` is has to be known.
    let values ← g.withContext do
      return (← getLCtx).decls.toArray.filterMap id |>.filter fun d => d.isLet && !d.isImplementationDetail
    let (g, named) ← if values.isEmpty then pure (g, #[]) else do
      let lean := s!"dsimp only [{", ".intercalate (values.toList.map (toString ·.userName))}] at *"
      match ← run? g lean with
      | some [g'] => pure (g', #[Line.tactic s!"try {lean}"])
      | _ => pure (g, #[])
    let rec concreteSets (g : MVarId) (close : MVarId → Script → TacticM (Option Script)) :
        TacticM (Option Script) := g.withContext do
      -- Sets without a variable in them can be compared element by element.
      let goal ← instantiateMVars (← g.getType)
      let some (_, a, b) := goal.eq? | return none
      let isSet (x : FVarId) : TacticM Bool := do return !(← isProp (← x.getType)) && !(← x.getType).isSort
      if ← (collectFVars (collectFVars {} a) b).fvarIds.anyM isSet then return none
      for name in ← extLemmasFor goal do
        let saved ← saveState
        let count := (← forallMetaTelescope (← inferType (← mkConstWithFreshMVarLevels name))).2.1.toList.countP (·.isExplicit)
        if let some goals ← run? g s!"refine {name}{String.join (List.replicate count " ?_")}" then
          let mut scripts : Array Script := #[]
          for g in goals do
            let some script ← close g #[] | break
            scripts := scripts.push script
          if scripts.size == goals.length then
            let first := Line.tactic s!"refine {name}{String.join (List.replicate goals.length " ?_")}"
            return some #[first, .goals scripts]
        restoreState saved
      return none
    let close (g : MVarId) (script : Script) : TacticM (Option Script) := do
      let mut (g, script) := (g, script)
      -- "If P, then Q" and "every x ∈ A is in B" are shown for the objects and facts that they start with.
      let opens (e : Expr) := e.consumeMData.isForall || e.consumeMData.isAppOf ``Not
      while opens (← instantiateMVars (← g.getType)) do
        let name ← g.withContext do
          let .forallE x T .. := (← instantiateMVars (← g.getType)).consumeMData | freshName "h" (given ++ script.introduced)
          freshName (if ← isProp T then "h" else cleanBinderName x false) (given ++ script.introduced)
        let some [g'] ← run? g s!"intro {name}" | break
        (g, script) := (g', script.push (.intro name))
      let negations := "simp only [not_or, not_exists, not_and, Classical.not_not]"
      match ← rewriteAll? g negations with
      | some (some (g', line)) => (g, script) := (g', script.push line)
      -- A computation with numbers can end here.
      | some none => return some (script.push (.tactic s!"{negations} at *" given))
      | none => pure ()
      -- "f(x) = 2 * x + 5 for every x" says what `f` is.
      let definitions ← g.withContext do
        return (← (← getLCtx).decls.toArray.filterMap id |>.filterM fun d => do
          if d.isImplementationDetail || !(← isProp d.type) then return false
          let type := (← instantiateMVars d.type).consumeMData
          let some (_, value, other) := type.getForallBody.eq? | return false
          let .fvar f := value.getAppFn | return false
          return type.isForall && value.isApp && !other.containsFVar f).map (·.userName)
      unless definitions.isEmpty do
        let lean := s!"simp only [{", ".intercalate (definitions.toList.map toString)}]"
        match ← rewriteAll? g lean with
        | some (some (g', line)) => (g, script) := (g', script.push line)
        | some none => return some (script.push (.tactic s!"{lean} at *" given))
        | none => pure ()
      let taken (script : Script) := given ++ script.introduced
      let (g₀, meanings) ← throughMeanings g (taken script)
      script := script ++ meanings
      let (g₁, parts) ← takeApart g₀ (taken script)
      script := script ++ parts
      let (g₂, more) ← instantiateNegations g₁ (taken script)
      script := script ++ more
      let before ← saveState
      if let some last ← closeInCases? g₂ (taken script) 2 then return some (script ++ last)
      restoreState before
      let (g₃, known) ← applyKnown g₂ (taken script)
      if known.isEmpty then return none
      script := script ++ known
      let (g₄, parts') ← takeApart g₃ (taken script)
      script := script ++ parts'
      let some last ← closeInCases? g₄ (taken script) 1 | return none
      return some (script ++ last)
    try
      let before ← saveState
      let withUnfolding (g : MVarId) (script : Script) : TacticM (Option Script) := do
        let before ← g.withContext factsOf
        let (g', unfolded) ← dsimpGoalWithRegistryTracked g
        if unfolded.isEmpty then return none
        let changed := (← g'.withContext factsOf).filterMap fun (n, type) =>
          if before.contains (n, type) then none else some n
        let goal := (← instantiateMVars (← g.getType)) != (← instantiateMVars (← g'.getType))
        close g' (script.push (.rewrite s!"dsimp only [{", ".intercalate (unfolded.toList.map toString)}]" changed goal))
      let mut found? ← close g named
      if found?.isNone then
        restoreState before
        found? ← withUnfolding g named
      if found?.isNone then
        restoreState before
        found? ← concreteSets g withUnfolding
        found? := found?.map (named ++ ·)
      if found?.isNone then
        restoreState before
        -- "S = A ∩ B and A ⊆ B" says what `S` is, too.
        let (g', parts) ← takeApart g given
        let (g', substituted) ← withoutNames g'
        unless substituted.isEmpty do
          let start ← saveState
          let substituted := parts ++ substituted
          found? ← close g' (named ++ substituted)
          if found?.isNone then
            restoreState start
            found? ← withUnfolding g' (named ++ substituted)
      if found?.isNone then
        -- "P, and Q": each of them can be a routine step.
        restoreState before
        if let some (p, q) := (← g.withContext do instantiateMVars (← g.getType)).and? then
          let parts ← g.withContext do
            return (← mkFreshExprSyntheticOpaqueMVar p, ← mkFreshExprSyntheticOpaqueMVar q)
          g.assign (mkApp4 (mkConst ``And.intro) p q parts.1 parts.2)
          if let some first ← routine? parts.1.mvarId! then
            if let some second ← routine? parts.2.mvarId! then
              found? := some (named.push (.give (.tuple #[.shown first, .shown second])))
      if found?.isNone then
        -- "Not both are odd, so one of them is even": what numbers leave as remainders is arithmetic.
        restoreState before
        let (g', lines) ← asDivisibility g
        unless lines.isEmpty do
          if let some last ← closeWith? g' ["omega"] then found? := some (named ++ lines |>.push last)
      if found?.isSome then setGoals goals else restoreState saved
      return found?
    catch _ =>
      restoreState saved
      return none

/-- `routine?` as a tactic. -/
@[tactic Distill.Core.routineTactic] def elabRoutine : Tactic := fun _ => do
  if (← routine? (← getMainGoal)).isNone then throwError "this is not a routine step"

/-- The method that names the tactic `kind`, if a library does, with the script that `find?` makes for `g`. What is recorded are the tactics, without what they
do not need. -/
private def runScript? (kind : SyntaxNodeKind) (g : MVarId) (find? : TacticM (Option Script)) (way := "") : TacticM (Option MethodRun) :=
    do recalling s!"method {kind} {way} {distill.numberFacts.get (← getOptions)}" #[] refusals g do
  let env ← getEnv
  let some method := (allMethods env).find? (·.tactics.any (·.isOfKind kind)) | return none
  let start ← saveState
  let some script ← find? | return none
  let found ← saveState
  let goals ← getGoals
  -- The shorter script can only be wrong if something was needed that it does not show.
  for shorter in [script.withoutUnfolding.tidy, script.tidy, script.tidyParts, script] do
    let text := asOneTactic shorter.write
    let .ok tactic := Parser.runParserCategory env `tactic text | continue
    restoreState start
    -- It has several parts, each of which had this time when it was found.
    if ← closes (← withoutAuxDecls g) text (heartbeats := 20000) then
      setGoals goals
      return some { method, tactic }
  restoreState found
  return none

/-- An equation between powers of numbers of which it is known that they are multiples: see `powersOfMultiples`. This is algebra, and is found at once or not at all. -/
def runPowers? (g : MVarId) : TacticM (Option MethodRun) := do
  let ways ← g.withContext do powersOfMultiples (← instantiateMVars (← g.getType))
  if ways.isEmpty then return none
  runScript? ``routineTactic g (do return (← closeWith? (← withoutAuxDecls g) ways).map (#[·])) "powers"

/-- `routine?` as a run of the method that names it. -/
def runRoutine? (g : MVarId) (heartbeats : Nat := 30000) : TacticM (Option MethodRun) :=
  runScript? ``routineTactic g (routine? g heartbeats) s!"{heartbeats}"

/-! ## Facts about numbers that a proof can be about

"b^2 is even, so b is even" is a step in many proofs, and all that is to be shown in others. So these are methods of their own: a sentence can name them, and
`distill.numberFacts` says when it need not. -/

/-- Introduce what a statement is about, and name the number whose square it is. -/
private partial def opened (g : MVarId) (lines : Script := #[]) : TacticM (MVarId × Script) := do
  let .forallE x T _ _ ← g.withContext do whnfR (← instantiateMVars (← g.getType)) | return (g, lines)
  let isFact ← g.withContext (isProp T)
  let name ← g.withContext (freshName (if isFact then "h" else x.eraseMacroScopes.toString) #[])
  let square? ← g.withContext do
    if !isFact then return none
    let .app (.app (.const ``Exists _) _) (.lam k _ body _) ← whnf T | return none
    return if body.eq?.any (·.2.1.isFVar) then some k.eraseMacroScopes.toString else none
  let texts := [s!"intro {name}"] ++ (square?.toList.map fun k => s!"obtain ⟨{k}, rfl⟩ := {name}")
  let mut g := g
  let mut lines := lines
  for text in texts do
    let some [g'] ← run? g text | return (g, lines)
    g := g'
    lines := lines.push (.tactic text)
  opened g lines

/-- A script by which `g` follows from what divides what, or from all remainders. -/
private partial def numberFacts? (g : MVarId) (way : NumberMethod) : TacticM (Option Script) := do
  let g ← withoutAuxDecls g
  let start ← saveState
  let act : TacticM (Option Script) := do
    -- "Squares are 0 or 1 modulo 3": a statement about all of them is about any one.
    let goal ← g.withContext do whnfR (← instantiateMVars (← g.getType))
    if goal.isForall && !goal.isArrow then
      let (g', lines) ← opened g
      return (← numberFacts? g' way).map (lines ++ ·)
    if goal.isAppOfArity ``And 2 then
      let some [a, b] ← run? g "refine ⟨?_, ?_⟩" | return none
      -- "So c^n is even and c is even": what is only arithmetic is seen at once, and is no step about numbers.
      let simply? (g : MVarId) : TacticM (Option Script) := do
        let before ← saveState
        let (g', lines) ← asDivisibility g
        if let some last ← closeWith? g' ["omega"] then return some (lines.push last)
        restoreState before
        return none
      let quick? := (← simply? a, ← simply? b)
      let first? ← if quick?.1.isSome then pure none else numberFacts? a way
      let second? ← if quick?.2.isSome then pure none else numberFacts? b way
      -- One part can be a routine step, but not both: then this is no step about numbers.
      if first?.isNone && second?.isNone then return none
      let some first ← (first? <|> quick?.1).elim (routine? a) (pure ∘ some) | return none
      let some second ← (second? <|> quick?.2).elim (routine? b) (pure ∘ some) | return none
      return some #[.tactic "refine ⟨?_, ?_⟩", .goals #[first, second]]
    if let some found ← divisibility? g way then return some found
    restoreState start
    let (g, lines) ← asDivisibility g
    if lines.isEmpty then return none
    return (← divisibility? g way).map (lines ++ ·)
  let found? ← tryCatchRuntimeEx (withTimeLimit 30000 act) fun _ => return none
  if found?.isNone then restoreState start
  return found?

def runDivisibility? (g : MVarId) : TacticM (Option MethodRun) := runScript? ``divisibilityTactic g (numberFacts? g .divisibility)
def runDivisibilityStep? (g : MVarId) : TacticM (Option MethodRun) := runScript? ``divisibilityTactic g (numberFacts? g .oneStep) "once"
def runMultiples? (g : MVarId) : TacticM (Option MethodRun) := runScript? ``divisibilityTactic g (numberFacts? g .multiples) "multiples"
/-- "This contradicts gcd(a, b) = 1", where it has been said already that 2 divides both -/
def runCommonDivisor? (g : MVarId) : TacticM (Option MethodRun) := runScript? ``divisibilityTactic g (numberFacts? g .commonDivisor) "common divisor"
def runRemainders? (g : MVarId) : TacticM (Option MethodRun) := runScript? ``remaindersTactic g (numberFacts? g .remainders)

private structure Uses where
  facts : FVarIdSet := {}
  seen : Std.HashSet Expr := {}
  /-- Of a lemma that Lean has made for this proof: which of its arguments a step uses -/
  lemmas : NameMap (Array Bool) := {}

mutual
/-- Collect the facts that stand where a step of the proof `e` uses them. -/
private partial def usesOf (e : Expr) : StateT Uses MetaM Unit := do
  if (← get).seen.contains e then return
  modify fun s => { s with seen := s.seen.insert e }
  match e with
  | .fvar x => modify fun s => { s with facts := s.facts.insert x }
  | .mdata _ e | .proj _ _ e => usesOf e
  | .lam _ _ body _ => usesOf (body.instantiate1 (.fvar (← mkFreshFVarId)))
  | .letE _ _ value body _ => usesOfBound value body
  | .app .. =>
    let (f, args) := (e.getAppFn, e.getAppArgs)
    match f with
    | .lam _ _ body _ => usesOfBound args[0]! (mkAppN body ((args.extract 1 args.size).map (·.liftLooseBVars 0 1)))
    | .const c _ =>
      -- The number that "b is even" gives. What a step knows about it is `Exists.choose_spec`.
      if c == ``Exists.choose || c == ``Classical.choose then return
      let isUsed ← argumentsOf c
      for h : i in [0:args.size] do if isUsed.getD i true then usesOf args[i]
    | _ => do usesOf f; args.forM usesOf
  | _ => return
/-- `have x := value; body`: if nothing uses `x`, nothing uses what is in `value`. -/
private partial def usesOfBound (value body : Expr) : StateT Uses MetaM Unit := do
  let x ← mkFreshFVarId
  usesOf (body.instantiate1 (.fvar x))
  if (← get).facts.contains x then usesOf value
/-- Which arguments of `c` a step uses: those that a person would write, and in a lemma of this proof those that its own proof uses -/
private partial def argumentsOf (c : Name) : StateT Uses MetaM (Array Bool) := do
  if let some known := (← get).lemmas.find? c then return known
  let env ← getEnv
  let some info := env.find? c | return #[]
  let isOfThisProof := (env.getModuleIdxFor? c).isNone && c.isInternalDetail
  let value? := if isOfThisProof then info.value? (allowOpaque := true) else none
  let found ← match value? with
    | some value => lambdaTelescope value fun xs body => do
      usesOf body
      let facts := (← get).facts
      return xs.map fun x => facts.contains x.fvarId!
    | none =>
      let mut explicit := #[]
      let mut type := info.type
      while type.isForall do
        explicit := explicit.push type.bindingInfo!.isExplicit
        type := type.bindingBody!
      pure explicit
  modify fun s => { s with lemmas := s.lemmas.insert c found }
  return found
end

/-- What `search` finds for `g`, from facts that the step needs.

The methods above rewrite every fact before they look, and Lean keeps facts as hidden arguments that no step looks at: `omega` takes "b is even" apart, and the
number that it gets then stands in the list of all numbers. So what a proof mentions does not say what it needs, and a reader would be told of facts that have
nothing to do with the step, or an author that a wrong reason is right. So the facts that no step uses are taken away, and the search has to succeed again. -/
def fromNeededFacts (search : MVarId → TacticM (Option MethodRun)) (g : MVarId) : TacticM (Option MethodRun) := do
  let start ← saveState
  let some run ← search g | return none
  let found ← saveState
  let (_, { facts := used, .. }) ← (usesOf (← instantiateMVars (.mvar g))).run {}
  restoreState start
  let idle ← g.withContext do
    (← getLCtx).decls.toArray.filterMap id |>.filterMapM fun d => do
      return if !d.isImplementationDetail && !used.contains d.fvarId && (← isProp d.type) then some d.fvarId else none
  let left ← g.tryClearMany idle
  if left != g then
    setGoals [left]
    if let some run ← search left then return some run
  restoreState found
  return some run

/-- Whether anything here is about powers or common divisors -/
def isAboutPowers (g : MVarId) : MetaM Bool := g.withContext do
  -- "Squares are 0 or 1 modulo 3"
  if (← getNumberFacts) == .free && (← instantiateMVars (← g.getType)).isForall then return true
  return ((← factsOf).map (·.2)).push (← instantiateMVars (← g.getType)) |>.any fun type => (type.find? fun e =>
    e.isAppOfArity ``Int.gcd 2 || e.isAppOfArity ``Nat.gcd 2 || e.isAppOfArity ``Nat.Coprime 2 || (e.isAppOfArity ``HPow.hPow 6 && !e.hasLooseBVars && ((e.getArg! 4).hasFVar || (e.getArg! 5).hasFVar)) ||
    -- "a * a ≡ 1 (mod 8)"
    (e.isAppOfArity ``HMul.hMul 6 && !e.hasLooseBVars && (e.getArg! 4).hasFVar && e.getArg! 4 == e.getArg! 5)).isSome

@[tactic Distill.Core.divisibilityTactic] def elabDivisibility : Tactic := fun _ => do
  if (← numberFacts? (← getMainGoal) .divisibility).isNone then throwError "this does not follow from what divides what"
@[tactic Distill.Core.remaindersTactic] def elabRemainders : Tactic := fun _ => do
  if (← numberFacts? (← getMainGoal) .remainders).isNone then throwError "this does not follow by looking at all remainders"

/-- The search for a method that is one, and no tactic of Lean -/
def searchOf? (method : Method) : Option (MVarId → TacticM (Option MethodRun)) :=
  if method.tactics.any (·.isOfKind ``routineTactic) then some runRoutine?
  else if method.tactics.any (·.isOfKind ``divisibilityTactic) then some runDivisibility?
  else if method.tactics.any (·.isOfKind ``remaindersTactic) then some runRemainders?
  else none

end Distill.English
