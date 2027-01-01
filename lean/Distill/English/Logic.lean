import Distill.Core.Registry
import Distill.Core.Connectives
import Distill.Core.Concepts
import Distill.Core.Methods
import Distill.English.Script

/-!
# What follows by logic alone

"Since x, y, and z are a triple, x is even, and y is odd, z is odd", where it is known that this holds for all triples: such a step takes facts apart, puts
them together, uses a "for all" for the objects at hand, or gives an object that is known to exist. A person would write one line of Lean for it. This looks for
that line, before anything that unfolds definitions everywhere and searches.

The search goes from the goal backwards and is small on purpose: a step that needs more is not logic alone.
-/

namespace Distill.English.Logic

open Lean Meta Distill.Core

/-- A proof with the Lean text for it. `isAtom` says that it needs no parentheses as an argument. -/
structure Proof where
  pf : Expr
  lean : String
  isAtom : Bool := true
  deriving Inhabited

def Proof.arg (p : Proof) : String := if p.isAtom then p.lean else s!"({p.lean})"

/-- Something that is known. -/
structure Known where
  type : Expr
  proof : Proof

structure State where
  /-- What the search may still look at. -/
  fuel : Nat := 250
  /-- Definitions that were unfolded, and theorems that everybody knows. -/
  used : Array Name := #[]
  /-- What is being proved on the way to the goal, with how much is known there. Whoever needs it again goes round in a circle. -/
  open_ : List (Expr × Nat) := []

abbrev M := StateRefT State MetaM

private def spend : M Unit := do
  let st ← get
  if st.fuel == 0 then throwError "this is more than logic alone"
  set { st with fuel := st.fuel - 1 }

private def use (declName : Name) : M Unit := modify fun st => { st with used := if st.used.contains declName then st.used else st.used.push declName }

/-- Try `x`, and leave no trace if it does not succeed. -/
private def attempt (x : M (Option α)) : M (Option α) := do
  let saved ← (saveState : MetaM _)
  let used := (← get).used
  let found? ← try x catch _ => pure none
  if found?.isNone then
    (saved.restore : MetaM Unit)
    modify fun st => { st with used }
  return found?

/-- `primitive a b c` as what the document says it means. -/
private def unfolded? (e : Expr) : MetaM (Option (Expr × Name)) := do
  let some c := e.getAppFn.constName? | return none
  let env ← getEnv
  if (env.getModuleIdxFor? c).isSome then return none
  let some (.defnInfo _) := env.find? c | return none
  let some body ← delta? e (· == c) | return none
  return some (body.headBeta, c)

/-- The parts of what is known: `P` and `Q` for "P and Q", also where that is behind a word of the document. -/
partial def parts (k : Known) (depth : Nat := 6) : M (Array Known) := do
  if depth == 0 then return #[k]
  let type := (← instantiateMVars k.type).consumeMData
  let project (field : Name) (name : String) (type : Expr) : MetaM Known := do
    return { type, proof := { pf := ← mkAppM field #[k.proof.pf], lean := s!"{k.proof.arg}.{name}" } }
  if let some (p, q) := type.and? then
    return #[{ k with type }] ++ (← parts (← project ``And.left "left" p) (depth - 1)) ++ (← parts (← project ``And.right "right" q) (depth - 1))
  if let some (p, q) := type.iff? then
    return #[{ k with type }, ← project ``Iff.mp "mp" (← mkArrow p q), ← project ``Iff.mpr "mpr" (← mkArrow q p)]
  if let some (body, _) ← unfolded? type then
    if let some (p, q) := body.and? then
      let pf ← mkExpectedTypeHint k.proof.pf body
      let project (field : Name) (name : String) (type : Expr) : MetaM Known := do
        return { type, proof := { pf := ← mkAppM field #[pf], lean := s!"{k.proof.arg}.{name}" } }
      return #[{ k with type }] ++ (← parts (← project ``And.left "left" p) (depth - 1)) ++ (← parts (← project ``And.right "right" q) (depth - 1))
    return #[{ k with type }, { k with type := body }]
  return #[{ k with type }]

private def freshName (known : Array Known) : MetaM Name := do
  let taken (n : Name) := (known.any (·.proof.lean == toString n))
  let lctx ← getLCtx
  for i in [0:20] do
    let n := if i == 0 then `h else .mkSimple s!"h{i}"
    if !lctx.usesUserName n && !taken n then return n
  return `h20

/-- Whether `e` compares numbers, so that a calculation can decide it. -/
private def isComparison (e : Expr) : Bool :=
  let e := if e.isAppOfArity ``Not 1 then e.appArg! else e
  match e.getAppFn.constName?, e.getAppArgs[0]? with
  | some c, some type => [``Eq, ``Ne, ``LT.lt, ``LE.le, ``GT.gt, ``GE.ge].contains c && (type.isConstOf ``Int || type.isConstOf ``Nat)
  | _, _ => false

/-- "P and Q" as `P` and `Q`. -/
private partial def leaves (e : Expr) : Array Expr :=
  let e := e.consumeMData
  match e.and? with
  | some (p, q) => leaves p ++ leaves q
  | none => #[e]

/-- The proof of "P and Q" from the proofs of its `leaves`. -/
private partial def together (e : Expr) (proofs : Array Expr) (i : Nat) : MetaM (Expr × Nat) := do
  let some (p, q) := e.consumeMData.and? | return (proofs[i]!, i + 1)
  let (a, i) ← together p proofs i
  let (b, i) ← together q proofs i
  return (← mkAppM ``And.intro #[a, b], i)

/-- Prove a comparison from the comparisons `facts`. -/
private def calculate (facts : List Expr) (g : MVarId) : MetaM Unit := do
  let before ← g.withContext getLCtx
  let some g ← g.falseOrByContra | return
  g.withContext do
    let supposed := (← getLCtx).decls.toList.filterMap id |>.filter (!before.contains ·.fvarId) |>.map (·.toExpr)
    Lean.Elab.Tactic.Omega.omega (facts ++ supposed) g {}

mutual

/-- One of the facts says `goal`. -/
private partial def known? (goal : Expr) (known : Array Known) : M (Option Proof) := do
  for k in known.reverse do
    if ← withReducible (isDefEq k.type goal) then return some k.proof
  -- `a = b` is `b = a`.
  if let some (α, a, b) := goal.eq? then
    unless goal.hasExprMVar do
      for k in known.reverse do
        let some (_, b', a') := k.type.eq? | continue
        if a' == a && b' == b then
          let _ := α
          return some { pf := ← mkEqSymm k.proof.pf, lean := s!"{k.proof.arg}.symm" }
  -- `2 ∣ a` is what "a is even" means. Without objects to be found, this decides nothing by accident.
  if goal.hasExprMVar then return none
  for k in known.reverse do
    if k.type.isForall || k.type.isArrow then continue
    if ← (withoutModifyingState (isDefEq k.type goal) : MetaM Bool) then return some k.proof
  return none

/-- Prove each of `goals`, which can share objects that are still to be found. What decides the objects comes first. -/
private partial def all? (goals : Array Expr) (known : Array Known) (depth : Nat) : M (Option (Array Proof)) := do
  if goals.isEmpty then return some #[]
  let goals ← goals.mapM (instantiateMVars ·)
  let rank (g : Expr) : Nat := if !g.hasExprMVar then 1 else if isComparison g then 2 else 0
  let mut first := 0
  for i in [1:goals.size] do if rank goals[i]! < rank goals[first]! then first := i
  let goal := goals[first]!
  let rest := goals.eraseIdxIfInBounds first
  let finish (p : Proof) : M (Option (Array Proof)) := do
    let some others ← all? rest known depth | return none
    return some (others.insertIdxIfInBounds first p)
  if goal.hasExprMVar then
    for k in known do
      spend
      if let some found ← attempt (do
          unless ← withReducible (isDefEq k.type goal) do return none
          finish k.proof) then return some found
    -- Only what is put together from facts can still say which objects are meant.
    if (goal.and?).isNone && !goal.isAppOf ``Exists && (← unfolded? goal).isNone then return none
  let some p ← prove? goal known depth | return none
  finish p

/-- Prove `goal` from what is `known`. -/
partial def prove? (goal : Expr) (known : Array Known) (depth : Nat) : M (Option Proof) := do
  spend
  let goal := (← instantiateMVars goal).consumeMData
  if let some p ← known? goal known then return some p
  let here := (goal, known.size)
  let before := (← get).open_
  if depth == 0 || before.contains here then return none
  modify fun st => { st with open_ := here :: before }
  try proveStep? goal known depth finally modify fun st => { st with open_ := before }

private partial def proveStep? (goal : Expr) (known : Array Known) (depth : Nat) : M (Option Proof) := do
  if let some (p, q) := goal.and? then
    let some proofs ← all? (leaves goal) known depth | return none
    let _ := (p, q)
    return some { pf := (← together goal (proofs.map (·.pf)) 0).1, lean := s!"⟨{", ".intercalate (proofs.toList.map (·.lean))}⟩" }
  if let some (p, q) := goal.iff? then
    let some mp ← prove? (← mkArrow p q) known (depth - 1) | return none
    let some mpr ← prove? (← mkArrow q p) known (depth - 1) | return none
    return some { pf := ← mkAppM ``Iff.intro #[mp.pf, mpr.pf], lean := s!"⟨{mp.lean}, {mpr.lean}⟩" }
  if goal.isAppOfArity ``Exists 2 then
    let .lam _ type body _ := goal.appArg! | return none
    return ← attempt do
      let x ← mkFreshExprMVar type
      let some p ← prove? (body.instantiate1 x) known depth | return none
      let x ← instantiateMVars x
      if x.hasExprMVar then return none
      return some { pf := ← mkAppOptM ``Exists.intro #[type, goal.appArg!, x, p.pf]
                    lean := s!"⟨{← ppExprOneLine x}, {if p.lean.startsWith "⟨" then ((p.lean.drop 1).dropEnd 1).toString else p.lean}⟩" }
  -- "If P, then Q", "for all x", and "not P"
  let asArrow? := if goal.isAppOfArity ``Not 1 then some (mkForall `h .default goal.appArg! (mkConst ``False)) else if goal.isForall then some goal else none
  if let some (.forallE name type body _) := asArrow? then
    let isFact ← isProp type
    -- "There is no w such that …": suppose that there is one.
    if isFact && !body.hasLooseBVars then if let (``Exists, #[α, pred]) := type.consumeMData.getAppFnArgs then
      let .lam w _ _ _ := pred | return none
      let w := (← getLCtx).getUnusedName w.eraseMacroScopes
      return ← withLocalDeclD w α fun x => do
        let h ← freshName known
        withLocalDeclD h (pred.beta #[x]) fun hx => do
          let new ← parts { type := pred.beta #[x], proof := { pf := hx, lean := toString h } }
          let some p ← prove? body (known ++ new) (depth - 1) | return none
          -- It is no reason against something that the other facts contradict each other.
          if body.isConstOf ``False && !p.pf.containsFVar hx.fvarId! then return none
          let inner ← mkLambdaFVars #[x, hx] p.pf
          let pf ← withLocalDeclD `h type fun ex => do mkLambdaFVars #[ex] (← mkAppM ``Exists.elim #[ex, inner])
          return some { pf, lean := s!"fun ⟨{w}, {h}⟩ => {p.lean}", isAtom := false }
    let x ← if isFact then freshName known else pure name.eraseMacroScopes
    return ← withLocalDeclD x type fun h => do
      let new ← if isFact then parts { type, proof := { pf := h, lean := toString x } } else pure #[]
      let some p ← prove? (body.instantiate1 h) (known ++ new) (if isFact then depth - 1 else depth) | return none
      if body.isConstOf ``False && !p.pf.containsFVar h.fvarId! then return none
      return some { pf := ← mkLambdaFVars #[h] p.pf, lean := s!"fun {x} => {p.lean}", isAtom := false }
  if let some (p, q) := goal.app2? ``Or then
    for (side, other, intro, name) in [(p, q, ``Or.inl, ".inl"), (q, p, ``Or.inr, ".inr")] do
      if let some found ← attempt (prove? side known (depth - 1)) then
        let _ := other
        let pf := mkApp3 (mkConst intro) p q found.pf
        return some { pf, lean := s!"{name} {found.arg}", isAtom := false }
    return none
  if goal.isConstOf ``False then
    for k in known.reverse do
      let some (refuted : Expr) ← negated? k.type | continue
      if refuted.hasExprMVar then continue
      if let some p ← attempt (prove? refuted known (depth - 1)) then
        return some { pf := mkApp k.proof.pf p.pf, lean := s!"{k.proof.arg} {p.arg}", isAtom := false }
    return ← opposite? known
  -- What a definition of the document says
  if let some (body, c) ← unfolded? goal then
    if let some p ← attempt (prove? body known depth) then
      use c
      -- A tactic does not see what a word of the document means.
      let lean ← if p.lean.startsWith "by " then do
          let said ← ppExprOneLine body
          pure s!"by change {said}; {p.lean.drop 3}"
        else pure p.lean
      return some { p with pf := ← mkExpectedTypeHint p.pf goal, lean }
  if let some p ← apply? goal known depth then return some p
  if let some p ← common? goal known then return some p
  -- A calculation, from nothing or from one of the facts: `b ^ 2 + a ^ 2 = c ^ 2`
  if isComparison goal && !goal.hasExprMVar then
    let comparisons := (known.filter fun k => isComparison k.type && !k.type.hasExprMVar).reverse
    let ways := #[none] ++ comparisons.map some
    for way in ways do
      spend
      let lean? ← way.mapM fun k => return (k, (← instantiateMVars (← inferType k.proof.pf)) != k.type || k.proof.lean.contains '.')
      let byOmega (facts : List Expr) : MetaM (Option Expr) := do
        let g ← mkFreshExprSyntheticOpaqueMVar goal
        try calculate facts g.mvarId!; return some (markMethod ``Lean.Parser.Tactic.omega (← instantiateMVars g)) catch _ => return none
      match lean? with
      | none =>
        if let some pf ← byOmega [] then return some { pf, lean := "by omega", isAtom := false }
      | some (k, false) =>
        if let some pf ← byOmega [k.proof.pf] then return some { pf, lean := "by omega", isAtom := false }
      | some (k, true) =>
        -- `omega` does not see what a word of the document means, so this part of the fact is a step of its own, in the proof as in its text.
        let some body ← withLocalDeclD `this k.type fun h => do (← byOmega [h]).mapM fun pf => return pf.abstract #[h] | continue
        let isWord := (← instantiateMVars (← inferType k.proof.pf)) != k.type
        let said ← if isWord then pure s!" : {← ppExprOneLine k.type}" else pure ""
        return some { pf := .letE `this k.type k.proof.pf body true, lean := s!"by have{said} := {k.proof.lean}; omega", isAtom := false }
  return none

/-- A fact "for all x, if P, then Q", for the objects of the goal. -/
private partial def apply? (goal : Expr) (known : Array Known) (depth : Nat) : M (Option Proof) := do
  for k in known.reverse do
    unless k.type.isForall && !k.type.isAppOf ``Not do continue
    spend
    if let some p ← attempt (do
        let (xs, _, conclusion) ← forallMetaTelescopeReducing k.type
        unless ← withReducible (isDefEq conclusion goal) do return none
        let premises ← xs.filterM fun x => do isProp (← inferType x)
        let some proofs ← all? (← premises.mapM (inferType ·)) known (depth - 1) | return none
        for x in premises, p in proofs do unless ← isDefEq x p.pf do return none
        let pf ← instantiateMVars (mkAppN k.proof.pf xs)
        if pf.hasExprMVar then return none
        let mut lean := k.proof.arg
        for x in xs do
          lean := lean ++ " " ++ (← match premises.idxOf? x with
            | some i => pure proofs[i]!.arg
            | none => do
              let text ← ppExprOneLine (← instantiateMVars x)
              pure (if text.contains ' ' then s!"({text})" else text))
        return some { pf, lean, isAtom := xs.isEmpty }) then return some p
  return none

/-- What everybody knows: an integer that is not odd is even. -/
private partial def common? (goal : Expr) (known : Array Known) : M (Option Proof) := do
  for fact in ← factsFor goal do
    spend
    if let some p ← attempt (do
        let g ← mkFreshExprMVar goal
        let mut lean := toString (← unresolveNameGlobal fact)
        let theorem_ ← mkConstWithFreshMVarLevels fact
        let (xs, infos, conclusion) ← forallMetaTelescope (← inferType theorem_)
        unless ← withReducible (isDefEq conclusion goal) do return none
        for x in xs, info in infos do
          if ← isProp (← inferType x) then
            let some p ← known? (← instantiateMVars (← inferType x)) known | return none
            unless ← isDefEq x p.pf do return none
            lean := lean ++ " " ++ p.arg
          else if info.isExplicit then lean := lean ++ " " ++ (← do
            let text ← ppExprOneLine (← instantiateMVars x)
            pure (if text.contains ' ' then s!"({text})" else text))
        let _ := g
        let pf ← instantiateMVars (mkAppN theorem_ xs)
        if pf.hasExprMVar then return none
        use fact
        return some { pf, lean, isAtom := false }) then return some p
  return none

/-- "n is even" and "n is odd" -/
private partial def opposite? (known : Array Known) : M (Option Proof) := do
  for k in known.reverse do
    if k.type.isForall || k.type.hasExprMVar then continue
    if let some p ← common? (mkNot k.type) known then
      return some { pf := mkApp p.pf k.proof.pf, lean := s!"{p.lean} {k.proof.arg}", isAtom := false }
  return none

end

/-- The Lean for `goal`, if it follows from `facts` by logic alone, and what it uses that the facts do not say. -/
def follows? (goal : Expr) (facts : Array (Expr × String)) : MetaM (Option (Proof × Array Name)) := do
  let run : M (Option Proof) := do
    let mut known := #[]
    for (pf, lean) in facts do known := known ++ (← parts { type := ← instantiateMVars (← inferType pf), proof := { pf, lean } })
    -- What has been said in so many words comes before what is a part of something else, or what a word of the document means.
    let mut inside := #[]
    let mut said := #[]
    for k in known do
      if !k.proof.lean.contains '.' && (← instantiateMVars (← inferType k.proof.pf)) == k.type then said := said.push k else inside := inside.push k
    known := inside ++ said
    -- What needs the fewest steps comes first.
    for depth in [1, 2, 3, 4, 6] do
      if let some p ← attempt (prove? goal known depth) then return some p
      modify fun st => { st with fuel := 250 }
    return none
  let saved ← saveState
  try
    let (found?, st) ← run.run {}
    let some p := found? | saved.restore; return none
    let pf ← instantiateMVars p.pf
    if pf.hasExprMVar || pf.hasSorry then saved.restore; return none
    return some ({ p with pf }, st.used)
  catch _ =>
    saved.restore
    return none

end Distill.English.Logic
