import Distill.Informalize.Reasons

/-!
# Calculations

`rw`, `simp` and `calc` prove a statement by a chain of rewrites, and their proof terms contain every
one of them. Here the chain is read from the term, as "a * c = b * c (since a = b) = c * b (by …)".
What only moves a rewrite to its place (`congrArg`, `Eq.trans`, …) is not shown.
-/

namespace Distill.Informalize

open Lean Meta Elab Distill.Core

/-- One rewrite in a proof: `before` became `after`. -/
structure Rewrite where
  before : Expr
  after : Expr
  /-- Why, and the part of `before` that it is about. -/
  proof : Expr
  part : Expr
  deriving Inhabited

/-- A proof with more rewrites is not read. -/
private def maxRewrites := 60
/-- As much of a calculation as a reader is shown. -/
private def maxLinks := 8

private abbrev RewriteM := StateT (Array Rewrite) MetaM

/-- Collect the rewrites in `proof : a = b`, where `wrap a` is the whole expression. -/
private partial def visit (proof : Expr) (wrap : Expr → MetaM Expr) : RewriteM Unit := do
  if (← get).size > maxRewrites then throwError "too long"
  let proof := proof.consumeMData.headBeta
  let app (f a : Expr) := (mkApp f a).headBeta
  match proof.getAppFnArgs with
  | (``Eq.trans, #[_, _, _, _, p, q]) => visit p wrap; visit q wrap
  | (``Eq.symm, #[_, _, _, p]) =>
    let (_, found) ← (visit p wrap).run #[]
    let turned := found.reverse.map fun r =>
      -- The part is only compared with the whole.
      { r with before := r.after, after := r.before, part := if r.part == r.before then r.after else r.part }
    modify (· ++ turned)
  | (``congrArg, #[_, _, _, _, f, p]) => visit p (wrap <| app f ·)
  | (``congrFun, #[_, _, _, _, p, a]) | (``congrFun', #[_, _, _, _, p, a]) => visit p (wrap <| app · a)
  | (``congr, #[_, _, _, g, a, _, p, q]) => visit p (wrap <| app · a); visit q (wrap <| app g ·)
  | (``implies_congr, #[_, p', q, _, h, k]) =>
    visit h (wrap <| mkForall `h .default · q); visit k (wrap <| mkForall `h .default p' ·)
  | (``forall_congr, #[_, _, _, h]) => under h fun xs e => mkForallFVars xs e
  | (``funext, #[_, _, _, _, h]) => under h fun xs e => mkLambdaFVars xs e
  | (``id, #[_, p]) => visit p wrap
  | (``Eq.refl, _) | (``rfl, _) => return
  | (``propext, #[a, b, p]) => leaf a b p
  | _ =>
    let some (_, a, b) := (← whnfR (← inferType proof)).eq? | throwError "not a rewrite"
    leaf a b proof
where
  leaf (a b proof : Expr) : RewriteM Unit := do
    let rewrite := { before := ← wrap a, after := ← wrap b, proof, part := a }
    if rewrite.before != rewrite.after then modify (·.push rewrite)
  under (h : Expr) (close : Array Expr → Expr → MetaM Expr) : RewriteM Unit := do
    let found ← lambdaBoundedTelescope h.consumeMData 1 fun xs body => do
      if xs.isEmpty then throwError "not a rewrite"
      let (_, found) ← (visit body fun e => do wrap (← close xs e)).run #[]
      found.mapM fun r => return { r with proof := ← mkLambdaFVars xs r.proof }
    modify (· ++ found)

/-- A proof by rewriting, taken apart. -/
structure Rewriting where
  rewrites : Array Rewrite
  /-- The proof of what the goal became, or of the fact that was rewritten. -/
  rest? : Option Expr := none
  /-- A fact was rewritten, and not the goal. -/
  forward : Bool := false

/-- Take a proof by rewriting apart. -/
partial def rewriting? (proof : Expr) : MetaM (Option Rewriting) := do
  if !isRewriting proof then return none
  try some <$> go proof catch _ => return none
where
  read (proof : Expr) : MetaM (Array Rewrite) := return (← (visit proof pure).run #[]).2
  go (marked : Expr) : MetaM Rewriting := do
    let proof := marked.consumeMData
    match proof.getAppFnArgs with
    | (``of_eq_true, #[_, h]) => return { rewrites := ← read h }
    | (``id, #[_, p]) => go p
    | (``Eq.mpr, #[_, _, h, p]) =>
      let after ← go p
      if after.forward then return { rewrites := ← read h, rest? := p }
      return { after with rewrites := (← read h) ++ after.rewrites }
    | (``Eq.mp, #[_, _, h, p]) =>
      let before ← go p
      if !before.forward && !before.rewrites.isEmpty then
        return { rewrites := ← read h, rest? := p, forward := true }
      return { before with rewrites := before.rewrites ++ (← read h), forward := true }
    -- With its mark, which says how it was proved.
    | _ => return { rewrites := #[], rest? := marked }

/-! ## As a chain -/

/-- Add what Lean did by computing or unfolding, which leaves nothing in the proof. -/
private def fillGaps (start : Expr) (rewrites : Array Rewrite) : MetaM (Array Rewrite) := do
  let mut (state, out) := (start, #[])
  for r in rewrites do
    if !(← readsTheSame state r.before) then
      let same ← mkEqRefl state
      out := out.push { before := state, after := r.before, proof := same, part := state }
    out := out.push r
    state := r.after
  return out

/-- A link of a chain, with everything that its proofs rest on. The chain shows what each theorem
says, so it is named here. -/
private def link (declName : Name) (claim right : Expr) (proofs : Array Expr) :
    MetaM (Link Formula Reason) := do
  let mut facts : Array Expr := #[]
  let mut reason : Reason := {}
  for proof in proofs do
    let proves ← instantiateMVars (← inferType proof)
    let (used, by_) ← analyzeProofTerm declName (← getLCtx) proves proof (inRewriting := true)
    facts := facts ++ used.filter (!facts.contains ·)
    let new := by_.theorems.filter fun c => !reason.theorems.any (·.declName == c.declName)
    let new := new.map fun c => if c.name matches .statement _ then { c with name := .leanName } else c
    reason := {
      theorems := reason.theorems ++ new
      definition? := reason.definition? <|> by_.definition?
      method? := reason.method? <|> by_.method? }
  return { claim := ← Formula.of claim, right := ← Formula.of right
           facts := ← facts.mapM (Formula.of ·), reason }

/-- Tactics such as `ring` write numbers in a way of their own on the way. Go past that, to what the
next link reaches. -/
private def withoutInternals (env : Environment) (links : Array (Link Formula Reason)) :
    Array (Link Formula Reason) := Id.run do
  let mut out := #[]
  let mut skipped : Array (Link Formula Reason) := #[]
  for link in links do
    if (link.right.expr.find? fun e => e.isConst && isTacticInternal env e.constName!).isSome then
      skipped := skipped.push link
      continue
    let some first := skipped[0]? | out := out.push link; continue
    let .app (.app relation _) right := link.claim.expr | out := out.push link; continue
    let .app (.app _ left) _ := first.claim.expr | out := out.push link; continue
    -- What the tactic did in between is its own business, but not the facts.
    out := out.push { link with
      claim := { link.claim with expr := mkApp2 relation left right }
      facts := withoutRepeats (skipped.flatMap (·.facts) ++ link.facts) }
    skipped := #[]
  return out

/-- A chain, or the start of one that is too long. -/
private def calculate (start : Expr) (links : Array (Link Formula Reason)) :
    MetaM (Array (Move Formula Reason)) := do
  let start ← Formula.of start
  let links := withoutInternals (← getEnv) links
  if links.isEmpty then return #[]
  if links.size ≤ maxLinks then return #[.calculate start links]
  return #[.calculate start (links.extract 0 maxLinks), .shortened]

/-- `l = … = r` from rewrites of `l = r` until both sides are the same, or are equal by `rest?`. -/
private def equation? (declName : Name) (goal : Expr) (r : Rewriting) :
    MetaM (Option (Array (Move Formula Reason))) := do
  let some (_, l, right) := goal.eq? | return none
  if ← isProp l then return none
  let mut (left, right) := (l, right)
  let mut fromLeft := #[]
  let mut fromRight := #[]
  let mut closing? := r.rest?
  for rewrite in ← fillGaps goal r.rewrites do
    let some (_, l', r') := rewrite.after.eq? |
      -- `(l = r) = True`, because of a fact or because both sides are the same.
      if !rewrite.after.isConstOf ``True then return none
      closing? := some (← mkOfEqTrue rewrite.proof)
      break
    -- "x * 2 = 0 ↔ x = 0" does not say that x * 2 = x.
    if rewrite.part == rewrite.before && !rewrite.proof.isAppOf ``Eq.refl then return none
    if l' != left then
      fromLeft := fromLeft.push (← link declName (← mkEq left l') l' #[rewrite.proof])
    if r' != right then
      fromRight := fromRight.push (← link declName (← mkEq r' right) right #[rewrite.proof])
    (left, right) := (l', r')
  if !(← readsTheSame left right) then
    let some closing := closing? | return none
    let claim ← mkEq left right
    if closing.isMVar || !(← isDefEq (← inferType closing) claim) then return none
    fromLeft := fromLeft.push (← link declName claim right #[closing])
  let links := fromLeft ++ fromRight.reverse
  return some (← calculate l links)

/-- `p ↔ p₁ ↔ p₂` from rewrites of the proposition `start`. -/
private def equivalence (declName : Name) (start : Expr) (r : Rewriting) :
    MetaM (Array (Move Formula Reason)) := do
  let mut links := #[]
  let mut state := start
  let mut proofs := #[]
  for rewrite in ← fillGaps start r.rewrites do
    if !isTidying start (← inferType rewrite.proof) then proofs := proofs.push rewrite.proof
    if isTidying start rewrite.after || rewrite.after == state then continue
    links := links.push (← link declName (mkIff state rewrite.after) rewrite.after proofs)
    (state, proofs) := (rewrite.after, #[])
  if links.isEmpty then return #[]
  calculate start links

/-- The steps of a `calc`, or of proofs joined by `.trans`: what each says, and its proof. -/
partial def calcSteps (claim proof : Expr) : Array (Expr × Expr) :=
  match proof.consumeMData.getAppFnArgs with
  | (``Trans.trans, #[_, _, _, r, s, _, _, a, b, c, p, q]) =>
    calcSteps (mkApp2 r a b).headBeta p ++ calcSteps (mkApp2 s b c).headBeta q
  | (``Eq.trans, #[α, a, b, c, p, q]) =>
    let eq := mkApp3 (.const ``Eq proof.consumeMData.getAppFn.constLevels!) α
    calcSteps (eq a b) p ++ calcSteps (eq b c) q
  | (``Iff.trans, #[a, b, c, p, q]) => calcSteps (mkIff a b) p ++ calcSteps (mkIff b c) q
  | _ => #[(claim, proof)]

/-- `a = b ≤ c` from a `calc`, if there is a symbol between the sides of each step. A step whose proof has no words gets no reason here. -/
def calcChain (declName : Name) (steps : Array (Expr × Expr)) :
    MetaM (Option (Move Formula Reason)) := do
  let mut links := #[]
  let mut start? := none
  for (claim, proof) in steps do
    let claim ← instantiateMVars claim
    if claim.getAppNumArgs < 2 then return none
    start? := start? <|> some claim.appFn!.appArg!
    let proofs := if isOpaqueProof (← getEnv) proof then #[] else #[proof]
    let next ← link declName claim claim.appArg! proofs
    if (← next.claim.symbol?).isNone then return none
    links := links.push next
  let some start := start? | return none
  return some <| .calculate (← Formula.of start) (withoutInternals (← getEnv) links)

/-- The calculation in a proof of `claim` by rewriting. -/
def calculation (declName : Name) (claim proof : Expr) :
    MetaM (Array (Move Formula Reason)) := do
  let some r := ← rewriting? proof | return #[]
  if r.forward then
    let some fact := r.rest? | return #[]
    return ← equivalence declName (← instantiateMVars (← inferType fact)) r
  let claim := claim.consumeMData
  if let some chain ← equation? declName claim r then return chain
  equivalence declName claim r

end Distill.Informalize
