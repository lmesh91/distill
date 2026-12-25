import Distill.Core.Phrase

/-!
# What a definition says, as a reason

"A group is a set G with … such that for all a ∈ G, a * 1 = a and 1 * a = a." Then `e = e * 1` holds "by the definition of group". A reader takes
the law, puts `e` for `a`, takes one half of it, and reads the equation from the other side. All of that is this one step, and nothing
more is: a claim that needs two laws needs two sentences.
-/

namespace Distill.English

open Lean Meta Distill.Core

/-- The laws of a structure or a class, as theorems about it. -/
def lawsOf (name : Name) : MetaM (Array Name) := do
  let env ← getEnv
  (getStructureFieldsFlattened env name).filterMapM fun field => do
    let some owner := findField? env name field | return none
    let some info := getFieldInfo? env owner field | return none
    let isLaw ← forallTelescopeReducing (← getConstInfo info.projFn).type fun _ type => isProp type
    return if isLaw then some info.projFn else none

/-- `b = a` for a proof of `a = b` -/
private def fromOtherSide? (proof type : Expr) : MetaM (Option (Expr × Expr)) := do
  if let some (_, a, b) := type.eq? then return some (← mkEqSymm proof, ← mkEq b a)
  if let some (_, a, b) := type.ne? then return some (← mkAppM ``Ne.symm #[proof], ← mkAppM ``Ne #[b, a])
  if let some (p, q) := type.iff? then return some (← mkAppM ``Iff.symm #[proof], mkIff q p)
  return none

/-- Something that a proof shows, if the `premises` are facts, too -/
private structure Shown where
  proof : Expr
  claim : Expr
  premises : List Expr := []

/-- What a proof shows by itself: `P`, `Q` and `P ∧ Q` for one of `P ∧ Q`, `b = a` for one of `a = b`, "there is an `x` with `P`" for one of
"there is an `x` with `P ∧ Q`", and `Q` for one of `P ↔ Q` if `P` is a fact. -/
private partial def partsOfProof (proof type : Expr) : MetaM (Array Shown) := do
  let type := (← instantiateMVars type).consumeMData
  let here := #[{ proof, claim := type : Shown }] ++ (← fromOtherSide? proof type).toArray.map fun (proof, claim) => { proof, claim : Shown }
  match type.getAppFnArgs with
  | (``And, #[p, q]) =>
    return here ++ (← partsOfProof (mkApp3 (mkConst ``And.left) p q proof) p) ++ (← partsOfProof (mkApp3 (mkConst ``And.right) p q proof) q)
  | (``Iff, #[p, q]) =>
    let half (proof p q : Expr) : MetaM (Array Shown) := do
      let fact ← mkFreshExprMVar p
      return (← partsOfProof (mkApp4 (mkConst ``Iff.mp) p q proof fact) q).map fun s => { s with premises := fact :: s.premises }
    return here ++ (← half proof p q) ++ (← half (← mkAppM ``Iff.symm #[proof]) q p)
  | (``Exists, #[α, .lam x _ body _]) =>
    withLocalDeclD x α fun a => withLocalDeclD `h (body.instantiate1 a) fun h => do
      -- What needs another fact about `x` is not known without `x`.
      let parts := ((← partsOfProof h (body.instantiate1 a)).extract 1).filter (·.premises.isEmpty)
      return here ++ (← parts.mapM fun part => return { proof := ← mkAppM ``Exists.imp #[← mkLambdaFVars #[a, h] part.proof, proof],
                                                        claim := mkApp2 type.getAppFn α (← mkLambdaFVars #[a] part.claim) })
  | _ => return here

/-- What is known where the claim is, with the halves of each fact -/
private def knownFacts : MetaM (Array Shown) := do
  (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail) |>.flatMapM fun d => do
    if !(← isProp d.type) then return #[]
    return (← partsOfProof d.toExpr d.type).filter (·.premises.isEmpty)

/-- Fill in the assumptions of a law with `facts`. They can say what its variables are. -/
private partial def withFacts (facts : Array Shown) (premises : List Expr) (done : MetaM (Option α)) : MetaM (Option α) := match premises with
  | [] => done
  | p :: rest => do
    if ← p.mvarId!.isAssigned then return ← withFacts facts rest done
    let type ← instantiateMVars (← inferType p)
    -- "a ≤ b and b ≤ c" is two facts.
    if let some (l, r) := type.and? then
      let (h, k) := (← mkFreshExprMVar l, ← mkFreshExprMVar r)
      p.mvarId!.assign (mkApp4 (mkConst ``And.intro) l r h k)
      return ← withFacts facts (h :: k :: rest) done
    for fact in facts do
      let found? ← commitWhenSome? do
        unless ← isDefEq fact.claim type do return none
        unless ← isDefEq p fact.proof do return none
        withFacts facts rest done
      if found?.isSome then return found?
    return none

/-- The proof of `goal` by one of the laws of `name` alone, and which one. -/
private def byLawAlone? (name : Name) (facts : Array Shown) (goal : Expr) : MetaM (Option (Expr × Name)) := do
  for law in ← lawsOf name do
    let found? ← commitWhenSome? do
      let proof ← mkConstWithFreshMVarLevels law
      let (xs, infos, type) ← forallMetaTelescope (← inferType proof)
      for part in ← partsOfProof (mkAppN proof xs) type do
        let found? ← commitWhenSome? do
          unless ← isDefEq part.claim goal do return none
          for x in xs, i in infos do
            if i.isInstImplicit && !(← x.mvarId!.isAssigned) then
              let some inst ← synthInstance? (← inferType x) | return none
              unless ← isDefEq x inst do return none
          let premises ← xs.toList.filterM fun x => do return !(← x.mvarId!.isAssigned) && (← isProp (← inferType x))
          withFacts facts (premises ++ part.premises) do
            let proof ← instantiateMVars part.proof
            return if proof.hasExprMVar then none else some proof
        if found?.isSome then return found?
      return none
    if let some proof := found? then return some (proof, law)
  return none

/-- The proof of `goal` by one of the laws of `name`, and which one. "For all a ∈ G, a * 1 = a" is about any `a`, and "if P, then Q" is `Q` where `P`
is known. If a fact says that `b = 1 * c`, then `b = c` is by the law `1 * a = a`: one side of what is known is said in another way. -/
def byLaw? (name : Name) (goal : Expr) : MetaM (Option (Expr × Name)) := withReducibleAndInstances <|
  forallTelescope goal fun xs goal => do
    let some (proof, law) ← find? goal | return none
    return some (← mkLambdaFVars xs proof, law)
where find? (goal : Expr) : MetaM (Option (Expr × Name)) := do
  let facts ← knownFacts
  if let some found ← byLawAlone? name facts goal then return some found
  let some (α, a, b) := goal.eq? | return none
  for fact in facts.reverse do
    let some (β, l, r) := fact.claim.eq? | continue
    unless ← isDefEq α β do continue
    if (← isDefEq l a) && !(← isDefEq r b) then
      if let some (rest, law) ← byLawAlone? name facts (← mkEq r b) then return some (← mkEqTrans fact.proof rest, law)
    if (← isDefEq r b) && !(← isDefEq l a) then
      if let some (first, law) ← byLawAlone? name facts (← mkEq a l) then return some (← mkEqTrans first fact.proof, law)
  return none

end Distill.English
