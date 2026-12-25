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

/-- What a proof shows by itself: `P`, `Q` and `P ∧ Q` for one of `P ∧ Q`, `b = a` for one of `a = b`, and "there is an `x` with `P`" for one of
"there is an `x` with `P ∧ Q`". -/
private partial def partsOfProof (proof type : Expr) : MetaM (Array (Expr × Expr)) := do
  let type := (← instantiateMVars type).consumeMData
  let here := #[(proof, type)] ++ (← fromOtherSide? proof type).toArray
  match type.getAppFnArgs with
  | (``And, #[p, q]) =>
    return here ++ (← partsOfProof (mkApp3 (mkConst ``And.left) p q proof) p) ++ (← partsOfProof (mkApp3 (mkConst ``And.right) p q proof) q)
  | (``Exists, #[α, .lam x _ body _]) =>
    withLocalDeclD x α fun a => withLocalDeclD `h (body.instantiate1 a) fun h => do
      let parts := (← partsOfProof h (body.instantiate1 a)).extract 1
      return here ++ (← parts.mapM fun (part, claim) =>
        return (← mkAppM ``Exists.imp #[← mkLambdaFVars #[a, h] part, proof], mkApp2 type.getAppFn α (← mkLambdaFVars #[a] claim)))
  | _ => return here

/-- Fill in the assumptions of a law with facts that are known. They can say what its variables are. -/
private partial def withKnownFacts (premises : List Expr) (done : MetaM (Option α)) : MetaM (Option α) := match premises with
  | [] => done
  | p :: rest => do
    if ← p.mvarId!.isAssigned then return ← withKnownFacts rest done
    let type ← instantiateMVars (← inferType p)
    for d in ← getLCtx do
      if d.isImplementationDetail || !(← isProp d.type) then continue
      let found? ← commitWhenSome? do
        unless ← isDefEq d.type type do return none
        unless ← isDefEq p d.toExpr do return none
        withKnownFacts rest done
      if found?.isSome then return found?
    return none

/-- The proof of `goal` by one of the laws of `name` alone, and which one. -/
private def byLawAlone? (name : Name) (goal : Expr) : MetaM (Option (Expr × Name)) := do
  for law in ← lawsOf name do
    let found? ← commitWhenSome? do
      let proof ← mkConstWithFreshMVarLevels law
      let (xs, infos, type) ← forallMetaTelescope (← inferType proof)
      for (part, claim) in ← partsOfProof (mkAppN proof xs) type do
        let found? ← commitWhenSome? do
          unless ← isDefEq claim goal do return none
          for x in xs, i in infos do
            if i.isInstImplicit && !(← x.mvarId!.isAssigned) then
              let some inst ← synthInstance? (← inferType x) | return none
              unless ← isDefEq x inst do return none
          let premises ← xs.toList.filterM fun x => do return !(← x.mvarId!.isAssigned) && (← isProp (← inferType x))
          withKnownFacts premises do
            let proof ← instantiateMVars part
            return if proof.hasExprMVar then none else some proof
        if found?.isSome then return found?
      return none
    if let some proof := found? then return some (proof, law)
  return none

/-- The proof of `goal` by one of the laws of `name`, and which one. If a fact says that `b = 1 * c`, then `b = c` is by the law `1 * a = a`: one
side of what is known is said in another way. -/
def byLaw? (name : Name) (goal : Expr) : MetaM (Option (Expr × Name)) := withReducibleAndInstances do
  if let some found ← byLawAlone? name goal then return some found
  let some (α, a, b) := goal.eq? | return none
  for d in (← getLCtx).decls.toList.reverse.filterMap id do
    if d.isImplementationDetail then continue
    let some (β, l, r) := (← instantiateMVars d.type).eq? | continue
    unless ← isDefEq α β do continue
    for (l, r, fact) in [(l, r, d.toExpr), (r, l, ← mkEqSymm d.toExpr)] do
      if (← isDefEq l a) && !(← isDefEq r b) then
        if let some (rest, law) ← byLawAlone? name (← mkEq r b) then return some (← mkEqTrans fact rest, law)
      if (← isDefEq r b) && !(← isDefEq l a) then
        if let some (first, law) ← byLawAlone? name (← mkEq a l) then return some (← mkEqTrans first fact, law)
  return none

/-- `proof`, as Lean reads it again. -/
def textOfProof (proof goal : Expr) : MetaM String := do
  for options in [(id : Options → Options), (·.setBool `pp.explicit true)] do
    let text := (← withOptions (fun o => (options o).setBool `pp.proofs true |>.setBool `pp.fieldNotation.generalized false) (ppExpr proof)).pretty 1000
    let isRead ← withoutModifyingState do
      try
        let .ok stx := Parser.runParserCategory (← getEnv) `term text | return false
        let read ← (Elab.Term.withoutErrToSorry do
          let e ← Elab.Term.elabTermEnsuringType stx goal
          Elab.Term.synthesizeSyntheticMVarsNoPostponing
          return !(← instantiateMVars e).hasExprMVar).run' {}
        return read
      catch _ => return false
    if isRead then return text
  throwError "Lean does not read its own text of a proof"

end Distill.English
