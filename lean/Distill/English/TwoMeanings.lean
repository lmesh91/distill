import Distill.Core.Operations
import Distill.Core.Sentences

/-!
# One symbol, one meaning

"Let P be a poset. Suppose that P is a spot." can give `P` two relations `≤`, and Lean takes the last one from there on. For a reader there is
one, so somebody has to say how they belong together. It is the same wherever the second one is introduced: in "for every …", in "there is …",
or in a definition. And it is as wrong for a text that Distill writes.
-/

namespace Distill.English

open Lean Meta Distill.Core

private def inWords' (t : Expr) : MetaM String := do
  match ← conceptOf? t [.ofType] with
  | some said => return (withArticle said.one).source
  | none => return s!"'{← ppExprClean t}'"

/-- Whether the structure `x` gives an operation to its set that one of the structures `before` gives, too, and that is not the same. -/
private def clashes? (before : Array Expr) (x : Expr) : MetaM (Option MessageData) := do
  let env ← getEnv
  let u ← instantiateMVars (← inferType x)
  let some set := u.getAppArgs.back? | return none
  unless set.isFVar do return none
  let all := before.push x
  for y in before do
    let t ← instantiateMVars (← inferType y)
    unless t.getAppArgs.back? == some set do continue
    let from? (cls : Name) (z : Expr) : MetaM (Option Expr) := do
      let others := all.filter (· != z)
      withTheReader Meta.Context (fun c => { c with localInstances := c.localInstances.filter fun i => !others.contains i.fvar }) do
        try return (← trySynthInstance (← mkAppM cls #[set])).toOption catch _ => return none
    -- Everything that is one operation, with a usual symbol or as a part of what these are made of
    let parts ← [t, u].flatMapM fun t => match t.getAppFn.constName? with
      | some cls => do
        -- `Decidable` is a class, and no structure.
        let parents ← if isStructure env cls then getAllParentStructures cls else pure #[]
        return parents.toList.filter fun c => (onlyField? env c).isSome
      | none => pure []
    let more := [``Union, ``Inter, ``SDiff, ``HasSubset, ``HasSSubset, ``Append, ``Mod, ``Max, ``Min, ``HasEquiv, ``Complement, ``AndOp, ``OrOp, ``XorOp]
    for cls in (symbolClasses.map (·.1) ++ more ++ parts).eraseDups do
      let (some a, some b) := (← from? cls y, ← from? cls x) | continue
      unless ← isDefEq a b do
        let symbol := (symbolClasses.find? (·.1 == cls)).elim "an operation" fun (_, symbol, _) => s!"'{symbol}'"
        return some <| ← addMessageContextFull m!"'{set}' has two meanings of {symbol} here, one as {← inWords' t} and one as {← inWords' u}. For a reader \
          it is one. Use something that is both, or give one of them another set"
  return none

/-- What is wrong if a symbol has two meanings somewhere in `e`. -/
partial def twoMeanings? (e : Expr) (known : Array Expr := #[]) : MetaM (Option MessageData) := do
  match e with
  | .forallE x t b i | .lam x t b i =>
    if let some found ← twoMeanings? t known then return some found
    withLocalDecl x i t fun a => do
      let isStructure := (← isClass? t).isSome
      if isStructure then if let some found ← clashes? known a then return some found
      twoMeanings? (b.instantiate1 a) (if isStructure then known.push a else known)
  | .letE x t v b _ =>
    if let some found ← twoMeanings? t known then return some found
    if let some found ← twoMeanings? v known then return some found
    withLetDecl x t v fun a => twoMeanings? (b.instantiate1 a) known
  | .app .. => do
    -- What is applied to the same things again has been seen, as in `a * b * c`.
    unless (e.find? fun e => e.isBinding || e.isLet).isSome do return none
    if let some found ← twoMeanings? e.getAppFn known then return some found
    e.getAppArgs.findSomeM? (twoMeanings? · known)
  | .mdata _ e | .proj _ _ e => twoMeanings? e known
  | _ => return none

end Distill.English
