import Distill.Core.Lookup
import Lean

/-!
# Whether an operation is the one that everybody means

"1 / 2" stands for `HDiv.hDiv` with an instance, and the instance says what is calculated. With

    local instance : HDiv Nat Nat Nat where hDiv _ _ := 7

`1 / 2 = 7` is true, and nothing in the formula shows why. So a symbol may only be written by itself if its instance is the
one that the reader takes it for:

- An instance of a library, which has one for each thing that it declares.
- Any other one if Lean finds nothing else without it, or finds the same. But no reader expects a new operation of numbers
  that everybody knows, so it has to be the same there.

Every other instance has to be named where it is used. This asks Lean, so there is no list of operations here.
-/

namespace Distill.Core

open Lean Meta

/-- Numbers where a reader can take a numeral for what it always is, and knows how to calculate. In `ZMod 3`, "5 = 2" is true. -/
def isUsualNumbers (type : Expr) : Bool :=
  type.consumeMData.getAppFn.constName?.any [``Nat, ``Int, ``Rat, `Real, `Complex, `NNReal, `NNRat, `ENat, `ENNReal, `EReal].contains

/-- Libraries whose instances agree with each other. -/
private def libraries : List Name := [`Init, `Std, `Lean, `Lake, `Batteries, `Mathlib, `Distill, `Aesop, `Qq, `ProofWidgets, `Plausible, `ImportGraph, `LeanSearchClient, `Cli]

/-- Whether `c` is from Lean or a library, and not from the author. -/
def isOfLibrary (env : Environment) (c : Name) : Bool :=
  (env.getModuleIdxFor? c).any fun i => libraries.contains env.header.moduleNames[i]!.getRoot

/-- Whether `c` is from this file or this project. Something from a library that nobody here knows is neither. -/
def isOwn (env : Environment) (c : Name) : Bool :=
  (env.getModuleIdxFor? c).all fun i => !isOfLibrary env c && env.header.moduleNames[i]!.getRoot == env.mainModule.getRoot

/-- Instances that are written out, as `⟨fun a b => 7⟩`, say something of their own. -/
private def isWrittenOut (env : Environment) (inst : Expr) : Bool :=
  (inst.find? fun e => e.isLambda || e.constName?.any fun c =>
    match definedAs? env c with | some (.ctorInfo i) => isClass env i.induct | _ => false).isSome

/-- The instances that the operations in `e` are given. -/
private partial def instancesIn (env : Environment) (e : Expr) : Array Expr := (go e |>.run ({}, #[])).2.2
where
  go (e : Expr) : StateM (Std.HashSet Expr × Array Expr) Unit := do
    if (← get).1.contains e then return
    modify fun (seen, found) => (seen.insert e, found)
    match e with
    | .app .. =>
      let args := e.getAppArgs
      let mut type := (e.getAppFn.constName?.bind (saidBy? env)).elim (.bvar 0) (·.type)
      for a in args do
        if let .forallE _ _ b i := type then
          type := b
          if i.isInstImplicit then modify fun (seen, found) => (seen, if found.contains a then found else found.push a)
        go a
      go e.getAppFn
    | .lam _ t b _ | .forallE _ t b _ => go t; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ e | .proj _ _ e => go e
    | _ => pure ()

/-- What Lean finds for `type` without these instances. -/
private def foundWithout? (names : Array Name) (vars : Array FVarId) (type : Expr) : MetaM (Option Expr) := do
  let cache := (← getThe Meta.State).cache
  -- While Lean checks a proof on the side, only this can change what is known of instances.
  try withoutModifyingEnv do
    setEnv <| instanceExtension.modifyState (← getEnv) fun s => { s with erased := names.foldl (·.insert ·) s.erased }
    modifyThe Meta.State ({ · with cache := {} })
    withTheReader Meta.Context (fun c => { c with localInstances := c.localInstances.filter fun i => !vars.contains i.fvar.fvarId! }) do
      let .some found ← trySynthInstance type | return none
      return some (← instantiateMVars found)
  finally
    modifyThe Meta.State ({ · with cache })

/-- The name of an instance that a reader does not expect. -/
private def unexpected? (inst : Expr) : MetaM (Option String) := do
  let env ← getEnv
  let names := inst.getUsedConstants.filter (!isOfLibrary env ·)
  let vars := (collectFVars {} inst).fvarIds
  let localVars := (← getLocalInstances).filterMap fun i => if vars.contains i.fvar.fvarId! then some i.fvar.fvarId! else none
  if names.isEmpty && localVars.isEmpty && !isWrittenOut env inst && !inst.getAppFn.isFVar then return none
  let type ← instantiateMVars (← inferType inst)
  -- There is only one way to decide a claim, and one proof of it.
  let some cls ← isClass? type | return none
  if cls == ``Decidable || (← isProp type) then return none
  let isSame ← try
      match ← foundWithout? names localVars type with
      | some other => withNewMCtxDepth <| withReducibleAndInstances <| isDefEq inst other
      -- `a ^ (-1 : ℤ)` in a group is about the group. Only what is among the usual numbers as a whole is known to everybody.
      | none =>
        let kinds := type.getAppArgs.filter (!isNumber ·)
        pure (kinds.isEmpty || !kinds.all isUsualNumbers)
    catch _ => pure false
  if isSame then return none
  let name? ← match names.find? (isInstanceCore env ·) <|> names[0]? with
    | some (.str _ s) => pure (some s)
    | _ => (localVars[0]? <|> (if inst.getAppFn.isFVar then some inst.getAppFn.fvarId! else none)).mapM fun (x : FVarId) =>
        return toString (← x.getUserName).eraseMacroScopes
  return some (name?.getD "own")
where
  /-- The numeral in `OfNat ℕ 5`. -/
  isNumber (e : Expr) : Bool := e.isRawNatLit || e.isAppOf ``OfNat.ofNat

/-- The instances in `e` that a reader does not expect, with a name for each. One that depends on a variable that is bound
in `e` cannot be compared, so it counts as one. -/
def unexpectedInstances (e : Expr) : MetaM (Array (Expr × String)) := do
  let env ← getEnv
  (instancesIn env e).filterMapM fun inst => do
    if inst.hasLooseBVars then
      let some c := inst.getUsedConstants.find? (!isOfLibrary env ·) | return none
      return some (inst, match c with | .str _ s => s | _ => "own")
    return (← unexpected? inst).map (inst, ·)

/-- The name of the instance of this operation, if it is one of those. -/
def unexpectedIn? (unexpected : Array (Expr × String)) (e : Expr) : Option String :=
  if unexpected.isEmpty then none else e.getAppArgs.findSome? fun a => (unexpected.find? (·.1 == a)).map (·.2)

end Distill.Core
