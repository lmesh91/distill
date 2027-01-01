import Distill.Core.UsualInstances

/-!
# Operations of a type

`instance : Add Point := ⟨fun p q => …⟩` says what `p + q` is, and that is how it is said in English. The class and the operation
that is written are not the same thing in Lean: `p + q` is `HAdd.hAdd p q`, which `instHAdd` takes from `Add`. Lean's own instances
connect both, so there is no list of operations here.
-/

namespace Distill.Core

open Lean Meta

/-- The classes behind symbols, with the symbol and what a definition calls it -/
def symbolClasses : List (Name × String × String) := [(``Zero, "0", "an element"), (``One, "1", "an element"), (``Add, "+", "a binary operation"),
  (``Mul, "*", "a binary operation"), (``Neg, "-", "a unary operation"), (``Sub, "-", "a binary operation"), (``Div, "/", "a binary operation"),
  (``Inv, "⁻¹", "a unary operation"), (``LE, "≤", "a relation"), (``LT, "<", "a relation"), (``Dvd, "∣", "a relation")]

/-- `Mul` for `class IsRing (R : Type u) [Mul R] : Prop`. "A ring is a set R with a binary operation * such that …" is the definition of this
one, too, and not only of a class that extends `Mul R`. So whoever says that `R` is a ring says that it has a multiplication. This is only
for operations, and for a class of the file that has some: a library's `IsDomain R` needs a semiring, and "integral domain" does not say
which one that is. -/
def operationsBefore (env : Environment) (cls : Name) : Array Name := Id.run do
  let some info := definedAs? env cls | return #[]
  let isOperation (c : Name) : Bool := symbolClasses.any (·.1 == c) || !isOfLibrary env c
  let rec go : Expr → Nat → Array Name → Option (Array Name)
    | .forallE _ (.app (.const c _) (.bvar i)) rest .instImplicit, n, found =>
      if i == n && isOperation c then go rest (n + 1) (found.push c) else none
    | .forallE .., _, _ => none
    | _, _, found => some found
  match info.type with
  | .forallE _ (.sort _) rest _ => (go rest 0 #[]).getD #[]
  | _ => #[]

/-- The only field of a class that has one and is based on no other. -/
def onlyField? (env : Environment) (cls : Name) : Option Name := do
  guard (isClass env cls && isStructure env cls && (getStructureParentInfo env cls).isEmpty)
  let #[field] := getStructureFields env cls | none
  return field

/-- The class that `operation` needs of a type, such as `Add Point` for `p + q`, if no instance of it is known. -/
def classOfOperation? (operation : Expr) : MetaM (Option Expr) := do
  let env ← getEnv
  let some needed ← operation.getAppArgs.findM? fun a => return (← instantiateMVars a).getAppFn.isMVar && (← isClass? (← inferType a)).isSome
    | return none
  let type ← instantiateMVars (← inferType needed)
  for inst in ← SynthInstance.getInstances type do
    let saved ← saveState
    let (args, infos, result) ← forallMetaTelescopeReducing (← inferType inst.val)
    let premises := (args.zip infos).filterMap fun (a, i) => if i.isInstImplicit then some a else none
    if let #[premise] := premises then
      if ← isDefEq result type then
        let cls ← instantiateMVars (← inferType premise)
        if cls.getAppFn.constName?.any (onlyField? env · |>.isSome) && !cls.hasExprMVar then return some cls
    saved.restore
  let isDirect := type.getAppFn.constName?.any (onlyField? env · |>.isSome) && !type.hasExprMVar
  return if isDirect then some type else none

/-- The numeral `n` of a type for which nobody has said what that is. -/
def numberWithoutInstance (type : Expr) (n : Nat) : MetaM Expr := do
  let level ← getDecLevel type
  let number := mkRawNatLit n
  return mkApp3 (.const ``OfNat.ofNat [level]) type number (← mkFreshExprMVar (mkApp2 (.const ``OfNat [level]) type number))

/-- `p + q` for the instance `inst` of `Add Point` and `p`, `q`, and `0` for one of `Zero Point`. -/
def operationOf? (cls inst : Expr) (xs : Array Expr) : MetaM (Option Expr) := do
  let some (.str .anonymous name) := cls.getAppFn.constName? | return none
  let some type := cls.getAppArgs[0]? | return none
  let some (.str _ field) := onlyField? (← getEnv) (.mkSimple name) | return none
  -- `+` takes two objects, and `0` none.
  let field' := mkApp2 (← mkConstWithFreshMVarLevels (.mkSimple name ++ .mkSimple field)) type inst
  unless (← forallTelescopeReducing (← inferType field') fun ys _ => return ys.size) == xs.size do return none
  if xs.isEmpty then
    let some n := [("Zero", 0), ("One", 1)].lookup name | return none
    return ← withLocalDecl `i .instImplicit cls fun i => do
      return some ((← mkNumeral type n).replaceFVar i inst)
  -- `HAdd.hAdd` is what is written for `Add.add`.
  let written := Name.mkSimple ("H" ++ name) ++ Name.mkSimple ("h" ++ field.capitalize)
  if (← getEnv).contains written then
    return ← withLocalDecl `i .instImplicit cls fun i => do return some ((← mkAppM written xs).replaceFVar i inst)
  return some (mkAppN field' xs)

end Distill.Core
