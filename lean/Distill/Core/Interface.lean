import Lean.Elab.Command
import Distill.Core.Meaning

/-!
# Everything that others can use of a declaration

Two declarations with the same meaning can still be different for the rest of a file: `aa 1 2 3` is about other numbers
after two arguments have changed places, `{}` is another structure with other default values, and `aa (n := 3)` needs the
name `n`. A text may only take the place of a declaration if it leaves all of that as it is.

`compareInterfaces` compares it for two environments. What can be compared as one value is in `Interface`, whose fields are
compared all together, so that nothing that is added to it can be forgotten.
-/

namespace Distill.Core

open Lean Meta Elab Command

/-- What can be before the keyword of a declaration, as it is written. -/
structure WrittenModifiers where
  doc? : Option String := none
  attributes : Array String := #[]
  /-- `protected`, `private` or `noncomputable` -/
  keywords : Array String := #[]
  deriving Inhabited, Repr, BEq, FromJson, ToJson

/-- The lines before a declaration, and the words before its keyword. `more` are other attributes. -/
def WrittenModifiers.show (m : WrittenModifiers) (more : Array String := #[]) : String :=
  let attributes := more ++ m.attributes
  (m.doc?.elim "" (· ++ "\n")) ++ (if attributes.isEmpty then "" else s!"@[{", ".intercalate attributes.toList}]\n") ++
    String.join (m.keywords.toList.map (· ++ " "))

private def withoutSpace (s : String) : String := String.ofList (s.toList.filter (!·.isWhitespace))

/-- Whether these are the same, except for attributes of Distill and for spaces. Lean compares the documentation. -/
def WrittenModifiers.isSame (m n : WrittenModifiers) : Bool :=
  let sorted (words : Array String) := (words.map withoutSpace).qsort (· < ·)
  let others (m : WrittenModifiers) := sorted (m.attributes.filter (!·.startsWith "distill_"))
  others m == others n && sorted m.keywords == sorted n.keywords && m.doc?.map withoutSpace == n.doc?.map withoutSpace

/-- Whether the `declModifiers` of a declaration are these. -/
def WrittenModifiers.areIn (m : WrittenModifiers) (stx : Syntax) : Bool :=
  let text (s : Syntax) := ((s.unsetTrailing.reprint).getD "").trimAscii.toString
  let doc := text stx[0]
  m.isSame { doc? := if doc.isEmpty then none else some doc, attributes := stx[1][0][1].getSepArgs.map text
             keywords := ((stx.getArgs.extract 2 stx.getNumArgs).map text).filter (!·.isEmpty) }

/-- Whether whoever names an argument of `type` can also name it in `other`. A name that cannot be written does not count. -/
def keepsNames : Expr → Expr → Bool
  | .forallE x _ b _, .forallE y _ c _ => (x == y || x.hasMacroScopes || x.isAnonymous || x.isInaccessibleUserName) && keepsNames b c
  | .mdata _ e, e' | e, .mdata _ e' => keepsNames e e'
  | .forallE .., _ | _, .forallE .. => false
  | _, _ => true

/-- Whether the arguments of both types have the same default values, also those of functions among the arguments. `isDefEq`
does not look at these, and neither does any other comparison that takes types up to what they unfold to. -/
partial def haveSameDefaults (a b : Expr) : MetaM Bool := do
  let (a, b) := (a.consumeMData, b.consumeMData)
  let has (e : Expr) := (e.find? fun e => e.isConstOf ``optParam || e.isConstOf ``autoParam).isSome
  if !has a && !has b then return true
  if a.isOptParam != b.isOptParam || a.isAutoParam != b.isAutoParam then return false
  if a.isOptParam || a.isAutoParam then
    return (← withReducibleAndInstances (isDefEq a.appArg! b.appArg!)) && (← haveSameDefaults a.appFn!.appArg! b.appFn!.appArg!)
  match a, b with
  | .forallE x t p i, .forallE _ s q _ =>
    if !(← haveSameDefaults t s) then return false
    withLocalDecl x i t fun x => haveSameDefaults (p.instantiate1 x) (q.instantiate1 x)
  -- Defaults anywhere else are not compared in a clever way.
  | _, _ => return a == b

/-- What others can use of a constant, except for its value and the names of its arguments. -/
private structure Interface where
  kind : String
  universes : Nat
  arguments : List BinderInfo
  isProtected : Bool
  isUnsafe : Bool
  isPartial : Bool
  isNoncomputable : Bool
  unfolds : ReducibilityStatus
  isInstance : Bool
  isClass : Bool
  documentation : Option String
  /-- The constructors of an inductive type, in their order. -/
  constructors : List Name
  /-- How many of its arguments are the same everywhere in it. -/
  parameters : Nat
  /-- The fields of a structure, in their order, and how each is given. -/
  fields : List (Name × Option Name × BinderInfo)
  parents : List Name
  deriving BEq

deriving instance BEq for ReducibilityStatus

private def interfaceOf (env : Environment) (name : Name) (info : ConstantInfo) : IO Interface := do
  let ind? := match info with | .inductInfo i => some i | _ => none
  let isStruct := isStructure env name
  return {
    kind := match info with
      | .thmInfo _ => "theorem" | .axiomInfo _ => "axiom" | .defnInfo _ => "definition" | .opaqueInfo _ => "opaque"
      | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor" | .quotInfo _ => "quotient"
    universes := info.levelParams.length
    arguments := visibilities info.type
    isProtected := Lean.isProtected env name
    isUnsafe := info.isUnsafe
    isPartial := info.isPartial
    isNoncomputable := Lean.isNoncomputable env name
    unfolds := getReducibilityStatusCore env name
    isInstance := Meta.isInstanceCore env name
    isClass := Lean.isClass env name
    documentation := ← findDocString? env name
    constructors := (ind?.map (·.ctors)).getD []
    parameters := (ind?.map (·.numParams)).getD 0
    fields := if !isStruct then [] else (getStructureFields env name).toList.filterMap fun f =>
      (getFieldInfo? env name f).map fun i => (f, i.subobject?, i.binderInfo)
    parents := if !isStruct then [] else (getStructureParentInfo env name).toList.map (·.structName) }

/-- The constants that `name` consists of: itself, its constructors and its fields with their default values. -/
private def partsOf (env : Environment) (name : Name) : List Name :=
  let constructors := match env.find? name with | some (.inductInfo i) => i.ctors | _ => []
  let fields := if !isStructure env name then [] else (getStructureFieldsFlattened env name).toList.flatMap fun f =>
    ((getFieldInfo? env name f).map (·.projFn)).toList ++ (getEffectiveDefaultFnForField? env name f).toList
  name :: constructors ++ fields

/-- Whether everything that `info` mentions, except for `parts`, which are compared themselves, is the same in both environments.
The names are not enough: the file can define them in another way, and `it.go`, which is defined inside of `it`, has the same
name whatever it is. -/
private def sameSurroundings (env env' : Environment) (parts : List Name) (info : ConstantInfo) : Bool :=
  (info.type.getUsedConstants ++ (info.value?.map (·.getUsedConstants)).getD #[]).all fun c =>
    parts.contains c || match env.find? c, env'.find? c with
      | some i, some i' => (meaningOf? env c i.type).isSome && meaningOf? env c i.type == meaningOf? env' c i'.type
      | _, _ => false

/-- How much of a declaration another one is. -/
inductive Likeness where
  /-- Another declaration. -/
  | other
  /-- It says the same, and is used in another way. -/
  | sameMeaning
  /-- Nobody can tell. -/
  | sameUse
  deriving BEq, Inhabited, Repr

/-- Compare `name` in `env'` with what it is in `env`, which is the environment of this command. -/
def compareInterfaces (env env' : Environment) (name : Name) : CommandElabM Likeness := do
  let parts := partsOf env name
  if parts != partsOf env' name then return .other
  unless ← parts.allM (meansTheSame parts) do return .other
  let isSame ← parts.allM fun c => do
    let (some info, some info') := (env.find? c, env'.find? c) | return false
    let type' := info'.type.instantiateLevelParams info'.levelParams (info.levelParams.map mkLevelParam)
    return (← interfaceOf env c info) == (← interfaceOf env' c info') && keepsNames info.type info'.type &&
      (← liftTermElabM (haveSameDefaults info.type type'))
  return if isSame then .sameUse else .sameMeaning
where
  meansTheSame (parts : List Name) (c : Name) : CommandElabM Bool := do
    let (some info, some info') := (env.find? c, env'.find? c) | return false
    let some meaning := meaningOf? env c info.type | return false
    if meaningOf? env' c info'.type == some meaning then return true
    -- Lean can find the same instance in another way.
    let (.defnInfo d, .defnInfo d') := (info, info') | return false
    if !(sameSurroundings env env' parts info' && sameSurroundings env' env parts info) then return false
    liftTermElabM do
      let rename (e : Expr) := e.instantiateLevelParams d'.levelParams (d.levelParams.map mkLevelParam)
      withReducibleAndInstances <| isDefEq d.type (rename d'.type) <&&> isDefEq d.value (rename d'.value)

end Distill.Core
