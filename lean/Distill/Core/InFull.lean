import Distill.Core.Concepts

/-!
# A definition in full

Mathlib's `Field` extends `CommRing` and `DivisionRing`, and behind them are twenty other classes, with fields such as `nsmul` and
`ratCast` that are only for Lean. What a professor writes is "A field is a set `K` with binary operations + and * …" and nine laws.

That is another definition, so somebody has to prove that it is about the same things. `InFull` says what has to be proved. For a set with
the operations that the text gives, the laws hold exactly if there is a structure of the library's kind with these operations. And there
is only one: if there were two, the library's kind would have something that the text does not mention.

`distill_in_full field_in_full` checks that the theorem says this, and from then on a reader who asks what a field is sees the text.
-/

namespace Distill

/-- `text` is what a definition in English says of a set with some operations. `has c` says that the structure `c` has these operations. -/
structure InFull {C : Type u} (text : Prop) (has : C → Prop) : Prop where
  /-- The text describes the sets that have such a structure. -/
  describes : text ↔ ∃ c, has c
  /-- The structure has nothing that the text does not say. -/
  determines : ∀ c d, has c → has d → c = d

namespace Core

open Lean Meta Elab Command

/-- What the author wrote as the definition of something, for each definition that is written as in a textbook. -/
initialize writtenDefinitionExt : SimplePersistentEnvExtension (Name × RichText) (NameMap RichText) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, t) => m.insert n t
    addImportedFn := fun all => all.foldl (init := {}) fun m entries => entries.foldl (init := m) fun m (n, t) => m.insert n t }

/-- `Field` with the definition that describes it and the theorem that says so -/
structure DescribedInFull where
  kind : Name
  definition : Name
  proof : Name
  deriving Inhabited

initialize inFullExt : SimplePersistentEnvExtension DescribedInFull (NameMap DescribedInFull) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m d => m.insert d.kind d
    addImportedFn := fun all => all.foldl (init := {}) fun m entries => entries.foldl (init := m) fun m d => m.insert d.kind d }

private partial def conjuncts (e : Expr) : List Expr := match e.consumeMData.and? with
  | some (a, b) => conjuncts a ++ conjuncts b
  | none => [e.consumeMData]

/-- What the theorem `name` describes, and with which definition. It has to be about any set and its operations, with no other
assumption, and every operation has to be compared. -/
def readInFull (name : Name) : MetaM DescribedInFull := do
  let env ← getEnv
  let info ← getConstInfo name
  if let some other := (← collectAxioms name).find? fun a => ![``propext, ``Classical.choice, ``Quot.sound].contains a then
    throwError if other == ``sorryAx then m!"'{name}' is not proved" else m!"'{name}' needs '{other}', which nobody has proved"
  forallTelescope info.type fun xs body => do
    let (``Distill.InFull, #[C, text, has]) := body.getAppFnArgs | throwError "'{name}' has to say 'InFull (…) (…)'"
    let some set := xs[0]? | throwError "'{name}' has to be about any set"
    unless (← inferType set).isSort do throwError "'{name}' has to begin with the set that it is about"
    unless (← inferType set) matches .sort (.succ (.param _)) | .sort (.param _) do
      throwError "'{name}' has to be about a set in any universe, as in 'Type u'"
    let operations := xs.extract 1 xs.size
    for x in operations do
      unless (← x.fvarId!.getBinderInfo).isInstImplicit && (← inferType x).getAppArgs == #[set] do
        throwError "'{← ppExpr x} : {← ppExpr (← inferType x)}' is no operation of the set, so the definition is only described in a special case"
    let .const definition _ := text.getAppFn | throwError "'{name}' has to be about a definition in English"
    unless (writtenDefinitionExt.getState env).contains definition do throwError "'{definition}' is not a definition in English"
    unless text.getAppArgs == xs do throwError "'{definition}' has to be about the same set with all of the operations"
    let .const kind _ := C.getAppFn | throwError "'{← ppExpr C}' is no kind of structure"
    unless C.getAppArgs == #[set] do throwError "'{kind}' has to be about the same set"
    let .lam _ _ claims _ := has.eta | throwError "say which operations a structure has: 'fun c => c.toAdd = _ ∧ …'"
    withLocalDeclD `c C fun c => do
      let mut left := operations.toList
      for claim in conjuncts (claims.instantiate1 c) do
        let some (_, a, b) := claim.eq? | throwError "'{← ppExpr claim}' does not say what an operation is"
        unless left.contains b && a.containsFVar c.fvarId! && !operations.any (fun x => a.containsFVar x.fvarId!) do
          throwError "'{← ppExpr claim}' has to say that the structure has one of the operations that are given"
        -- The operation has to be the one that everybody uses for this structure.
        let usual ← withTheReader Meta.Context ({ · with localInstances := #[{ className := kind, fvar := c }] }) do
          synthInstance (← inferType b)
        unless ← isDefEq a usual do throwError "'{← ppExpr a}' is not what is written with a symbol in '{kind}'"
        left := left.erase b
      unless left.isEmpty do throwError "nothing is said of {← left.mapM fun x => do ppExpr (← inferType x)}"
      return { kind, definition, proof := name }

/-- `distill_in_full field_in_full`: the theorem says that a definition in English describes a kind of structure in full. -/
elab (name := inFullCmd) "distill_in_full " theorems:ident+ : command => do
  for t in theorems do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo t
    let found ← withRef t <| liftTermElabM (readInFull name)
    modifyEnv (inFullExt.addEntry · found)

/-- What the author wrote as the definition of `name`, or what is proved to be the same. -/
def writtenDefinition? (env : Environment) (name : Name) : Option RichText :=
  let texts := writtenDefinitionExt.getState env
  texts.find? name <|> do
    let found ← (inFullExt.getState env).find? name
    let text ← texts.find? found.definition
    -- It is the definition of this one, too.
    let words (n : Name) := (findByDecl? env n).map (·.phrase)
    let (own, other) := (← words name, ← words found.definition)
    let first ← text[0]?
    let .text s := first | some text
    let rest ← ["A ", "An "].findSome? (s.dropPrefix? ·)
    let rest ← rest.toString.dropPrefix? other
    some (text.set! 0 (.text s!"{(indefiniteArticle own).capitalize} {own}{rest}"))

end Core
end Distill
