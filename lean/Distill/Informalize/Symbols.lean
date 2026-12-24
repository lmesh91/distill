import Lean
import Distill.Core.Document
import Distill.Core.Registry
import Distill.Informalize.Render

/-!
# Distill.Informalize.Symbols

Finds what each symbol and variable displayed in a formula refers to, so the editor can explain
it on hover. Overloaded notation is resolved through its instance: `⊆` between sets means
`Distill.Set.Subset`, not the `HasSubset` typeclass.
-/

namespace Distill.Informalize

open Lean Meta Distill.Core

/-- Meanings collected so far for one document, shared by every formula that uses them. -/
structure SymbolTable where
  atoms : Array AtomInfo := #[]
  index : Std.HashMap String Nat := {}
  /-- Printed types of variables, which appear in one formula after another. Only for one command,
  since another command can reuse an `FVarId`. -/
  types : Std.HashMap FVarId String := {}

/-- The number of the explanation called `key`, which is made if the table does not have it. -/
def SymbolTable.intern (table : SymbolTable) (key : String) (atom : MetaM AtomInfo) :
    MetaM (Nat × SymbolTable) := do
  if let some i := table.index[key]? then return (i, table)
  let atoms := table.atoms.push (← atom)
  return (atoms.size - 1, { table with atoms, index := table.index.insert key (atoms.size - 1) })

/-- The definition that overloaded notation stands for in `e`, or `head` if it has no name. -/
private def meaningOf (e : Expr) (head : Name) : MetaM Name :=
  return ((← resolveOverload? e).map (·.declName)).getD head

/-- Plain names for notation from Lean's core library, which has no Distill concept name. -/
private def coreTitles : List (Name × String) := [
  (``Membership.mem, "belongs to"), (``And, "and"), (``Or, "or"), (``Not, "not"),
  (``Iff, "if and only if"), (``Exists, "there exists"), (``Ne, "is not equal to"),
  (``LE.le, "is at most"), (``GE.ge, "is at least"), (``Prod, "product"),
  (``Function.comp, "composition")]

private def constAtom (declName : Name) : MetaM AtomInfo := do
  if let some entry := findByDecl? (← getEnv) declName then
    return ← constHoverInfo .definition entry.phrase declName
  let title? := coreTitles.lookup declName
  let atom ← constHoverInfo .definition (title?.getD (toString declName)) declName
    (withSignature := title?.isNone)
  -- Core signatures are typeclass plumbing, and core docstrings go on to naming conventions and
  -- proof advice; the first paragraph is the part that explains the symbol.
  return { atom with
    leanSignature? := none
    summary? := atom.summary?.bind fun s => (s.splitOn "\n\n").head? }

private def variableAtom (decl : LocalDecl) (name type : String) (isProof : Bool) : AtomInfo :=
  { kind := if isProof then .hypothesis else .variable
    title := name
    leanSignature? := some s!"{name} : {type}"
    summary? := if decl.isLet then some "Local definition" else none }

/-- Explain `∀` and `→`, which are part of Lean's logic rather than named definitions. -/
private def arrowAtom (dom body : Expr) : MetaM (String × AtomInfo) := do
  let (symbol, title, summary) ←
    if body.hasLooseBVars then
      pure ("∀", "for every", "`∀ x, P x` says that `P x` holds for every `x`.")
    else if ← isProp dom then
      pure ("→", "implies", "`P → Q` says that if `P` holds then `Q` holds.")
    else pure ("→", "function type", "`A → B` is the type of functions from `A` to `B`.")
  return (symbol, { kind := .definition, title, summary? := some summary })

/-- What a difference or a quotient of whole numbers is, by its key in the formula. -/
private def operationAtom (key : String) (e : Expr) : MetaM (Option AtomInfo) := do
  let some (title, summary, name) := (match key with
    | "minusNat" => some ("subtraction of natural numbers",
        "Natural numbers are never negative, so `a - b` is 0 if `b` is larger than `a`: `2 - 5 = 0`.", ``Nat.sub)
    | "minusInt" => some ("subtraction of integers", "The result can be negative: `2 - 5 = -3`.", ``Int.sub)
    | "overNat" => some ("quotient of natural numbers",
        "The result is a natural number, so it is rounded down: `7 / 2 = 3`. Dividing by 0 gives 0.", ``Nat.div)
    | "overInt" => some ("quotient of integers",
        "The result is an integer. It is rounded so that the remainder is never negative: `-7 / 2 = -4` and `7 / -2 = -3`. \
          Dividing by 0 gives 0.", ``Int.ediv)
    | _ => none) | return none
  let type ← ppExprClean (← inferType e)
  -- Without a name that can be looked up: what Lean's library says about it is for whoever changes that library.
  return some { kind := .definition, title, summary? := some summary, leanSignature? := s!"{name} : {type} → {type} → {type}" }

/-- What a conversion does, by its key in the formula. -/
private def conversionAtom (e : Expr) : MetaM (Option AtomInfo) := do
  let some (_, a) ← conversion? e | return none
  let some name := e.consumeMData.getAppFn.constName? | return none
  let (source, target) := (← ppExprClean (← inferType a), ← ppExprClean (← inferType e))
  return some { kind := .definition, title := s!"from {source} to {target}", leanSignature? := s!"{name} : {source} → {target}"
                summary? := some s!"This is computed in `{source}`, and the result is then taken as an element of `{target}`." }

/-- The displayed symbols and variables of `e`, each with an index into the returned table. -/
def collectSymbols (e : Expr) (table : SymbolTable) : MetaM (Array SymbolRef × SymbolTable) := do
  let state ← IO.mkRef (#[], table)
  let add (symbol key : String) (atom : MetaM AtomInfo) : MetaM Unit := do
    let (refs, table) ← state.get
    if refs.any fun (r : SymbolRef) => r.symbol == symbol then return
    let (i, table) ← table.intern key atom
    state.set (refs.push { symbol, atom := i }, table)
  Meta.forEachExpr (← instantiateMVars e) fun sub => do
    match sub with
    | .fvar id =>
      let decl ← id.getDecl
      let name := decl.userName
      if name.hasMacroScopes || decl.binderInfo.isInstImplicit then return
      let type ← match (← state.get).2.types[id]? with
        | some type => pure type
        | none => do
          let type ← ppExprClean decl.type
          state.modify fun (refs, table) => (refs, { table with types := table.types.insert id type })
          pure type
      add (toString name) s!"var {name} : {type}" do
        return variableAtom decl (toString name) type (← isProp decl.type)
    | .forallE _ dom body _ =>
      let (symbol, atom) ← arrowAtom dom body
      add symbol atom.title (pure atom)
    | _ =>
      let .const head _ := sub.getAppFn | return
      -- These are at a place in the formula, and not everywhere where the symbol is.
      if let some key := operationKey? sub then
        if let some atom ← operationAtom key sub then add s!"says:{key}" s!"says:{key}" (pure atom)
      if let some key ← conversionKey? sub then
        if let some atom ← conversionAtom sub then add s!"says:{key}" s!"says:{key}" (pure atom)
      if sub.isAppOfArity ``Not 1 && sub.appArg!.isAppOfArity ``Membership.mem 5 then
        let target ← meaningOf sub.appArg! ``Membership.mem
        add "∉" (toString target) (constAtom target)
      let some entry ← findNotation? sub | return
      if entry.symbol.isEmpty then return
      let target ← meaningOf sub head
      add entry.symbol (toString target) (constAtom target)
  state.get

end Distill.Informalize
