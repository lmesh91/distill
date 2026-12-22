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

private def SymbolTable.intern (table : SymbolTable) (key : String) (atom : MetaM AtomInfo) :
    MetaM (Nat × SymbolTable) := do
  if let some i := table.index[key]? then return (i, table)
  let atoms := table.atoms.push (← atom)
  return (atoms.size - 1, { table with atoms, index := table.index.insert key (atoms.size - 1) })

/-- The definition that overloaded notation stands for at this type, when it is a named one. -/
private def resolveOverload (e : Expr) (head : Name) : MetaM Name := do
  let unfolded ← try withTransparency .instances (whnf e) catch _ => pure e
  match unfolded.getAppFn with
  | .const c _ =>
    if c != head && (findByDecl? (← getEnv) c).isSome then return c else return head
  | _ => return head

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

/-- The displayed symbols and variables of `e`, each with an index into the returned table. -/
def collectSymbols (e : Expr) (table : SymbolTable) : MetaM (Array SymbolRef × SymbolTable) := do
  let notations := collectAllNotations (← getEnv)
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
      if sub.isAppOfArity ``Not 1 && sub.appArg!.isAppOfArity ``Membership.mem 5 then
        let target ← resolveOverload sub.appArg! ``Membership.mem
        add "∉" (toString target) (constAtom target)
      let some entry := findNotationForConst notations head | return
      if entry.symbol.isEmpty then return
      let target ← resolveOverload sub head
      add entry.symbol (toString target) (constAtom target)
  state.get

end Distill.Informalize
