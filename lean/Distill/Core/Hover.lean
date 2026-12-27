import Distill.Core.Phrase

/-! # What the reader sees when hovering a definition or theorem -/

namespace Distill.Core

open Lean Meta

/-- The line where a constant is declared, in its own file. -/
def sourceLineOf? (env : Environment) (declName : Name) : Option Nat :=
  (declRangeExt.find? (asyncMode := .local) env declName).map (·.range.pos.line)

/-- Build rich hover metadata (`AtomInfo`) for a global constant (definition, theorem, axiom,
or type), including its signature, definition body, docstring, and notations. A translation is kept when the
text above it moves, so the line of the definition is not here. `sourceLineOf?` finds it. -/
def constHoverInfo (kind : AtomKind) (title : String) (declName : Name)
    (withSignature : Bool := true) : MetaM AtomInfo := do
  let info ←
    if ((← getEnv).getModuleIdxFor? declName).isSome then
      cached (·.constants) (declName, withSignature) (build (← getEnv))
    else build (← getEnv)
  return { info with kind, title }
where build (env : Environment) : MetaM AtomInfo := do
  let module? := (env.getModuleIdxFor? declName).bind fun i =>
    env.header.moduleNames[i.toNat]?.map toString
  let doc? ← findDocString? env declName
  let mut sig? : Option String := none
  let mut summary? : Option String := doc?
  if let some says := saidBy? env declName then if withSignature then
    let tyStr ← ppExprClean says.type
    match definedAs? env declName with
    | some (.defnInfo di) =>
      let valStr ← ppExprClean di.value
      sig? := some s!"def {declName} : {tyStr} := {valStr}"
      if summary?.isNone then
        summary? := some s!"Definition: `{declName} := {valStr}`"
    | none =>
      sig? := some s!"theorem {declName} : {tyStr}"
      if summary?.isNone then
        summary? := some s!"Theorem: ${tyStr}$"
    | _ =>
      sig? := some s!"{declName} : {tyStr}"
  let nots := getNotationsForDecl env declName
  if !nots.isEmpty then
    let parts := nots.toList.map fun n =>
      if n.symbol.isEmpty then s!"LaTeX `{n.latex}`" else s!"`{n.symbol}` (LaTeX `{n.latex}`)"
    let desc := String.intercalate ", " parts
    summary? := some <|
      match summary? with
      | some b => s!"{b} · Notation: {desc}"
      | none => s!"Notation: {desc}"
  return { kind, title, leanName? := some (toString declName), summary?, leanSignature? := sig?,
           module?, doc? }

/-- A definition, called `label`. -/
def definitionPhrase (declName : Name) (label : String) : MetaM Phrase :=
  return { text := #[.atom (← constHoverInfo .definition label declName) #[.text label]], source := label }

def thmAtomKind (declName : Name) : MetaM AtomKind := do
  return match definedAs? (← getEnv) declName with | some (.axiomInfo _) => .axiom | _ => .theorem

/-- A theorem or axiom, called `label` and shown as `part`. -/
def theoremPhrase (declName : Name) (label : String) (part : TextPart := .text label) :
    MetaM Phrase := do
  let info ← constHoverInfo (← thmAtomKind declName) label declName
  return { text := #[.atom info #[part]], source := label }

end Distill.Core
