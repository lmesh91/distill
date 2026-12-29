import Distill.Core.Phrase

/-! # What the reader sees when hovering a definition or theorem -/

namespace Distill.Core

open Lean Meta

/-- The line where a constant is declared, in its own file. -/
def sourceLineOf? (env : Environment) (declName : Name) : Option Nat :=
  (declRangeExt.find? (asyncMode := .local) env declName).map (·.range.pos.line)

/-- What the signs of Lean's core library are called, and what they say. Its own docstrings are for people who write Lean. -/
private def plainWords : List (Name × String × String) := [
  (``Membership.mem, "belongs to",
    "`x ∈ A` says that `x` is an element of `A`. A set is given by what is true of its elements: `x ∈ {n | P n}` says `P x`."),
  (`NotMem, "does not belong to", "`x ∉ A` says that `x` is not an element of `A`."),
  (``And, "and", "`P ∧ Q` says that both `P` and `Q` hold."),
  (``Or, "or", "`P ∨ Q` says that at least one of `P` and `Q` holds. Both can hold."),
  (``Not, "not", "`¬P` says that `P` is false: from `P` follows a contradiction."),
  (``Iff, "if and only if", "`P ↔ Q` says that `P` implies `Q` and `Q` implies `P`."),
  (``Exists, "there exists", "`∃ x, P x` says that `P x` holds for at least one `x`."),
  (``Eq, "is equal to", "`a = b` says that `a` and `b` are the same."),
  (``Ne, "is not equal to", "`a ≠ b` says that `a = b` is false."),
  (``LT.lt, "is less than", "`a < b` says that `a` is less than `b`."),
  (``GT.gt, "is greater than", "`a > b` says the same as `b < a`."),
  (``LE.le, "is at most", "`a ≤ b` says that `a` is less than or equal to `b`."),
  (``GE.ge, "is at least", "`a ≥ b` says the same as `b ≤ a`."),
  (``Dvd.dvd, "divides", "`a ∣ b` says that `b` is a multiple of `a`: there is a `k` with `b = a * k`."),
  (``Prod, "product", "`A × B` is made of the pairs `(a, b)` of an element of `A` and an element of `B`."),
  (``Function.comp, "composition", "`g ∘ f` first applies `f` and then `g`: `(g ∘ f)(x) = g(f(x))`.")]

/-- What a sign says that means something else for each kind of object, if these are no numbers: only whoever defined it knows. -/
def signOf (symbol type : String) : AtomInfo :=
  { kind := .definition, title := s!"{symbol} for {type}", summary? := some s!"What `{symbol}` means depends on `{type}`: whoever defined that has said it." }

/-- What a sign of Lean's core library is called. -/
def plainTitle? (declName : Name) : Option String := (plainWords.lookup declName).map (·.1)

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
  if let some (_, says) := plainWords.lookup declName then
    return { kind, title, leanName? := some (toString declName), summary? := some says, module?, doc? := some says }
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
    | some (.inductInfo info) =>
      -- A structure is described by its fields, and what makes it has no meaning of its own.
      let ways ← if isStructure env declName then pure [] else info.ctors.mapM fun c => do
        return s!"\n  | {c.componentsRev.head!} : {← ppExprClean ((saidBy? env c).map (·.type) |>.getD says.type)}"
      sig? := some <| if ways.isEmpty then s!"{declName} : {tyStr}" else s!"inductive {declName} : {tyStr}{String.join ways}"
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
