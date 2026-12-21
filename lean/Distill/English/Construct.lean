import Lean
import Distill.English.PropElab
import Distill.English.Automation

/-!
# Distill English Construct Registry

Extensible `KeyedDeclsAttribute`-based dispatch for English proof constructs:
- `@[distill_clause <syntaxKind>]` registers a `ClauseElab` handler for a single proof clause.
- `@[distill_indented_section <syntaxKind>]` registers an `IndentedBlockElab` handler for a
  header sentence followed by an indented block of child steps (e.g. `We show that P.` or
  case-split branches).

New constructs can live in their own modules without editing `Distill.English.Tactics`.
-/

namespace Distill.English

open Lean Elab Tactic

/-- Elaborator for a single English proof clause, given the clause syntax and any prefix reason. -/
abbrev ClauseElab := Syntax → ResolvedReason → TacticM Unit

/-- Elaborator for an indented English proof section, given the header sentence syntax and
the array of indented child tactic syntax nodes. -/
abbrev IndentedBlockElab := Syntax → Array Syntax → TacticM Unit

/-- Register an elaborator for a `distill_clause` syntax kind. -/
unsafe def mkDistillClauseAttr : IO (KeyedDeclsAttribute ClauseElab) :=
  KeyedDeclsAttribute.init {
    builtinName := .anonymous
    name := `distill_clause
    descr := "Distill English proof clause elaborator"
    valueTypeName := ``Distill.English.ClauseElab
    evalKey := fun _ stx => do
      let id ← Attribute.Builtin.getIdent stx
      realizeGlobalConstNoOverload id
  }

@[implemented_by mkDistillClauseAttr]
opaque mkDistillClauseAttrSafe : IO (KeyedDeclsAttribute ClauseElab)

initialize distillClauseAttr : KeyedDeclsAttribute ClauseElab ← mkDistillClauseAttrSafe

/-- Register an elaborator for an indented section header `distill_clause` syntax kind. -/
unsafe def mkDistillIndentedSectionAttr : IO (KeyedDeclsAttribute IndentedBlockElab) :=
  KeyedDeclsAttribute.init {
    builtinName := .anonymous
    name := `distill_indented_section
    descr := "Distill English indented section elaborator"
    valueTypeName := ``Distill.English.IndentedBlockElab
    evalKey := fun _ stx => do
      let id ← Attribute.Builtin.getIdent stx
      realizeGlobalConstNoOverload id
  }

@[implemented_by mkDistillIndentedSectionAttr]
opaque mkDistillIndentedSectionAttrSafe : IO (KeyedDeclsAttribute IndentedBlockElab)

initialize distillIndentedSectionAttr : KeyedDeclsAttribute IndentedBlockElab ←
  mkDistillIndentedSectionAttrSafe

/-- Collect all candidate inner clause syntax nodes from a `dsSentence` body, preserving
`choice` alternatives so `@[distill_indented_section]` dispatch finds registered headers even
when a flat clause also parses the same prefix. -/
def extractHeaderClauses (body : Syntax) : Array Syntax :=
  let expand (s : Syntax) : Array Syntax :=
    if s.getKind == choiceKind then s.getArgs else #[s]
  let b := unwrapChoice body (some ``dsbPrefixed)
  let rawBody :=
    if b.isOfKind ``dsbPrefixed then b[1]
    else if b.isOfKind ``dsbPlain then b[0]
    else b
  (expand rawBody).foldl (init := #[]) fun acc sub =>
    let inner := if sub.isOfKind ``dscClause then sub[0] else sub
    (expand inner).foldl (init := acc) fun a c => if c.isMissing then a else a.push c

/-- Find the first registered `@[distill_indented_section]` handler matching a `dsSentence` body,
returning `(matchedClauseStx, handler)`. -/
def findIndentedSectionHandler? (env : Environment) (body : Syntax) :
    Option (Syntax × IndentedBlockElab) :=
  (extractHeaderClauses body).findSome? fun c =>
    (distillIndentedSectionAttr.getValues env c.getKind).head?.map (c, ·)

end Distill.English
