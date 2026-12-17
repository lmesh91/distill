import Lean
import Distill.Informalizer.Render.Basic

/-!
# Dedicated Lean Syntax for Distill Concepts

Provides first-class Lean commands that unify English and Lean metadata for a declaration
into a single `ConceptSpec` object stored in a persistent environment extension
(`distillConceptExt`), avoiding `@[distill_translator]` boilerplate for common cases:

* `distill concept <Decl> where ...` — registers concept name, English definition,
  optional noun (singular/plural/article), LaTeX notation (with precedence/arity),
  bidirectional English phrases, and theorem citation.
* `distill citation <Decl> "..."` — registers how a theorem/axiom is cited in proofs.
* `distill noun <Decl> "singular" plural "plural"` — registers how elements of a type are named.

Technical or highly custom translators can continue to use `@[distill_translator]`.
Registered concepts are used automatically by both:
1. Lean→English rendering (`Render.Expr` and `resolveAtom` hover cards), and
2. English→Lean parsing and autocomplete (`Distill.Bidirectional`).

Each `distill concept` / `distill citation` / `distill noun` command is also surfaced in
the English view of a file (`Distill.Informalizer.Document`).
-/

namespace Distill.Informalizer

open Lean Elab Command Meta

/-- Unified English + Lean metadata for a mathematical concept, definition, type, or theorem. -/
structure ConceptSpec where
  /-- The Lean constant this concept describes. -/
  decl : Name
  /-- Short human-readable concept name, e.g. `"subset"`, `"intersection"`. -/
  name : String
  /-- English definition sentence (without trailing period), used in hovers and exposition. -/
  definition : String := ""
  /-- Singular noun for elements of a type, e.g. `"set"`. -/
  nounSingular? : Option String := none
  /-- Plural noun for elements of a type, e.g. `"sets"`. -/
  nounPlural? : Option String := none
  /-- Indefinite article (`"a"` or `"an"`). Inferred automatically if omitted. -/
  nounArticle? : Option String := none
  /-- LaTeX notation for this operator/constant, e.g. `"\\subseteq"`. -/
  notationTex? : Option String := none
  /-- Operator precedence (Lean scale: 50 for relations, 65–70 for set ops). -/
  notationPrec : Nat := 50
  /-- Expected total arity when rendering as binary infix (default 2 explicit trailing args). -/
  notationArity : Nat := 2
  /-- English phrases that map to this concept during English→Lean formalization. -/
  phrases : Array String := #[]
  /-- How a theorem or axiom is cited after `"by "` in proofs. -/
  citation? : Option String := none
  /-- Whether this concept is background (only named when no foreground concept applies). -/
  background : Bool := false
  deriving Inhabited, Repr, BEq, FromJson, ToJson

/-- Infers `"an"` vs `"a"` for an English noun when no explicit article is given. -/
def defaultArticle (word : String) : String :=
  match word.trimAscii.toString.toLower.toList.head? with
  | some c => if "aeiou".contains c then "an" else "a"
  | none => "a"

/-- Persistent environment extension mapping Lean constant names to their `ConceptSpec`. -/
initialize distillConceptExt : SimplePersistentEnvExtension ConceptSpec (Std.HashMap Name ConceptSpec) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m spec => m.insert spec.decl spec
    addImportedFn := fun arr =>
      arr.foldl (init := {}) fun m entries =>
        entries.foldl (init := m) fun m spec => m.insert spec.decl spec
  }

/-- Looks up the registered `ConceptSpec` for `decl`, if any. -/
def findConceptSpec? (env : Environment) (decl : Name) : Option ConceptSpec :=
  (distillConceptExt.getState env).get? decl

/-- Returns all registered `ConceptSpec`s in `env`. -/
def allConceptSpecs (env : Environment) : Array ConceptSpec :=
  (distillConceptExt.getState env).toList.map Prod.snd |>.toArray

/-- Custom InfoTree payload recorded by `distill concept` / `distill citation` / `distill noun`
commands so `Distill.inspect` can render them inline in the English view of the file. -/
structure ConceptCommandInfo where
  spec : ConceptSpec
  /-- Source syntax of the `distill ...` command. -/
  stx : Syntax
  deriving TypeName

/-- Converts a `ConceptSpec` into a `Render.Basic.Concept` if it has a name or definition. -/
def ConceptSpec.toConcept? (spec : ConceptSpec) : Option Concept :=
  if spec.name.isEmpty && spec.definition.isEmpty then none
  else some {
    name := if spec.name.isEmpty then toString spec.decl else spec.name
    definition := if spec.definition.isEmpty then .plain spec.name else .plain spec.definition
    background := spec.background
  }

/-- Converts a `ConceptSpec` into a `Render.Basic.Noun` if `nounSingular?` is set. -/
def ConceptSpec.toNoun? (spec : ConceptSpec) : Option Noun :=
  spec.nounSingular?.map fun sing =>
    let plur := spec.nounPlural?.getD (sing ++ "s")
    let art := spec.nounArticle?.getD (defaultArticle sing)
    { article := art, singular := sing, plural := plur }

/-- Converts a `ConceptSpec` into a `Render.Basic.Citation` if `citation?` is set. -/
def ConceptSpec.toCitation? (spec : ConceptSpec) : Option Citation :=
  spec.citation?.map fun c => { text := .plain c }

/-! ## Dedicated Command Syntax (using `ident` keys to avoid reserving common identifiers) -/

declare_syntax_cat distillConceptField

syntax "notation" " := " str : distillConceptField
syntax ident " := " str : distillConceptField
syntax ident " := " num : distillConceptField
syntax ident " := " "[" str,* "]" : distillConceptField
syntax ident " := " ident : distillConceptField

syntax (name := distillConceptCmd)
  "distill_concept " ident " where" ppLine withPosition(colGe distillConceptField)* : command

syntax (name := distillCitationCmd)
  "distill_citation " ident str : command

syntax (name := distillNounCmd)
  "distill_noun " ident str str : command

private def mergeConceptSpec (prev? : Option ConceptSpec) (next : ConceptSpec) : ConceptSpec :=
  match prev? with
  | none => next
  | some prev => {
      decl := next.decl
      name := if next.name.isEmpty then prev.name else next.name
      definition := if next.definition.isEmpty then prev.definition else next.definition
      nounSingular? := next.nounSingular? <|> prev.nounSingular?
      nounPlural? := next.nounPlural? <|> prev.nounPlural?
      nounArticle? := next.nounArticle? <|> prev.nounArticle?
      notationTex? := next.notationTex? <|> prev.notationTex?
      notationPrec := if next.notationTex?.isSome then next.notationPrec else prev.notationPrec
      notationArity := if next.notationTex?.isSome then next.notationArity else prev.notationArity
      phrases := if next.phrases.isEmpty then prev.phrases else next.phrases
      citation? := next.citation? <|> prev.citation?
      background := next.background || prev.background
    }

private def registerConceptSpec (stx : Syntax) (spec : ConceptSpec) : CommandElabM Unit := do
  let env ← getEnv
  let merged := mergeConceptSpec (findConceptSpec? env spec.decl) spec
  setEnv (distillConceptExt.addEntry env merged)
  pushInfoLeaf (.ofCustomInfo {
    stx
    value := Dynamic.mk ({ spec := merged, stx } : ConceptCommandInfo)
  })

@[command_elab distillConceptCmd]
def elabDistillConcept : CommandElab
  | stx@`(distill_concept $id:ident where $fields:distillConceptField*) => do
    let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let mut spec : ConceptSpec := { decl, name := toString id.getId }
    for field in fields do
      match field with
      | `(distillConceptField| notation := $s:str) =>
        spec := { spec with notationTex? := some s.getString }
      | `(distillConceptField| $k:ident := $s:str) =>
        match k.getId with
        | `name => spec := { spec with name := s.getString }
        | `definition => spec := { spec with definition := s.getString }
        | `noun => spec := { spec with nounSingular? := some s.getString }
        | `plural => spec := { spec with nounPlural? := some s.getString }
        | `article => spec := { spec with nounArticle? := some s.getString }
        | `notation => spec := { spec with notationTex? := some s.getString }
        | `citation => spec := { spec with citation? := some s.getString }
        | other => throwErrorAt k s!"unknown string field `{other}` in `distill_concept`"
      | `(distillConceptField| $k:ident := $n:num) =>
        match k.getId with
        | `prec => spec := { spec with notationPrec := n.getNat }
        | `arity => spec := { spec with notationArity := n.getNat }
        | other => throwErrorAt k s!"unknown numeric field `{other}` in `distill_concept`"
      | `(distillConceptField| $k:ident := [$ps:str,*]) =>
        match k.getId with
        | `phrases => spec := { spec with phrases := ps.getElems.map (·.getString) }
        | other => throwErrorAt k s!"unknown list field `{other}` in `distill_concept`"
      | `(distillConceptField| $k:ident := $b:ident) =>
        match k.getId with
        | `background => spec := { spec with background := b.getId == `true }
        | other => throwErrorAt k s!"unknown boolean field `{other}` in `distill_concept`"
      | _ => throwErrorAt field "unrecognized distill_concept field"
    registerConceptSpec stx spec
  | _ => throwUnsupportedSyntax

@[command_elab distillCitationCmd]
def elabDistillCitation : CommandElab
  | stx@`(distill_citation $id:ident $s:str) => do
    let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let spec : ConceptSpec := {
      decl
      name := toString id.getId
      citation? := some s.getString
    }
    registerConceptSpec stx spec
  | _ => throwUnsupportedSyntax

@[command_elab distillNounCmd]
def elabDistillNoun : CommandElab
  | stx@`(distill_noun $id:ident $sing:str $plur:str) => do
    let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let spec : ConceptSpec := {
      decl
      name := sing.getString
      nounSingular? := some sing.getString
      nounPlural? := some plur.getString
    }
    registerConceptSpec stx spec
  | _ => throwUnsupportedSyntax

end Distill.Informalizer
