import Lean
import Distill.English.ProofState

/-!
# What each move does

- `@[distill_clause Move.claim]` marks the function that carries out a move in a proof.
- `@[distill_indented_section Move.prove]` marks the one for a move with an indented block of steps
  under it.

A sentence that is not a wording for any `Move` can be added too: give the attribute the name of its
`syntax` instead. Everything needed for that can be in a module of its own.
-/

namespace Distill.English

open Lean Elab Tactic Distill.Core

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
      realizeGlobalConstNoOverload (← Attribute.Builtin.getIdent stx)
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
      realizeGlobalConstNoOverload (← Attribute.Builtin.getIdent stx)
  }

@[implemented_by mkDistillIndentedSectionAttr]
opaque mkDistillIndentedSectionAttrSafe : IO (KeyedDeclsAttribute IndentedBlockElab)

initialize distillIndentedSectionAttr : KeyedDeclsAttribute IndentedBlockElab ←
  mkDistillIndentedSectionAttrSafe

/-- The main clause of a sentence, after words such as "Similarly," and before "so ...". -/
def mainClause (body : Syntax) : Syntax :=
  let b := unwrapChoice body (some ``dsbPrefixed)
  if b.isOfKind ``dsbIfThen then b[5] else if b.isOfKind ``dsbPrefixed then b[1] else if b.isOfKind ``dsbPlain then b[0] else b

/-- Collect all candidate inner clause syntax nodes from a `dsSentence` body, preserving
`choice` alternatives so `@[distill_indented_section]` dispatch finds registered headers even
when a flat clause also parses the same prefix. -/
def extractHeaderClauses (body : Syntax) : Array Syntax :=
  let expand (s : Syntax) : Array Syntax :=
    if s.getKind == choiceKind then s.getArgs else #[s]
  (expand (mainClause body)).foldl (init := #[]) fun acc sub =>
    let inner := if sub.isOfKind ``dscClause then sub[0] else sub
    (expand inner).foldl (init := acc) fun a c => if c.isMissing then a else a.push c

/-- What a clause is registered under: its move, or else its own syntax kind. -/
def clauseKey (env : Environment) (clause : Syntax) : Name :=
  (moveOfKind? env clause.getKind).getD clause.getKind

/-- Find the first registered `@[distill_indented_section]` handler matching a `dsSentence` body,
returning the clause with the name that the handler is registered under. -/
def findIndentedSectionHandler? (env : Environment) (body : Syntax) :
    Option (Name × IndentedBlockElab) :=
  (extractHeaderClauses body).findSome? fun c =>
    let key := clauseKey env c
    (distillIndentedSectionAttr.getValues env key).head?.map (key, ·)

/-- The move that a header sentence makes, if `select` accepts it. -/
def readHeader? (env : Environment) (header : Syntax)
    (select : Move Syntax SaidReason → Option α) : Option α :=
  (extractHeaderClauses header[0]).findSome? fun c => (readMove? env c).bind select

/-- The clause inside a clause that was only written after a "so" or an "and", and the best of
several ways to read it: what an extension reads, or else the first. -/
partial def clauseOf (env : Environment) (c : Syntax) : Syntax :=
  if c.isOfKind ``dscClause then clauseOf env c[0]
  else if c.isOfKind choiceKind then
    let choices := c.getArgs
    let isExtension (c : Syntax) := (moveOfKind? env c.getKind).isNone &&
      !(distillClauseAttr.getValues env c.getKind).isEmpty
    (choices.find? isExtension).getD c[0]
  else c

/-- What a clause claims, if that is what it does. -/
def claimOf? (env : Environment) (c : Syntax) : Option Syntax :=
  let c := clauseOf env c
  if c.isOfKind ``dscBareClaim then some c[1] else
  match readMove? env c with
  | some (.claim #[claim] ..) | some (.apply _ claim _) => some claim
  | _ => none

/-- Whether a sentence claims something and does nothing else: "Then P." or "P, so Q.", and not "Then P by Q.", "Since P, Q." or "Then P for some k.". So whatever
makes the same claims says all that it says. -/
def onlyClaims (env : Environment) (body : Syntax) : Bool :=
  let b := unwrapChoice body (some ``dsbPrefixed)
  let (lead, links) := if b.isOfKind ``dsbPrefixed then (b[0].getArgs, b[2].getArgs) else (#[], b[1].getArgs)
  (b.isOfKind ``dsbPrefixed || b.isOfKind ``dsbPlain) && lead.all (fun d => d.isOfKind ``ddLinked || d.isOfKind ``ddAdverb) && isClaim (mainClause body) &&
    links.all fun l => (l[0].isOfKind ``dlConseq || l[0].isOfKind ``dlAnd) && isClaim l[1]
where
  isClaim (c : Syntax) : Bool :=
    let c := clauseOf env c
    if c.isOfKind ``dscBareClaim then (c.getArgs.extract 3 6).all (·.getNumArgs == 0) else
    match readMove? env c with
    | some (.claim #[_] #[] { given? := none, notes := #[] } _ _) => true
    | _ => false

/-- Remember what `name` is, wherever the sentence `stx` has it outside a formula. Lean remembers that itself for the names
that it reads in formulas. -/
partial def noteName (stx : Syntax) (name : Name) (value : Expr) (isNew := false) : TermElabM Unit := do
  if stx.isIdent then
    if stx.getId.eraseMacroScopes == name then Term.addTermInfo' stx value (isBinder := isNew)
  else if [nullKind, choiceKind, groupKind].contains stx.getKind || (`Distill.English).isPrefixOf stx.getKind then
    for part in stx.getArgs do noteName part name value isNew

/-- Carry out one clause of a sentence. -/
def elabClause (c : Syntax) (prefixReason : ResolvedReason := .none) : TacticM Unit := do
  let env ← getEnv
  let c := clauseOf env c
  let some handler := (distillClauseAttr.getValues env (clauseKey env c)).head?
    | throwErrorAt c "unsupported Distill proof clause"
  handler c prefixReason

/-- Carry out a move. `run` gets the clause it was read from, for reporting errors. -/
def onMove (run : Syntax → Move Syntax SaidReason → ResolvedReason → TacticM Unit) : ClauseElab :=
  fun c prefixReason => do
    let some move := readMove? (← getEnv) c | throwErrorAt c "unsupported Distill proof clause"
    run c move prefixReason

end Distill.English
