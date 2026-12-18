import Lean
import Distill.Core.Registry
import Distill.English.Syntax
import Distill.English.Tactics

/-!
# Distill English Theorem Command (`distill theorem ... proof ...`)

Elaborates English theorem declarations directly into genuine Lean `theorem` declarations:
- Resolves English type nouns (`sets` / `a set` → `Set α`) via `Distill.Core.Registry`
- Splits English assumptions (`Suppose that C ⊆ A and C ⊆ B.`) into hypotheses
- Registers the theorem's title via `@[distill_name]` (rejecting duplicate titles in the same file)
- Elaborates the `proof` body as a standard Lean `tacticSeq`, supporting pure English, pure Lean,
  or mixed English + Lean tactics seamlessly.
-/

namespace Distill.English

open Lean Meta Elab Command Distill.Core

/-- Extract variable identifier names from a `distill_var_list` node. -/
partial def extractVarList (stx : Syntax) : Array Ident :=
  if stx.isOfKind ``dvlSingle then
    #[⟨stx[0]⟩]
  else if stx.isOfKind ``dvlMore then
    #[⟨stx[0]⟩] ++ extractVarList stx[2]
  else
    #[]

/-- Convert an English title (`subset property of intersection`) into a valid Lean identifier
(`subset_property_of_intersection`). -/
def titleToDeclName (title : String) : Name :=
  let words := title.trimAscii.toString.splitOn " " |>.filter (fun w => !w.isEmpty)
  let clean := words.map fun w =>
    String.ofList (w.toLower.toList.filter fun c => c.isAlphanum || c == '_')
  let slug := String.intercalate "_" (clean.filter (fun w => !w.isEmpty))
  Name.mkSimple (if slug.isEmpty then "distill_thm" else slug)

/-- Convert a `distill_prop` syntax node into a Lean `term` syntax node (for theorem conclusions). -/
partial def stmtPropToTerm (p : Syntax) : CommandElabM (TSyntax `term) := do
  if p.isOfKind choiceKind && p.getNumArgs > 0 then
    return ← stmtPropToTerm p[0]
  if p.isOfKind ``dpIf then
    let lhs : TSyntax `term := ⟨p[1]⟩
    let rhsT ← stmtPropToTerm p[4]
    `($lhs → $rhsT)
  else if p.isOfKind ``dpForEvery then
    let xId : Ident := ⟨p[2]⟩
    let body ← stmtPropToTerm p[4]
    `(∀ $xId, $body)
  else if p.isOfKind ``dpExists then
    let xId : Ident := ⟨p[4]⟩
    let body ← stmtPropToTerm p[7]
    `(∃ $xId:ident, $body)
  else if p.isOfKind ``dpImplies then
    let lhs : TSyntax `term := ⟨p[0]⟩
    let rhsT ← stmtPropToTerm p[2]
    let op := (p[1].reprint.getD "").trimAscii.toString
    if op == "whenever" then `($rhsT → $lhs) else `($lhs → $rhsT)
  else if p.isOfKind ``dpAnd then
    let lhs : TSyntax `term := ⟨p[0]⟩
    let rhsT ← stmtPropToTerm p[3]
    `($lhs ∧ $rhsT)
  else if p.isOfKind ``dpOr then
    let lhs : TSyntax `term := ⟨p[1]⟩
    let rhsT ← stmtPropToTerm p[3]
    `($lhs ∨ $rhsT)
  else if p.isOfKind ``dpTerm then
    return ⟨p[0]⟩
  else
    throwErrorAt p "unsupported proposition in theorem statement"

/-- Build a Lean `bracketedBinder` list from `distill_stmt_line` nodes and return
`(binders, conclusionTerm)`. -/
private def lowerStatementLines (lines : Array Syntax) :
    CommandElabM (Array (TSyntax `Lean.Parser.Term.bracketedBinder) × TSyntax `term) := do
  let env ← getEnv
  let mut binders : Array (TSyntax `Lean.Parser.Term.bracketedBinder) := #[]
  let mut needsElemType := false
  let mut conclusion? : Option (TSyntax `term) := none
  let mut hypIdx : Nat := 1

  -- Helper: check whether a registered type constructor takes a leading `Type _` parameter
  let takesTypeParam (declName : Name) : Bool :=
    match env.find? declName with
    | some info =>
      match info.type with
      | .forallE _ dom _ _ => dom.isSort && !dom.isProp
      | _ => false
    | none => false

  -- First pass: check if any `Let ... be [a] <type>.` binder requires a shared element type `{α : Type _}`
  for line in lines do
    if line.isOfKind ``dsLetType then
      let noun : Ident := ⟨line[4]⟩
      let nounStr := noun.getId.toString
      if let some entry := findByPhrase? env nounStr then
        if takesTypeParam entry.declName then
          needsElemType := true

  if needsElemType then
    let alphaId := mkIdent `α
    let alphaBinder ← `(bracketedBinder| {$alphaId : Type _})
    binders := binders.push alphaBinder

  for line in lines do
    if line.isOfKind ``dsLetType then
      let vars := line[1]
      let noun : Ident := ⟨line[4]⟩
      let ids := extractVarList vars
      let nounStr := noun.getId.toString
      let some entry := findByPhrase? env nounStr
        | throwErrorAt noun "unknown mathematical object type '{nounStr}' (register with @[distill_name])"
      let tyTerm : TSyntax `term ←
        if takesTypeParam entry.declName then
          let alphaId := mkIdent `α
          `($(mkIdent entry.declName) $alphaId)
        else
          `($(mkIdent entry.declName))
      let b ← `(bracketedBinder| {$ids* : $tyTerm})
      binders := binders.push b
    else if line.isOfKind ``dsLetTyped then
      let vars := line[1]
      let ty : TSyntax `term := ⟨line[3]⟩
      let ids := extractVarList vars
      let b ← `(bracketedBinder| ($ids* : $ty))
      binders := binders.push b
    else if line.isOfKind ``dsSuppose then
      let facts := line[2]
      let items := extractFactList facts
      for item in items do
        let hId := mkIdent (Name.mkSimple s!"h{hypIdx}")
        hypIdx := hypIdx + 1
        let itemTerm : TSyntax `term := ⟨item⟩
        let b ← `(bracketedBinder| ($hId : $itemTerm))
        binders := binders.push b
    else if line.isOfKind ``dsThen then
      let prop := line[1]
      conclusion? := some (← stmtPropToTerm prop)
    else
      throwErrorAt line "unsupported statement line in `distill theorem`"

  let some concl := conclusion?
    | throwError "`distill theorem` is missing a conclusion (`Then ... .`)"
  return (binders, concl)

/-- Elaborator for `distill theorem <title> <stmt_lines> proof <tacticSeq>`. -/
@[command_elab distillTheoremCmd] def elabDistillTheorem : CommandElab := fun stx => do
  let titleWordsNode := stx[2]
  let stmtLinesNode := stx[3]
  let tacs : TSyntax `Lean.Parser.Tactic.tacticSeq := ⟨stx[5]⟩
  let parts := titleWordsNode.getArgs.map fun w => (w.reprint.getD "").trimAscii.toString
  let title := String.intercalate " " parts.toList
  let shortName := titleToDeclName title
  let ns ← getCurrNamespace
  let fullName := ns ++ shortName
  -- Condition 2: duplicate `distill_name` title in the same file is an error
  let env ← getEnv
  let key := normalizePhrase title
  if let some existing := (nameRegistryExt.getState env).byPhrase[key]? then
    throwErrorAt titleWordsNode
      "duplicate distill_name '{title}': already registered for '{existing.declName}'"
  let (binders, concl) ← lowerStatementLines stmtLinesNode.getArgs
  let declId := mkIdent shortName
  let cmd ← `(command| theorem $declId:ident $binders* : $concl := by $tacs:tacticSeq)
  elabCommand cmd
  -- Register the English title in `Distill.Core.Registry`
  liftCoreM (registerDistillName fullName title (kind? := some .theorem))

end Distill.English
