import Distill.English.Definitions
import Distill.English.TextbookGrammar

/-!
# Definitions as a textbook has them

"A field is a set K with binary operations + and * and distinct elements 0 and 1 such that for all a, b, c ∈ K:" is a class in Lean
that extends `Add K`, `Mul K`, `Zero K` and `One K`, and each law below it is a field that begins with `∀ a b c : K`. A reader needs
none of that, and an author is not asked for it:

- A symbol is what one writes. Lean knows the class that it belongs to (`Core/Operations.lean`).
- Variables that are introduced for all laws are quantified in those that use them.
- Laws have no names in the text. Lean needs some, and they are made from the heading that a law is under.
-/

namespace Distill.English

open Lean Meta Elab Command Distill.Core

/-- What the laws of a definition can be about. -/
private structure Given where
  /-- `Add K` -/
  classes : Array Term := #[]
  /-- `(d : X → X → ℝ)`, and laws that belong to what is given, such as `0 ≠ 1` -/
  fields : Array Binder := #[]

private def Given.binders (g : Given) (set : Binder) : CommandElabM (Array Binder) := do
  return #[set] ++ (← g.classes.mapM fun c => `(bracketedBinder| [$c])) ++ g.fields

/-- `text`, which is made from a symbol that the author wrote at `place`. -/
private def termOf (place : Syntax) (text : String) : CommandElabM Term := do
  match Parser.runParserCategory (← getEnv) `term text with
  | .ok stx => return ⟨madeAt place stx⟩
  | .error _ => throwErrorAt place "'{(place.reprint.getD "").trimAscii}' is no symbol that Lean knows. Use another one, or a letter with 'a function …'"

/-- The class that `make` needs of the set, if it has no instance yet. -/
private def classFor (place : Syntax) (known : Array Binder) (set : Ident) (operation : Expr → TermElabM Expr) : CommandElabM Term :=
  runTermElabM fun _ => Term.elabBinders known fun xs => do
    let some K ← xs.findM? fun x => return (← x.fvarId!.getUserName) == set.getId | throwErrorAt set "this has no name"
    let pending := (← getThe Term.State).pendingMVars
    let applied ← withTheReader Term.Context ({ · with ignoreTCFailures := true }) (operation K)
    modifyThe Term.State ({ · with pendingMVars := pending })
    let some cls ← classOfOperation? (← instantiateMVars applied)
      | throwErrorAt place "this symbol cannot be used for a set that is being defined, or it is there twice"
    PrettyPrinter.delab cls

/-- `*` for the dot that is on paper. -/
private def onKeyboard (symbol : String) : String := if symbol == "·" || symbol == "⋅" then "*" else symbol

private def readGiven (set : Ident) (setBinder : Binder) (g : Given) (stx : Syntax) : CommandElabM Given := do
  let items := stx[stx.getNumArgs - 1].getArgs
  let mut g := g
  if stx.isOfKind ``tgElements then
    let mut elements : Array Term := #[]
    for item in items do
      let name := item.getAtomVal
      if let some n := name.toNat? then
        let known ← g.binders setBinder
        let cls ← classFor item known set fun K => numberWithoutInstance K n
        g := { g with classes := g.classes.push cls }
        elements := elements.push (← `(($(quote n) : $set)))
      else
        let x := mkIdentFrom item (.mkSimple name)
        g := { g with fields := g.fields.push (← `(bracketedBinder| ($x : $set))) }
        elements := elements.push x
    if (stx.find? (·.isToken "distinct ")).isSome then
      for i in [0:elements.size] do for j in [i + 1:elements.size] do
        let name := mkIdent (.mkSimple (if elements.size == 2 then "distinct" else s!"distinct{i + 1}{j + 1}"))
        g := { g with fields := g.fields.push (← `(bracketedBinder| ($name : $(elements[i]!) ≠ $(elements[j]!)))) }
    return g
  for item in items do
    let symbol := onKeyboard item.getAtomVal
    let text := if stx.isOfKind ``tgUnary then (if symbol == "-" then "-(x)" else s!"(x){symbol}") else s!"(x) {symbol} (y)"
    let term ← termOf item text
    let known ← g.binders setBinder
    let cls ← classFor item known set fun K => withLocalDeclD `x K fun _ => withLocalDeclD `y K fun _ =>
      Term.withoutErrToSorry (Term.elabTerm term none)
    g := { g with classes := g.classes.push cls }
  return g

/-- "a, b, c ∈ K" as binders. -/
private def lettersOf (set : Ident) (forAll : Syntax) : CommandElabM (Array Ident) := do
  if forAll.isNone then return #[]
  let forAll := forAll[0]
  if let some given := forAll[3].getArgs[1]? then
    recordUse given
    if given.getId != set.getId then throwErrorAt given "the laws are about elements of '{set.getId}'"
  return forAll[2].getArgs.map fun a => mkIdentFrom a (.mkSimple a.getAtomVal)

/-- "If P and Q, then R" as `P → Q → R`, which is how a law is used in Lean. -/
private partial def oneByOne (claim : Expr) : Expr := match claim with
  | .forallE x p q i =>
    match p.consumeMData.and? with
    | some (a, b) => if q.hasLooseBVar 0 then claim else
        oneByOne (.forallE `a a (.forallE `b (b.liftLooseBVars 0 1) (q.liftLooseBVars 0 1) .default) .default)
    | none => .forallE x p (oneByOne q) i
  | e => e

private def elabSet (stx body : Syntax) (preface : Preface) : CommandElabM Unit := onPaper do
  let title := extractTitlePhrase stx[2]
  let set : Ident := ⟨body[5]⟩
  recordUse set
  let setBinder ← `(bracketedBinder| ($set : Type _))
  let mut g : Given := {}
  for given in body[7].getSepArgs do g ← readGiven set setBinder g given
  let letters ← lettersOf set body[10]
  let known ← g.binders setBinder
  -- What is given is written with the options that make it readable, and Lean reads it again.
  let lawText (law : Syntax) : CommandElabM String := runTermElabM fun _ => Term.elabBinders known fun xs => do
    let some K ← xs.findM? fun x => return (← x.fvarId!.getUserName) == set.getId | throwUnsupportedSyntax
    let rec withLetters (rest : List Ident) (found : Array Expr) : TermElabM String := match rest with
      | x :: rest => withLocalDeclD x.getId K fun a => withLetters rest (found.push a)
      | [] => do
        let claim ← Term.withoutErrToSorry <| Term.elabType (← distillPropToTerm law)
        Term.synthesizeSyntheticMVarsNoPostponing
        let claim := oneByOne (← instantiateMVars claim).consumeMData
        let used := found.filter fun a => claim.containsFVar a.fvarId!
        return (← ppExpr (← mkForallFVars used claim)).pretty 100000
    withLetters letters.toList #[]
  -- The names of the laws, if a line above says them.
  let named : Array String := (preface.binders[0]?.map fun b => b.raw[1].getArgs.map (toString ·.getId)).getD #[]
  let distinct := (g.fields.filter fun b => (toString (nameAndType b).1.getId).startsWith "distinct").size
  let mut heading := "law"
  let mut count := 0
  let mut laws : Array String := #[]
  for line in body[12].getArgs do
    if line.isOfKind ``tlHeading then
      recordUse line[0]
      heading := line[0].getId.toString.toLower
      count := 0
    else
      count := count + 1
      laws := laws.push s!"  {named[laws.size + distinct]?.getD s!"{heading}{count}"} : {← lawText line[1]}"
  let shortName ← preface.name?.getDM (return .mkSimple (String.join ((title.splitOn " ").map String.capitalize)))
  let given ← g.fields.mapM fun b => do
    let (x, type) := nameAndType b
    return s!"  {x.getId} : {← textOf type}"
  let parents ← g.classes.mapM (textOf ·)
  let extending := if parents.isEmpty then "" else s!" extends {", ".intercalate parents.toList}"
  let src := "\n".intercalate (s!"class {shortName} ({set.getId} : Type u){extending} where" :: (given ++ laws).toList)
  declareSaid stx preface ((← getCurrNamespace) ++ shortName) title .structure_ "definition" src

/-! ## Rules -/

private def writtenWords (words : Syntax) : List String :=
  words.getArgs.toList.map fun w => (w.reprint.getD "").trimAscii.toString

private def camel (words : List String) : String := match words with
  | [] => ""
  | w :: rest => String.join (w.decapitalize :: rest.map String.capitalize)

/-- What kind of object `noun` is: the one that is being defined, or one that has been. -/
private def kindNamed (place : Syntax) (itself : List String) (type : Ident) (noun : List String) : CommandElabM Term := do
  let one := " ".intercalate itself
  let said := " ".intercalate noun
  if said == one || said == pluralize one then return type
  let some stx := (Parser.runParserCategory (← getEnv) `distill_stmt_line s!"Let x be a {if noun.isEmpty then "" else said}.").toOption
    | throwErrorAt place "Distill does not know what '{said}' is"
  let #[b] ← plainBinders #[madeAt place stx] true | throwErrorAt place "'{said}' has to be one kind of object"
  return (nameAndType b).2

private def elabRules (stx body : Syntax) (preface : Preface) : CommandElabM Unit := onPaper do
  let title := extractTitlePhrase stx[2]
  let many := writtenWords body[1]
  let rules := body[10].getArgs
  let some first := rules.find? (·.isOfKind ``trRule) | throwErrorAt body "say the rules, each in a line that starts with '- '"
  let one := writtenWords first[7]
  let isOfThis (words : List String) := " ".intercalate words == pluralize (" ".intercalate one)
  unless isOfThis many do throwErrorAt body[1] "the rules are about '{" ".intercalate one}', and this is about something else"
  if let some last := body[11].getArgs[4]? then
    unless isOfThis (writtenWords last) do throwErrorAt last "this has to be the same as in the first sentence: '{" ".intercalate many}'"
  let shortName := preface.name?.getD (.mkSimple (camel one).capitalize)
  let fullName := (← getCurrNamespace) ++ shortName
  let mut constructors : Array String := #[]
  let mut words : Array (Name × String) := #[]
  for rule in rules do
    unless rule.isOfKind ``trRule do throwErrorAt rule "expected a rule, such as 'If n is a natural number, then S(n) is a natural number.'"
    unless writtenWords rule[7] == one do throwErrorAt rule[7] "every rule has to end with 'is a {" ".intercalate one}'"
    let mut objects : Array (Syntax × Term) := #[]
    for premise in rule[1][1].getSepArgs do
      let type ← kindNamed premise one (mkIdent shortName) (writtenWords premise[3])
      objects := objects ++ premise[0].getArgs.map (·, type)
    let called := match writtenWords rule[3] with | w :: rest => if w.toLower == "the" && !rest.isEmpty then rest else w :: rest | [] => []
    let name := Name.mkSimple (match called with | [w] => if w.length == 1 then w else w.decapitalize | _ => camel called)
    let arguments := ((rule[4].getArgs.find? (·.isOfKind nullKind)).map (·.getArgs)).getD #[]
    unless arguments.map (·.getAtomVal) == objects.map (·.1.getAtomVal) do
      throwErrorAt rule[3] "'{" ".intercalate called}' has to be about the objects of this rule, each of them once and in their order"
    let binders ← objects.toList.mapM fun (x, type) => return s!"({x.getAtomVal} : {← textOf type})"
    constructors := constructors.push (" ".intercalate (["  |", toString name] ++ binders))
    if let #[x] := arguments then if rule[2].getNumArgs > 1 then
      words := words.push (fullName ++ name, " ".intercalate (writtenWords rule[2][1]) ++ s!" of \{{x.getAtomVal}}")
  let src := "\n".intercalate (s!"inductive {shortName} where" :: constructors.toList)
  declareSaid stx preface fullName (" ".intercalate one) .inductive_ "definition" src
  if (← get).messages.hasErrors then return
  for (c, form) in words do liftTermElabM (registerConceptOf (some .operation) form c)

private def elabTextbook (stx : Syntax) (preface : Preface) : CommandElabM Unit :=
  let body := stx[4]
  if body.isOfKind ``tbSet then elabSet stx body preface
  else if body.isOfKind ``tbRules then elabRules stx body preface
  else throwUnsupportedSyntax

@[command_elab distillTextbook]
def elabDistillTextbook : CommandElab := fun stx => elabTextbook stx {}

/-- Command elaborator for documentation, attributes and a signature before a declaration in English. -/
@[command_elab distillModified, incremental]
def elabDistillModified : CommandElab := fun stx => do
  let inner := stx[stx.getNumArgs - 1]
  if let some act := elabModifiedProof? stx inner then return ← act
  let preface := Preface.read stx
  withoutCommandIncrementality true do
    match inner.getKind with
    | ``distillDefCmd => elabDefinition inner preface
    | ``distillStructureCmd => elabStructureLike inner preface
    | ``distillInductiveCmd => elabInductiveLike inner preface
    | ``distillStructureSaid => elabStructureSaid inner preface
    | ``distillInductiveSaid => elabInductiveSaid inner preface
    | ``distillTextbook => elabTextbook inner preface
    | ``distillInstanceCmd => elabInstanceSaid inner preface
    | _ => throwErrorAt stx[0] "this cannot have documentation or attributes"

end Distill.English
