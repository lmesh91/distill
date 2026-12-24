import Distill.Core.Operations
import Distill.English.Statement

/-!
# Definitions in English

```
distill def even
  Let n be an integer.
  We say that n is even if there exists k such that n = 2 * k.
```

is the Lean definition `def even (n : Int) : Prop := ∃ k, n = 2 * k`, and it teaches Distill to say
"m is even". These sentences define something:

- "We say that n is even if P.", also for verbs and nouns: "a divides b", "f is a bijection"
- "A subset of B is a set A such that P."
- "We define the square of n to be n * n."
- "We define sq n to be n * n." and "We define Even n to mean that P.", which give it no words
- "We define a function f from ℕ to ℕ by f 0 = 1 and f (n + 1) = (n + 1) * f n."

`distill phrase` with the first of them and no title gives words to something that already exists.
-/

namespace Distill.English

open Lean Meta Elab Command Distill.Core

/-- Parse and elaborate a generated Lean command string, attributing parse errors to `stx`. -/
def elabCommandString (stx : Syntax) (src : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command src with
  | .error err => throwErrorAt stx "failed to elaborate generated Lean command `{src}`: {err}"
  | .ok cmdStx => elabCommand cmdStx

/-- Elaborate inline notation and LaTeX clauses attached to a `distill def`/`structure`/`inductive`
declaration, registering them in `notationRegistryExt` and returning the corresponding Lean
notation/attribute lines for the Lean view. -/
private def elabNotationClauses
    (shortName fullName : Name) (clauses : Array Syntax) : CommandElabM (Array String) := do
  let mut leanLines : Array String := #[]
  let emit (cl : Syntax) (sym fixity cmdSrc : String) (prec : Nat)
      (latex? : Option String) (acc : Array String) : CommandElabM (Array String) := do
    elabCommandString cl cmdSrc
    liftCoreM (registerDistillNotation fullName sym latex? fixity prec (some fullName))
    let acc := acc.push (cmdSrc.replace fullName.toString shortName.toString)
    return match latex? with
      | some tpl =>
        let escTpl := tpl.replace "\\" "\\\\"
        acc.push s!"attribute [distill_latex \"{escTpl}\"] {shortName}"
      | none => acc
  for cl in clauses do
    if cl.isOfKind ``dncInfix then
      let sym := (⟨cl[1]⟩ : TSyntax `str).getString.trimAscii.toString
      let defaultPrec :=
        if ["∈", "∉", "⊆", "⊂", "≤", "≥", "∣"].contains sym then 50
        else if ["∩", "*", "×", "\\"].contains sym then 70
        else 65
      let prec :=
        if cl[2].getNumArgs > 0 then (cl[2][2].isNatLit?).getD defaultPrec else defaultPrec
      let latex? :=
        if cl[3].getNumArgs > 0 then some (⟨cl[3][2]⟩ : TSyntax `str).getString else none
      let escSym := sym.replace "\\" "\\\\"
      let expArity : Nat :=
        match (← getEnv).find? fullName with
        | some ci =>
          let rec go : Expr → Nat
            | .forallE _ _ b bi => (if bi.isExplicit then 1 else 0) + go b
            | _ => 0
          go ci.type
        | none => 2
      let (cmdSrc, fixity) :=
        if expArity == 0 then (s!"notation \"{escSym}\" => {fullName}", "constant")
        else if expArity == 1 then (s!"prefix:{prec} \"{escSym}\" => {fullName}", "prefix")
        else (s!"infixl:{prec} \" {escSym} \" => {fullName}", "infix")
      leanLines ← emit cl sym fixity cmdSrc prec latex? leanLines
    else if cl.isOfKind ``dncPrefix || cl.isOfKind ``dncPostfix then
      let isPre := cl.isOfKind ``dncPrefix
      let sym := (⟨cl[2]⟩ : TSyntax `str).getString.trimAscii.toString
      let defPrec := if isPre then 75 else 85
      let prec := if cl[3].getNumArgs > 0 then (cl[3][2].isNatLit?).getD defPrec else defPrec
      let latex? :=
        if cl[4].getNumArgs > 0 then some (⟨cl[4][2]⟩ : TSyntax `str).getString else none
      let kw := if isPre then "prefix" else "postfix"
      let escSym := sym.replace "\\" "\\\\"
      leanLines ← emit cl sym kw s!"{kw}:{prec} \"{escSym}\" => {fullName}" prec latex? leanLines
    else if cl.isOfKind ``dncConst then
      let sym := (⟨cl[1]⟩ : TSyntax `str).getString.trimAscii.toString
      let latex? :=
        if cl[2].getNumArgs > 0 then some (⟨cl[2][2]⟩ : TSyntax `str).getString else none
      let escSym := sym.replace "\\" "\\\\"
      let cmdSrc := s!"notation \"{escSym}\" => {fullName}"
      leanLines ← emit cl sym "constant" cmdSrc 100 latex? leanLines
    else if cl.isOfKind ``dncLatexOnly then
      let ls := (⟨cl[1]⟩ : TSyntax `str).getString
      liftCoreM (registerDistillLatex fullName ls)
      let escLs := ls.replace "\\" "\\\\"
      leanLines := leanLines.push s!"attribute [distill_latex \"{escLs}\"] {shortName}"
  return leanLines

/-! ## What a sentence defines -/

private abbrev Binder := TSyntax `Lean.Parser.Term.bracketedBinder

/-- A definition, as read from its sentence. -/
private structure Defined where
  /-- The words, with a slot for each parameter: "{a} divides {b}". `none` for "f x". -/
  form? : Option (Option WordClass × String) := none
  /-- The Lean name, if the sentence says it. -/
  name? : Option Name := none
  binders : Array Binder
  type? : Option Term := none
  value : Term ⊕ Array (TSyntax `Lean.Parser.Term.matchAlt)

private def explicitNames (binders : Array Binder) : List String :=
  binders.toList.flatMap fun b =>
    if b.raw.isOfKind ``Lean.Parser.Term.explicitBinder then
      b.raw[1].getArgs.toList.map (·.getId.eraseMacroScopes.toString)
    else []

/-- Words with a slot where they mention a parameter. "a" is an article before another word, as in
"is a bijection". -/
private def formOf (params words : List String) : String :=
  " ".intercalate (go "" words)
where
  go (before : String) : List String → List String
    | [] => []
    | w :: rest =>
      let isArticle := (w == "a" || w == "an") && ["is", "are"].contains before &&
        rest.head?.any (!params.contains ·)
      (if params.contains w && !isArticle then s!"\{{w}}" else w) :: go w rest

private partial def definedWords (stx : Syntax) : List String :=
  (stx.getArgs.flatMap fun part => part.getArgs.flatMap wordsIn).toList
where
  wordsIn (stx : Syntax) : Array String :=
    if stx.isOfKind ``definedWord then #[(stx.reprint.getD "").trimAscii.toString]
    else if stx.isOfKind nullKind || stx.isOfKind groupKind then stx.getArgs.flatMap wordsIn
    else #[]

/-- The name in "sq n", if that is all that the words are. -/
private def applied? (params words : List String) : Option Name := do
  let f :: args := words | none
  guard <| !(params ++ ["the", "a", "an"]).contains f && args.all params.contains
  return f.toName

/-- See `recordUse`. -/
private structure NameOfDefined where
  deriving TypeName

/-- This name is used as the name of what is defined, and not in what Lean reads. See `English/Understood.lean`. -/
private def recordUse (x : Syntax) : CommandElabM Unit :=
  pushInfoLeaf (.ofCustomInfo { stx := x, value := Dynamic.mk NameOfDefined.mk })

/-- `f (n + 1) = n * f n` as a case of the function `f`. -/
private def caseOf (f : Name) (params : List String) (equation : Syntax) :
    CommandElabM (TSyntax `Lean.Parser.Term.matchAlt) := do
  let `($left = $right) := equation | throwErrorAt equation "expected an equation such as '{f} 0 = 1'"
  let `($g:ident $args*) := left | throwErrorAt left "expected '{f}' of something"
  if g.getId != f then throwErrorAt left "expected '{f}' of something"
  recordUse g
  -- Lean keeps no record of the numbers in a pattern.
  for part in args do for s in part.raw.topDown do if s.isOfKind numLitKind then recordUse s
  let given := args.toList.take params.length |>.map fun a => a.raw.getId.toString
  let args := if given == params then args.extract params.length args.size else args
  if args.isEmpty then throwErrorAt left "expected '{f}' of something"
  `(Lean.Parser.Term.matchAltExpr| | $args,* => $right)

/-- What a sentence defines, or `none` if the body is written in Lean. -/
private def readDefinition? (body : Syntax) (binders : Array Binder) : CommandElabM (Option Defined) := do
  let params := explicitNames binders
  let words := definedWords body
  if let some x := words.find? fun w => w.length == 1 && w != "a" && !params.contains w && (applied? params words).isNone then
    throwErrorAt body "nothing says what '{x}' is. Start with a line such as 'Let {x} be an integer.'"
  -- The full stop comes last.
  let said := body[body.getNumArgs - 2]
  let proposition : CommandElabM Term := runTermElabM fun _ => Term.withAutoBoundImplicit <|
    Term.elabBinders binders fun _ => distillPropToTerm said (autoGeneralize := false)
  let prop ← `(Prop)
  if body.isOfKind ``ddbSay then
    return some { form? := some (none, formOf params words), binders, type? := prop, value := .inl (← proposition) }
  if body.isOfKind ``ddbMean then
    let some name := applied? params words | throwErrorAt body
      "'to mean' is for a formula such as 'Even n'. With words, write 'We say that n is even if …'"
    return some { name? := name, binders, type? := prop, value := .inl (← proposition) }
  if body.isOfKind ``ddbDefine then
    if let some name := applied? params words then
      return some { name? := name, binders, value := .inl ⟨said⟩ }
    let "the" :: words := words | throwErrorAt body
      "say what is defined, as in 'the square of n' or 'sq n'"
    return some { form? := some (some WordClass.operation, formOf params words), binders, value := .inl ⟨said⟩ }
  if body.isOfKind ``ddbNoun then
    let d ← liftTermElabM (introduced #[] said)
    let some x := d.names[0]?.filter fun x : Ident => d.names.size == 1 && x.getId.isAtomic
      | throwErrorAt said "name one object, as in 'a set A such that A ⊆ B'"
    let some type := d.type? | throwErrorAt said "say what kind of object this is"
    let some first := d.conditions[0]? | throwErrorAt said "say which of these objects are meant, with 'such that …'"
    let value ← d.conditions.toList.tail.foldlM (init := first) fun p q => `($p ∧ $q)
    return some {
      form? := some (some WordClass.noun, formOf params words), binders := binders.push (← `(bracketedBinder| ($x : $type)))
      type? := prop, value := .inl value }
  if body.isOfKind ``ddbFunction then
    let d ← liftTermElabM (introduced #[] body[3])
    let (#[f], some type) := (d.names, d.type?) | throwErrorAt body[3] "expected 'a function f from A to B'"
    recordUse f
    let cases ← said.getSepArgs.mapM (caseOf f.getId params)
    return some { name? := f.getId, binders, type? := type, value := .inr cases }
  return none

/-- The definition as someone would write it in Lean, for the Lean view. `options` can ask for more types. -/
private def leanText (name : Name) (d : Defined) (options : Options → Options) : CommandElabM String := do
  let id := mkIdent name
  let shown ← runTermElabM fun _ => withOptions options <| Term.withAutoBoundImplicit <| Term.elabBinders d.binders fun xs => do
    let type? ← d.type?.mapM Term.elabType
    let value? ← match d.value with
      | .inl value => some <$> Term.elabTermEnsuringType value type?
      | .inr _ => pure none
    Term.synthesizeSyntheticMVarsNoPostponing
    let type ← match type?, value? with
      | some type, _ => instantiateMVars type
      | none, some value => instantiateMVars (← inferType value)
      | none, none => throwError "a definition needs a type"
    let type ← PrettyPrinter.delab type
    let binders ← xs.mapM showBinder
    match d.value, value? with
    | .inr cases, _ => `(command| def $id:ident $binders* : $type $cases:matchAlt*)
    | _, value? => `(command| def $id:ident $binders* : $type := $(← PrettyPrinter.delab (← instantiateMVars value?.get!)))
  return toString (← liftCoreM (PrettyPrinter.ppCommand shown))

private def elabDefinition (stx : Syntax) (preface : Preface) : CommandElabM Unit := onPaper do
  let title := extractTitlePhrase stx[2]
  let titleName ← declNameOfTitle title (preserveSingleCase := true)
  let rawBinders : Array Binder := stx[3].getArgs.map (⟨·⟩)
  let binders := rawBinders ++ (← plainBinders stx[4].getArgs (explicitBinders := true))
  let notationClauses := stx[5].getArgs ++ stx[7].getArgs ++ stx[9].getArgs
  let returnType? : Option Term := if stx[6].getNumArgs >= 2 then some ⟨stx[6][1]⟩ else none
  let body := stx[8]
  let english? ← readDefinition? body binders
  let defined ← match english? with
    | some d => match returnType?, d.type? with
      | some type, some _ => throwErrorAt type "the sentence says already what kind of thing this is. Leave out '{type}'"
      | type?, _ => pure { d with type? := type? <|> d.type? }
    | none =>
      let value ←
        if body.isOfKind ``ddbTerm then pure (.inl ⟨body[1]⟩)
        else if body.isOfKind ``ddbDefinedAs then pure (.inl ⟨body[2]⟩)
        else if body.isOfKind ``ddbMatch then
          let cases ← body[0].getArgs.mapM fun row => do
            let patterns : Array Term := row[1].getSepArgs.map (⟨·⟩)
            let alt : TSyntax `Lean.Parser.Term.matchAlt ←
              `(Lean.Parser.Term.matchAltExpr| | $patterns,* => $(⟨row[3]⟩))
            pure alt
          pure (.inr cases)
        else throwErrorAt body "use `:=` or pattern equations `| pat => rhs` in `distill def` body"
      pure { binders, type? := returnType?, value }
  let shortName := preface.name?.getD (defined.name?.getD titleName)
  let fullName := (← getCurrNamespace) ++ shortName
  let id := mkIdent shortName
  let (binders, _) ← preface.sign defined.binders (← `(True))
  let mods := preface.written
  let cmd ← match defined.type?, defined.value with
    | some type, .inl value => `(command| $mods:declModifiers def $id:ident $binders* : $type := $value)
    | none, .inl value => `(command| $mods:declModifiers def $id:ident $binders* := $value)
    | some type, .inr cases => `(command| $mods:declModifiers def $id:ident $binders* : $type $cases:matchAlt*)
    | none, .inr cases => `(command| $mods:declModifiers def $id:ident $binders* $cases:matchAlt*)
  let before ← getEnv
  elabCommand cmd
  unless (← getEnv).contains fullName do return
  if let some (wordClass?, form) := defined.form? then
    withRef body <| liftTermElabM (registerConceptOf wordClass? form fullName)
  -- "even" is already its name, so `Even` is not needed as another one.
  if title != shortName.toString || (findByDecl? (← getEnv) fullName).isNone then
    liftCoreM (registerName fullName title (some .definition))
  let notLines ← elabNotationClauses shortName fullName notationClauses
  if let some fullSpan := mkRpcSpan? (← getFileMap) (preface.start?.getD stx) stx then
    let names := if title == shortName.toString && defined.form?.isSome then [] else [s!"distill_name {title}"]
    let attributes := names ++ conceptAttributes (← getEnv) fullName
    let whole (text : String) := "\n".intercalate ([preface.modifiers.show attributes.toArray ++ text] ++ notLines.toList)
    -- A definition that is written in Lean stays as it is.
    let text (s : Syntax) := (s.unsetTrailing.reprint.getD "").trimAscii.toString
    let oneLine (s : String) := " ".intercalate ((s.split Char.isWhitespace).toStringList.filter (!·.isEmpty))
    let head := " ".intercalate <| ["def", toString shortName] ++ (binders.toList.map fun b => oneLine (text b.raw)) ++
      (returnType?.map fun type => s!": {oneLine (text type)}").toList
    let written := head ++ (if body.isOfKind ``ddbDefinedAs then s!" := {text body[2]}"
      else if body.isOfKind ``ddbMatch then s!"\n  {text body}" else s!" {text body}")
    let ways := (if english?.isSome then [] else [return whole written]) ++
      ([(fun o => o)] ++ moreTypes ++ [allArguments]).map fun options => return whole (← leanText shortName { defined with binders } options)
    let leanText? ← if (← get).messages.hasErrors then pure none else Faithful.first? before fullName preface.modifiers ways
    let metaVal : DistillDeclMeta := {
      declName := fullName, headerOrigin := .english, headerSpan := fullSpan, role? := some "definition", leanText? }
    pushInfoLeaf (.ofCustomInfo { stx, value := Dynamic.mk metaVal })

/-- Command elaborator for `distill def <title> ...`, supporting term bodies, `defined as`,
pattern-matching equations, and inline notation/LaTeX clauses. -/
@[command_elab distillDefCmd]
def elabDistillDef : CommandElab := fun stx => elabDefinition stx {}

/-- What the words of a `distill phrase` command are for. -/
private def readWords (stx : Syntax) : CommandElabM (Option WordClass × String × Expr × List Name) := do
  let binders ← plainBinders stx[2].getArgs (explicitBinders := true)
  let some { form? := some (wordClass?, form), binders, value := .inl value, .. } ← readDefinition? stx[3] binders
    | throwErrorAt stx[3] "expected a sentence such as 'We say that a and b are coprime if …'"
  let (value, levelParams) ← runTermElabM fun _ => Term.withoutErrToSorry <|
    Term.withAutoBoundImplicit <| Term.elabBinders binders fun xs => do
      let value ← Term.elabTerm value none
      Term.synthesizeSyntheticMVarsNoPostponing
      let xs ← Term.addAutoBoundImplicits xs none
      let value ← Term.levelMVarToParam (← instantiateMVars (← mkLambdaFVars xs (← instantiateMVars value)))
      return (value, (collectLevelParams {} value).params.toList)
  return (wordClass?, form, value, levelParams)

/-- `distill phrase` and the like with a sentence: words for something that Lean can already say. -/
@[command_elab distillWordsCmd]
def elabDistillWords : CommandElab := fun stx => do
  let (wordClass?, form, value, levelParams) ← readWords stx
  withRef stx[3] <| liftTermElabM (registerConcept wordClass? form none value levelParams)

/-- What a `distill phrase` command says that its words mean. -/
def valueOfWords (stx : Syntax) : CommandElabM Expr := return (← readWords stx).2.2.1

private def elabStructureLike (stx : Syntax) (preface : Preface) : CommandElabM Unit := do
  let title := extractTitlePhrase stx[2]
  let shortName ← preface.name?.getDM (declNameOfTitle title (preserveSingleCase := true))
  let fullName := (← getCurrNamespace) ++ shortName
  let rawBinders : Array (TSyntax `Lean.Parser.Term.bracketedBinder) := stx[3].getArgs.map (⟨·⟩)
  let stmtBinders ← plainBinders stx[4].getArgs (explicitBinders := false)
  let allBinders := rawBinders ++ stmtBinders
  let fieldStrs := stx[9].getArgs.map fun f =>
    let lhs := (f[0].reprint.getD "").trimAscii.toString
    let rhs := (f[2].reprint.getD "").trimAscii.toString
    let default := if f[3].isNone then "" else s!" := {(f[3][1].reprint.getD "").trimAscii.toString}"
    s!"  {lhs} : {rhs}{default}"
  let binderParts := allBinders.toList.map fun b => (b.raw.reprint.getD "").trimAscii.toString
  let binderStr := String.intercalate " " binderParts
  let keyword := if (stx[1].find? (·.isToken "class")).isSome then "class" else "structure"
  let part (word : String) (stx : Syntax) := if stx.getNumArgs >= 2 then s!" {word} {(stx[1].reprint.getD "").trimAscii.toString}" else ""
  let result := part "extends" stx[6] ++ part ":" stx[7]
  let hdr := s!"{keyword} {shortName}{if binderStr.isEmpty then "" else " " ++ binderStr}{result} where"
  let src := hdr ++ "\n" ++ String.intercalate "\n" fieldStrs.toList
  let before ← getEnv
  elabCommandString stx (preface.modifiers.show ++ src)
  liftCoreM (registerName fullName title (some .structure_))
  let notLines ← elabNotationClauses shortName fullName stx[5].getArgs
  if let some fullSpan := mkRpcSpan? (← getFileMap) (preface.start?.getD stx) stx then
    let leanFull :=
      String.intercalate "\n" ([preface.modifiers.show #[s!"distill_name {title}"] ++ src] ++ notLines.toList)
    let metaVal : DistillDeclMeta := {
      declName := fullName, headerOrigin := .english, headerSpan := fullSpan, role? := some "structure"
      leanText? := ← Faithful.first? before fullName preface.modifiers [return leanFull] }
    pushInfoLeaf (.ofCustomInfo { stx, value := Dynamic.mk metaVal })

/-- Command elaborator for `distill structure <title> ... where ...`. -/
@[command_elab distillStructureCmd]
def elabDistillStructure : CommandElab := fun stx => elabStructureLike stx {}

private def elabInductiveLike (stx : Syntax) (preface : Preface) : CommandElabM Unit := do
  let title := extractTitlePhrase stx[2]
  let shortName ← preface.name?.getDM (declNameOfTitle title (preserveSingleCase := true))
  let fullName := (← getCurrNamespace) ++ shortName
  let rawBinders : Array (TSyntax `Lean.Parser.Term.bracketedBinder) := stx[3].getArgs.map (⟨·⟩)
  let stmtBinders ← plainBinders stx[4].getArgs (explicitBinders := false)
  let allBinders := rawBinders ++ stmtBinders
  let binderParts := allBinders.toList.map fun b => (b.raw.reprint.getD "").trimAscii.toString
  let binderStr := String.intercalate " " binderParts
  let retStr :=
    if stx[5].getNumArgs >= 2 then s!" : {(stx[5][1].reprint.getD "").trimAscii.toString}"
    else ""
  let mut ctorStrs : Array String := #[]
  let mut ctorNotations : Array (Name × Array Syntax) := #[]
  for c in stx[7].getArgs do
    if c.isOfKind ``dcdCtor then
      let ctorName := c[1].getId
      let bParts := c[2].getArgs.toList
        |>.map (fun b => (b.reprint.getD "").trimAscii.toString)
        |>.filter (!·.isEmpty)
      let cRet :=
        if c[3].getNumArgs >= 2 then s!" : {(c[3][1].reprint.getD "").trimAscii.toString}"
        else ""
      let bStr := if bParts.isEmpty then "" else " " ++ String.intercalate " " bParts
      ctorStrs := ctorStrs.push s!"  | {ctorName}{bStr}{cRet}"
      if !c[4].getArgs.isEmpty then
        ctorNotations := ctorNotations.push (ctorName, c[4].getArgs)
    else
      let s := (c.reprint.getD "").trimAscii.toString
      if !s.isEmpty then ctorStrs := ctorStrs.push s!"  {s}"
  let hdr :=
    if binderStr.isEmpty then s!"inductive {shortName}{retStr} where"
    else s!"inductive {shortName} {binderStr}{retStr} where"
  let src := hdr ++ "\n" ++ String.intercalate "\n" ctorStrs.toList
  let before ← getEnv
  elabCommandString stx (preface.modifiers.show ++ src)
  liftCoreM (registerName fullName title (some .inductive_))
  let mut notLines : Array String := #[]
  for (ctorName, clauses) in ctorNotations do
    let cn := shortName ++ ctorName
    let fn := fullName ++ ctorName
    notLines := notLines ++ (← elabNotationClauses cn fn clauses)
  if let some fullSpan := mkRpcSpan? (← getFileMap) (preface.start?.getD stx) stx then
    let leanFull :=
      String.intercalate "\n" ([preface.modifiers.show #[s!"distill_name {title}"] ++ src] ++ notLines.toList)
    let metaVal : DistillDeclMeta := {
      declName := fullName, headerOrigin := .english, headerSpan := fullSpan, role? := some "inductive"
      leanText? := ← Faithful.first? before fullName preface.modifiers [return leanFull] }
    pushInfoLeaf (.ofCustomInfo { stx, value := Dynamic.mk metaVal })

/-- Command elaborator for `distill inductive <title> ... where ...`. -/
@[command_elab distillInductiveCmd]
def elabDistillInductive : CommandElab := fun stx => elabInductiveLike stx {}

/-! ## Structures and inductive types in sentences

Each sentence says one member. What it introduces or supposes is read like the setting of a theorem, below the members before it. -/

/-- A term in one line. -/
private def textOf (stx : Syntax) : CommandElabM String := do
  let shown ← liftCoreM (PrettyPrinter.ppTerm ⟨stx⟩)
  return " ".intercalate ((shown.pretty 100000).split Char.isWhitespace |>.toStringList.filter (!·.isEmpty))

/-- The parts of a binder that `showBinder` made. -/
private def nameAndType (b : Binder) : Ident × Term :=
  if b.raw.isOfKind ``Lean.Parser.Term.instBinder then (⟨b.raw[1][0]⟩, ⟨b.raw[2]⟩) else (⟨b.raw[1][0]⟩, ⟨b.raw[2][1]⟩)

private def textOfBinder (b : Binder) : CommandElabM String := do
  -- What the author wrote in Lean can have several names in it.
  if (b.raw.getPos? (canonicalOnly := true)).isSome then return ((b.raw.unsetTrailing.reprint).getD "").trimAscii.toString
  let (x, type) := nameAndType b
  let inside := s!"{x.getId} : {← textOf type}"
  return if b.raw.isOfKind ``Lean.Parser.Term.explicitBinder then s!"({inside})"
    else if b.raw.isOfKind ``Lean.Parser.Term.instBinder then s!"[{inside}]" else s!"\{{inside}}"

/-- "an integer x" as "Let an integer x." -/
private def introductionOf (objects : Syntax) : Syntax := mkNode ``dsLet #[mkAtom "Let ", objects, mkAtom "."]

/-- Declare what `src` says, and record what it is in Lean. -/
private def declareSaid (stx : Syntax) (preface : Preface) (fullName : Name) (title : String) (kind : ConceptKind) (role src : String) :
    CommandElabM Unit := do
  let before ← getEnv
  elabCommandString stx (preface.modifiers.show ++ src)
  if (← get).messages.hasErrors || !(← getEnv).contains fullName then return
  liftCoreM (registerName fullName title (some kind))
  if let some fullSpan := mkRpcSpan? (← getFileMap) (preface.start?.getD stx) stx then
    let metaVal : DistillDeclMeta := {
      declName := fullName, headerOrigin := .english, headerSpan := fullSpan, role? := some role
      leanText? := ← Faithful.first? before fullName preface.modifiers [return preface.modifiers.show #[s!"distill_name {title}"] ++ src] }
    pushInfoLeaf (.ofCustomInfo { stx, value := Dynamic.mk metaVal })

private def parametersOf (stx : Syntax) : CommandElabM (Array Binder) := do
  let written : Array Binder := stx[3].getArgs.map (⟨·⟩)
  return written ++ (← plainBinders stx[4].getArgs (explicitBinders := false) written)

/-- Explicit arguments, as fields and constructors have them. -/
private def explicitly (b : Binder) : CommandElabM Binder := do
  if b.raw.isOfKind ``Lean.Parser.Term.explicitBinder then return b
  let (x, type) := nameAndType b
  `(bracketedBinder| ($x : $type))

private def elabStructureSaid (stx : Syntax) (preface : Preface) : CommandElabM Unit := onPaper do
  let title := extractTitlePhrase stx[2]
  let shortName ← preface.name?.getDM (declNameOfTitle title (preserveSingleCase := true))
  let parameters ← parametersOf stx
  let mut fields : Array Binder := #[]
  let mut defaults : Std.HashMap Name String := {}
  let mut facts := 0
  for line in stx[8].getArgs do
    let known := parameters ++ fields
    if line.isOfKind ``dmHas then
      fields := fields ++ (← (← plainBinders #[introductionOf line[3]] true known).mapM explicitly)
    else if line.isOfKind ``dmSatisfies then
      let supposed := mkNode ``dsSuppose #[mkAtom "Suppose ", mkNullNode, line[4], mkAtom "."]
      let mut found ← plainBinders #[supposed] true known
      if let some name := line[2].getArgs[1]? then
        recordUse name
        let #[b] := found | throwErrorAt name "'{name}' can be the name of one property, and these are {found.size}"
        let (_, type) := nameAndType b
        found := #[← `(bracketedBinder| ($(⟨name⟩) : $type))]
      else
        found ← found.mapIdxM fun i b => do
          let (_, type) := nameAndType b
          `(bracketedBinder| ($(mkIdent (.mkSimple s!"property{facts + i + 1}")) : $type))
      facts := facts + found.size
      fields := fields ++ found
    else if line.isOfKind ``dmDefault then
      recordUse line[3]
      let name := line[3].getId
      let some b := fields.find? fun b => (nameAndType b).1.getId == name | throwErrorAt line[3] "nothing says what '{name}' is"
      let (_, type) := nameAndType b
      let value : Term := ⟨line[5]⟩
      let shown ← runTermElabM fun _ => Term.withAutoBoundImplicit <| Term.elabBinders known fun _ => do
        let value ← Term.elabTermEnsuringType value (← Term.elabType type)
        Term.synthesizeSyntheticMVarsNoPostponing
        PrettyPrinter.delab (← instantiateMVars value)
      defaults := defaults.insert name (← textOf shown)
    else throwErrorAt line "a structure says what it has and what it satisfies, as in 'It has an integer x.'"
  let members ← fields.mapM fun b => do
    let (x, type) := nameAndType b
    return s!"  {x.getId} : {← textOf type}{(defaults[x.getId]?.map (" := " ++ ·)).getD ""}"
  let keyword := if (stx[1].find? (·.isToken "class")).isSome then "class" else "structure"
  let part (word : String) (stx : Syntax) := if stx.getNumArgs >= 2 then s!" {word} {(stx[1].reprint.getD "").trimAscii.toString}" else ""
  let head := " ".intercalate ([keyword, toString shortName] ++ (← parameters.toList.mapM textOfBinder))
  let src := "\n".intercalate (s!"{head}{part "extends" stx[6]}{part ":" stx[7]} where" :: members.toList)
  declareSaid stx preface ((← getCurrNamespace) ++ shortName) title .structure_ "structure" src

@[command_elab distillStructureSaid]
def elabDistillStructureSaid : CommandElab := fun stx => elabStructureSaid stx {}

private def elabInductiveSaid (stx : Syntax) (preface : Preface) : CommandElabM Unit := onPaper do
  let title := extractTitlePhrase stx[2]
  let shortName ← preface.name?.getDM (declNameOfTitle title (preserveSingleCase := true))
  let parameters ← parametersOf stx
  let sort : Term ← if stx[5].getNumArgs ≥ 2 then pure ⟨stx[5][1]⟩ else `(Type)
  -- Its members are about itself.
  let itself ← `(bracketedBinder| ($(mkIdent shortName) : ∀ $parameters*, $sort))
  let known := #[itself] ++ parameters
  let members ← stx[6].getArgs.mapM fun line => do
    if line.isOfKind ``dmElement then
      let constructor :: arguments := (line[4].getArgs.toList.filterMap (·.find? (·.isIdent))) | throwUnsupportedSyntax
      for x in constructor :: arguments do recordUse x
      let mut binders : Array Binder := #[]
      for objects in line[5][1].getSepArgs do
        binders := binders ++ (← (← plainBinders #[introductionOf objects[1]] true (known ++ binders)).mapM explicitly)
      let names := binders.toList.map fun b => (nameAndType b).1.getId
      for x in arguments do unless names.contains x.getId do
        throwErrorAt x "nothing says what '{x.getId}' is. Add 'for every …', as in 'for every natural number {x.getId}'"
      unless arguments.map (·.getId) == names do
        throwErrorAt line "name the same objects in the same order on both sides of 'for'"
      return " ".intercalate (["  |", toString constructor.getId] ++ (← binders.toList.mapM textOfBinder))
    else if line.isOfKind ``dmHolds then
      recordUse line[3]
      let type ← runTermElabM fun _ => Term.withAutoBoundImplicit <| Term.elabBinders known fun _ => do
        let claim ← Term.elabType (← distillPropToTerm line[6])
        Term.synthesizeSyntheticMVarsNoPostponing
        PrettyPrinter.delab (← instantiateMVars claim)
      return s!"  | {line[3].getId} : {← textOf type}"
    else throwErrorAt line "an inductive type says which elements it has, as in 'It has the element zero.'"
  let head := " ".intercalate (["inductive", toString shortName] ++ (← parameters.toList.mapM textOfBinder))
  let result := if stx[5].getNumArgs ≥ 2 then s!" : {(stx[5][1].reprint.getD "").trimAscii}" else ""
  let src := "\n".intercalate (s!"{head}{result} where" :: members.toList)
  declareSaid stx preface ((← getCurrNamespace) ++ shortName) title .inductive_ "inductive" src

@[command_elab distillInductiveSaid]
def elabDistillInductiveSaid : CommandElab := fun stx => elabInductiveSaid stx {}

/-! ## Operations of a type -/

private def elabInstanceSaid (stx : Syntax) (preface : Preface) : CommandElabM Unit := onPaper do
  let binders ← plainBinders stx[3].getArgs (explicitBinders := true)
  let (written, meaning) := (stx[6], stx[8])
  let isElement := written.getArgs[0]?.any fun s => s.isAtom && s.getAtomVal.trimAscii.toString == "the"
  let operation : Term := ⟨if written.isOfKind groupKind then written[0] else written⟩
  -- What is defined is compared with the objects of the lines above, all of them, so nothing in it is left out.
  for x in written.topDown do if x.isIdent || x.isOfKind numLitKind then recordUse x
  let isClaim := (meaning.find? (·.isToken "mean ")).isSome || meaning.getArgs.size > 2
  let texts (options : Options → Options) : CommandElabM (String × String) := runTermElabM fun _ => withOptions options <|
      Term.withAutoBoundImplicit <| Term.elabBinders binders fun xs => do
    -- There is no such operation yet, which is no mistake.
    let pending := (← getThe Term.State).pendingMVars
    let applied ← if isElement then do
        let type ← Term.elabType written[4]
        let level ← getDecLevel type
        let number := mkRawNatLit (written[2].isNatLit?.getD 0)
        pure <| mkApp3 (.const ``OfNat.ofNat [level]) type number (← mkFreshExprMVar (mkApp2 (.const ``OfNat [level]) type number))
      else instantiateMVars (← withTheReader Term.Context ({ · with ignoreTCFailures := true }) <| Term.withoutErrToSorry <| Term.elabTerm operation none)
    modifyThe Term.State ({ · with pendingMVars := pending })
    let some cls ← classOfOperation? applied | throwErrorAt written "this is no operation that a type can still be given, such as 'p + q'. \
      To define something else, write 'distill def'"
    let given := (← applied.getAppArgs.mapM fun a => return (← instantiateMVars a).consumeMData).filter xs.contains
    unless given == xs do throwErrorAt written "say what this is for any objects, each of them once and in the order of the lines above"
    let type ← instantiateMVars (← inferType applied)
    let value ← if isClaim then Term.elabType (← distillPropToTerm meaning[meaning.getNumArgs - 1])
      else Term.elabTermEnsuringType meaning[1] type
    Term.synthesizeSyntheticMVarsNoPostponing
    let value ← mkLambdaFVars xs (← instantiateMVars value)
    return ((← ppExpr cls).pretty 100000, (← ppExpr value).pretty 100000)
  let sourceWith (options : Options → Options) : CommandElabM String := do
    let (cls, value) ← texts options
    let name := if let some x := stx[2].getArgs[0]? then s!" {x.getId}" else ""
    return s!"instance{name} : {cls} := ⟨{value}⟩"
  if let some x := stx[2].getArgs[0]? then recordUse x
  let before ← getEnv
  elabCommandString stx (preface.modifiers.show ++ (← sourceWith id))
  if (← get).messages.hasErrors then return
  let some name := ((← getEnv).constants.foldStage2 (fun names n _ => if before.contains n then names else n :: names) []).find?
    fun n => Meta.isInstanceCore before n == false | return
  let some name := if Meta.isInstanceCore (← getEnv) name then some name else none | return
  if let some fullSpan := mkRpcSpan? (← getFileMap) (preface.start?.getD stx) stx then
    let metaVal : DistillDeclMeta := {
      declName := name, headerOrigin := .english, headerSpan := fullSpan, role? := some "instance"
      leanText? := ← Faithful.first? before name preface.modifiers <| (id :: moreTypes ++ [allArguments]).map fun options =>
        return preface.modifiers.show ++ (← sourceWith options) }
    pushInfoLeaf (.ofCustomInfo { stx, value := Dynamic.mk metaVal })

/-- Command elaborator for `distill instance`. -/
@[command_elab distillInstanceCmd]
def elabDistillInstance : CommandElab := fun stx => elabInstanceSaid stx {}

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
    | ``distillInstanceCmd => elabInstanceSaid inner preface
    | _ => throwErrorAt stx[0] "this cannot have documentation or attributes"

end Distill.English
