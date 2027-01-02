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

/-- `stx`, which was read from a text that Distill made, as something that belongs to `place`. Its own positions are those in that text,
and whoever takes them for positions in the author's file marks words that have nothing to do with it. -/
partial def madeAt (place : Syntax) (stx : Syntax) : Syntax :=
  let info := SourceInfo.fromRef place
  match stx with
  | .node _ kind args => .node info kind (args.map (madeAt place))
  | .atom _ s => .atom info s
  | .ident _ raw name resolved => .ident info raw name resolved
  | .missing => .missing

private partial def declaredIn (s : Syntax) : Array Name :=
  if s.isOfKind ``Lean.Parser.Command.declId then #[s[0].getId.eraseMacroScopes] else s.getArgs.flatMap declaredIn

/-- Elaborate a declaration, and add nothing if Lean's kernel refuses it, as it does if something in it is not known. Otherwise it stays where it is
found by its name, with a hole in it, and then whatever shows or uses it panics. -/
private def elabWhole (declaration : Syntax) : CommandElabM Unit := do
  let before ← getEnv
  let { messages, snapshotTasks, .. } ← get
  modify ({ · with messages := {} })
  try elabCommand declaration
  finally
    let said := (← get).messages.toList
    let isRefused (m : Message) : BaseIO Bool := return m.severity == .error && (← m.data.toString).startsWith "(kernel)"
    let others ← said.filterM fun m => return !(← isRefused m)
    -- The kernel takes one declaration after the other, so for a definition it says this only when all proofs above are done. What it would refuse
    -- here can be seen before that.
    let now ← getEnv
    let within ← getCurrNamespace
    let hasHole (e : Expr) := e.hasMVar || e.hasFVar
    let isUnfinished := (declaredIn declaration).any fun x => (definedAs? now (within ++ x)).any fun c =>
      !before.contains c.name && (hasHole c.type || c.value?.any hasHole)
    if others.length < said.length || isUnfinished then
      setEnv before
      -- What the kernel says about it later is not said.
      modify ({ · with snapshotTasks })
    modify ({ · with messages := others.foldl (·.add ·) messages })
    if (others.length < said.length || isUnfinished) && !others.any (·.severity == .error) then
      logErrorAt declaration "this does not say what kind of objects it is about"

/-- Parse and elaborate a generated Lean command string, attributing parse errors to `stx`. -/
def elabCommandString (stx : Syntax) (src : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command src with
  | .error err => throwErrorAt stx "failed to elaborate generated Lean command `{src}`: {err}"
  | .ok made => elabWhole (madeAt stx made)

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
        if ["∈", "∉", "⊆", "⊂", "⊊", "⊏", "⊑", "≺", "≼", "≤", "≥", "∣"].contains sym then 50
        else if ["∩", "*", "×", "\\"].contains sym then 70
        else 65
      let prec :=
        if cl[2].getNumArgs > 0 then (cl[2][2].isNatLit?).getD defaultPrec else defaultPrec
      let latex? :=
        if cl[3].getNumArgs > 0 then some (⟨cl[3][2]⟩ : TSyntax `str).getString else none
      let escSym := sym.replace "\\" "\\\\"
      let expArity : Nat :=
        match saidBy? (← getEnv) fullName with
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

abbrev Binder := TSyntax `Lean.Parser.Term.bracketedBinder

/-- A term in one line. -/
def textOf (stx : Syntax) : CommandElabM String := do
  let shown ← liftCoreM (PrettyPrinter.ppTerm ⟨stx⟩)
  return " ".intercalate ((shown.pretty 100000).split Char.isWhitespace |>.toStringList.filter (!·.isEmpty))

/-- The parts of a binder that `showBinder` made. -/
def nameAndType (b : Binder) : Ident × Term :=
  if b.raw.isOfKind ``Lean.Parser.Term.instBinder then (⟨b.raw[1][0]⟩, ⟨b.raw[2]⟩) else (⟨b.raw[1][0]⟩, ⟨b.raw[2][1]⟩)

def textOfBinder (b : Binder) : CommandElabM String := do
  -- What the author wrote in Lean can have several names in it.
  if (b.raw.getPos? (canonicalOnly := true)).isSome then return ((b.raw.unsetTrailing.reprint).getD "").trimAscii.toString
  let (x, type) := nameAndType b
  let inside := s!"{x.getId} : {← textOf type}"
  let isAutomatic := b.raw.isOfKind ``Lean.Parser.Term.explicitBinder && b.raw[3].getNumArgs > 0
  return if isAutomatic then s!"({inside} := by grind)" else if b.raw.isOfKind ``Lean.Parser.Term.explicitBinder then s!"({inside})"
    else if b.raw.isOfKind ``Lean.Parser.Term.instBinder then s!"[{inside}]" else s!"\{{inside}}"

/-! ## What a sentence defines -/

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
"is a bijection", and also where `a` was there before: "a, b, and c form a triangle". -/
private def formOf (params words : List String) : String :=
  " ".intercalate (go [] words)
where
  /-- `before` has the last word first. -/
  go (before : List String) : List String → List String
    | [] => []
    | w :: rest =>
      let isArticle := (w == "a" || w == "an") && (before.head?.any ["is", "are"].contains || before.contains w) &&
        rest.head?.any (!params.contains ·)
      (if params.contains w && !isArticle then s!"\{{w}}" else w) :: go (w :: before) rest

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

/-- A word as it is compared with a title: "evenly-even", "evenlyEven" and "Evenly evens" are the same. -/
private def plainWords (words : List String) : List String :=
  words.flatMap fun w => Id.run do
    let mut parts := #[""]
    let mut before := ' '
    for c in w.toList do
      if c == '-' || c == '_' || (c.isUpper && before.isLower) then parts := parts.push ""
      if c != '-' && c != '_' then parts := parts.modify (parts.size - 1) (·.push c.toLower)
      before := c
    return (parts.toList.filter (!·.isEmpty)).map fun w => if w.length > 3 && w.endsWith "s" && !w.endsWith "ss" then (w.dropEnd 1).toString else w

/-- The words of a definition without the objects -/
private def meaningful (params words : List String) : List String :=
  -- "and" in "a, b, and c"
  let words := (words.zip (words.drop 1 ++ [""])).filterMap fun (w, next) => if ["and", "or"].contains w && params.contains next then none else some w
  let small := ["a", "an", "the", "is", "are", ",", "called"] ++ if words.any ["is", "are"].contains then [] else ["form", "forms"]
  words.filter fun w => !params.contains w && !small.contains w.toLower

/-- Words that a title leaves out: "divisor" for "d is a divisor of n" and "evenly even" for "n is an evenly even number" -/
private def isLeftOut (word : String) : Bool :=
  ["to", "of", "by", "for", "with", "on", "in", "from", "between", "number", "integer", "set"].contains word

/-- "n is even precisely if …", "n is clearly even if …" and "n is even and good if …" would all define a longer word than their author thinks, and "even"
would go on to mean what a library says. No list of such words is ever complete. But an author who does mean a longer word, such as "primitive Pythagorean
triple", has said so in the title. A phrase without a title has its words in quotation marks then. -/
private def saysWhatTitleSays (env : Environment) (title params said : List String) : Bool := Id.run do
  -- "congruent to r modulo b" is a known word as a whole. That gives it another meaning, and whoever uses it is asked which one is meant.
  let phrase := ((said.dropWhile (!["is", "are"].contains ·)).drop 1).filter (!["a", "an", "the", "called"].contains ·)
  let isWhole := [WordClass.adjective, .noun].any fun c =>
    !(conceptsSaid env (phrase.foldl (init := c.key) fun key w => if params.contains w then nextSlot key else nextWord key w)).isEmpty
  let before := said.takeWhile (!["is", "are"].contains ·)
  if isWhole && before.all fun w => params.contains w || [",", "and", "an", "a"].contains w.toLower then return true
  let said := meaningful params said
  let named := plainWords title
  if (plainWords said).length < 2 || (plainWords said).all named.contains then return true
  let isKnown (words : List String) : Bool :=
    !(findByPhrase env (" ".intercalate words)).isEmpty ||
      -- Also the beginning of one, as "divides" is of "divides m"
      [WordClass.adjective, .noun, .verb].any fun c => (getConcepts env).nodes.contains (words.foldl nextWord c.key)
  let words := (said.flatMap (·.splitOn "-")).map (·.toLower)
  let main := (plainWords said).filter (!isLeftOut ·)
  -- "even for m" is a longer word than "even", and "divisor of m" is none.
  if main.all named.contains && (main.length == words.length || !isKnown main || isKnown words) then return true
  -- "an upper bound of S", where "upper bound" is known
  if isKnown (if words.getLast? == some "of" then words.dropLast else words) then return true
  for i in List.range words.length do
    for n in List.range (words.length - i) do
      let part := (words.drop i).take (n + 1)
      if part.length < words.length && (isKnown part || isKnown (plainWords part)) then return false
  return true

/-- What a sentence defines, or `none` if the body is written in Lean. `title` has the words that the author calls it by. -/
private def readDefinition? (body : Syntax) (binders : Array Binder) (title : List String) : CommandElabM (Option Defined) := do
  let params := explicitNames binders
  let words := definedWords body
  if let some x := words.find? fun w => w.length == 1 && w != "a" && (w != "A" || params.contains w) && !params.contains w && (applied? params words).isNone then
    throwErrorAt body "nothing says what '{x}' is. Start with a line such as 'Let {x} be an integer.'"
  -- What is defined would be "even only" or "always even", and "even" would go on to mean what it means in a library.
  if words.getLast? == some "only" then throwErrorAt body "a definition says 'if' or 'if and only if', and not 'only if'"
  let next := (words.dropWhile (!["is", "are"].contains ·)).drop 1
  if let some w := next.head?.filter ["only", "then", "always", "also", "just", "simply", "never", "said", "thus", "hence", "therefore", "really", "truly", "indeed", "considered", "exactly", "precisely"].contains then
    throwErrorAt body "'{w}' would be a part of the word that is defined. Leave it out: 'We say that n is even if …'"
  if body.isOfKind ``ddbSay && !saysWhatTitleSays (← getEnv) title params words then
    let said := " ".intercalate (meaningful params words)
    -- Not an error: whoever has the definition from Lean, with a name of its own, means just this.
    logWarningAt body m!"This defines '{said}', and a part of that has a meaning already, which it keeps. If '{said}' is meant, \
      {if title.isEmpty then m!"write its words in quotation marks: 'distill phrase \"{formOf params words}\" …'" else m!"make it the title of the definition"}, and otherwise put \
      only the new word before 'if'"
  if (words.filter ["is", "are"].contains).length > 1 then
    throwErrorAt body "define one word at a time, and put what it means after 'if'"
  -- The full stop comes last.
  let said := body[body.getNumArgs - 2]
  let proposition : CommandElabM Term := runTermElabM fun _ => Term.withAutoBoundImplicit <|
    Term.elabBinders binders fun _ => distillPropToTerm said (unsaid := .fixed)
  let prop ← `(Prop)
  if body.isOfKind ``ddbSay then
    return some { form? := some (none, formOf params words), binders, type? := prop, value := .inl (← proposition) }
  if body.isOfKind ``ddbWriteIf then return some { binders, type? := prop, value := .inl (← proposition) }
  if body.isOfKind ``ddbWriteFor then return some { binders, value := .inl (valued ⟨said⟩) }
  if body.isOfKind ``ddbMean then
    let some name := applied? params words | throwErrorAt body
      "'to mean' is for a formula such as 'Even n'. With words, write 'We say that n is even if …'"
    return some { name? := name, binders, type? := prop, value := .inl (← proposition) }
  if body.isOfKind ``ddbDefine then
    if let some name := applied? params words then
      return some { name? := name, binders, value := .inl (valued ⟨said⟩) }
    let "the" :: words := words | throwErrorAt body
      "say what is defined, as in 'the square of n' or 'sq n'"
    return some { form? := some (some WordClass.operation, formOf params words), binders, value := .inl (valued ⟨said⟩) }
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

/-- "an integer x" as "Let an integer x." -/
def introductionOf (objects : Syntax) : Syntax := mkNode ``dsLet #[mkAtom "Let ", objects, mkAtom "."]

/-- "A group G is called abelian if …" as "Let G be a group. We say that G is abelian if …" -/
private def withSubjectAbove (body : Syntax) : CommandElabM (Array Syntax × Syntax) := do
  if body.isOfKind ``ddbPlain then
    let n := body.getNumArgs
    -- "n is called even if …"
    let words := body[n - 5].getArgs.filter fun w => !((w.reprint.getD "").trimAscii.toString == "called")
    return (#[], mkNode ``ddbSay #[mkAtom "We ", mkAtom "say ", mkNullNode, mkNullNode words, body[n - 4], body[n - 3], body[n - 2], body[n - 1]])
  unless body.isOfKind ``ddbCalled do return (#[], body)
  let line := introductionOf body[1]
  let d ← liftTermElabM (introduced #[] body[1])
  let #[x] := d.names | throwErrorAt body[1] "name one object, as in 'a group G'"
  -- What is defined has a meaning for every object of its kind, so what is only true for some belongs to the meaning.
  unless d.conditions.isEmpty do
    throwErrorAt body[1] "say only what kind of object this is, as in 'an integer n', and put the rest after 'if': 'An integer n is … if n > 0 and …'"
  -- "called" can be missing.
  let n := body.getNumArgs
  let word (s : String) := mkNode ``definedWord #[.ident (.fromRef x) s.toRawSubstring (.mkSimple s) []]
  return (#[line], mkNode ``ddbSay #[mkAtom "We ", mkAtom "say ", mkNullNode, mkNullNode (#[word (toString x.getId), word "is"] ++ body[n - 5].getArgs),
    body[n - 4], body[n - 3], body[n - 2], body[n - 1]])

/-- In "a and b commute", nobody says which group `a` and `b` are in, since they say it themselves. So it is an implicit argument in Lean. -/
private def withImplicit (binders : Array Binder) (form : String) : CommandElabM (Array Binder) := do
  let isSaid (x : Name) := (form.splitOn s!"\{{x.eraseMacroScopes}}").length > 1
  let follows ← runTermElabM fun _ => Term.withAutoBoundImplicit <| Term.elabBinders binders fun xs => xs.filterMapM fun x => do
    let d ← x.fvarId!.getDecl
    if !d.binderInfo.isExplicit || isSaid d.userName then return none
    let isKnown ← xs.anyM fun y => do
      let e ← y.fvarId!.getDecl
      return e.binderInfo.isExplicit && isSaid e.userName && (← instantiateMVars e.type).containsFVar x.fvarId!
    return if isKnown then some d.userName else none
  binders.mapM fun b => do
    if !b.raw.isOfKind ``Lean.Parser.Term.explicitBinder || b.raw[1].getNumArgs != 1 then return b
    let (x, type) := nameAndType b
    if follows.contains x.getId then `(bracketedBinder| {$x : $type}) else return b

/-- "Let b be a positive integer": whoever uses the words does not say why `b` is positive, so Lean has to find it. That goes after all objects, since
Lean can only leave out the last arguments. -/
private def withConditions (binders : Array Binder) : CommandElabM (Array Binder) := do
  let conditions ← runTermElabM fun _ => Term.withAutoBoundImplicit <| Term.elabBinders binders fun xs => xs.filterMapM fun x => do
    let d ← x.fvarId!.getDecl
    if ← isProp d.type then return some d.userName else return none
  let isCondition (b : Binder) := b.raw.isOfKind ``Lean.Parser.Term.explicitBinder && b.raw[1].getNumArgs == 1 &&
    conditions.contains (nameAndType b).1.getId
  let found ← (binders.filter isCondition).mapM fun b => do
    let (x, type) := nameAndType b
    `(bracketedBinder| ($x : $type := by grind))
  return binders.filter (!isCondition ·) ++ found

/-! ## How it is written, and what else it is called -/

/-- "We say that A is a proper subset of B, and write A ⊊ B, if …" as "We say that A is a proper subset of B if …", and how it is written -/
private def withoutWritten (body : Syntax) : Syntax × Option Syntax :=
  let parts := body.getArgs
  if body.isOfKind ``ddbSayAndWrite then
    (mkNode ``ddbSay #[parts[0]!, parts[1]!, parts[2]!, parts[3]!, mkNullNode, mkAtom "if ", parts[10]!, parts[11]!], parts[7]!)
  else if body.isOfKind ``ddbDefineAndWrite then
    (mkNode ``ddbDefine #[parts[0]!, parts[1]!, parts[2]!, parts[7]!, parts[8]!, parts[9]!, parts[10]!], parts[5]!)
  else if body.isOfKind ``ddbWriteIf || body.isOfKind ``ddbWriteFor then (body, parts[2]!)
  else (body, none)

/-- A part of something that is written: an object, or the signs between two of them -/
private inductive WrittenPart where
  | object (name : String)
  | signs (text : String)
  deriving BEq, Inhabited

/-- `A ⊊ B` is `A`, ` ⊊ ` and `B`. What stands alone in round brackets, as in `𝒫(A)`, needs none for Lean. -/
private def partsOfWritten (params : List String) (written : String) : List WrittenPart := Id.run do
  let mut out : List WrittenPart := []
  let mut signs := ""
  let mut left := written.toList
  while !left.isEmpty do
    let word := left.takeWhile isIdRest
    let name := String.ofList word
    if word.isEmpty || !isIdFirst word.head! then
      signs := signs.push left.head!; left := left.tail
    else
      left := left.drop word.length
      if params.contains name then
        if signs.endsWith "(" && left.head? == some ')' then
          signs := (signs.dropEnd 1).toString
          left := left.tail
        if !signs.isEmpty then out := .signs signs :: out
        out := .object name :: out; signs := ""
      else signs := signs ++ name
  if !signs.trimAscii.isEmpty then out := .signs signs :: out
  return out.reverse

/-- Say how the definition `name` is written. If the signs are those of an operation that other types have, too, such as `∪`, this one gets it, and otherwise they are
new. Gives back the commands for that in Lean, where `shortName` is its name. -/
private def elabWritten (stx : Syntax) (shortName name : Name) (binders : Array Binder) : CommandElabM (Array String) := withRef stx do
  let .atom _ written := stx | return #[]
  let params := explicitNames binders
  let parts := partsOfWritten params written
  let objects := parts.filterMap fun (p : WrittenPart) => match p with | .object x => some x | _ => none
  unless objects.length == params.length && params.all objects.contains do
    throwErrorAt stx "'{written}' has to mention {if params.length == 1 then "" else "each of "}{" and ".intercalate params}{if params.length == 1 then "" else ","} once"
  let signs := parts.filterMap fun (p : WrittenPart) => match p with | .signs x => some x.trimAscii.toString | _ => none
  if signs.isEmpty then throwErrorAt stx "'{written}' has no sign of its own"
  let command (c : String) : CommandElabM Unit := elabCommandString stx c
  let inLean (c : String) := c.replace name.toString shortName.toString
  -- `∪` is known, and nothing says what it is for these objects.
  if let .ok term := Parser.runParserCategory (← getEnv) `term written then
    let operation? ← runTermElabM fun _ => Term.withAutoBoundImplicit <| Term.elabBinders binders fun xs => do
      try
        let applied ← instantiateMVars (← withTheReader Term.Context ({ · with ignoreTCFailures := true }) <| Term.withoutErrToSorry <| Term.elabTerm (madeAt stx term) none)
        let some cls ← classOfOperation? applied | return none
        unless (applied.getAppArgs.filter xs.contains) == xs.filter fun x => applied.getAppArgs.contains x do return none
        let some head := applied.getAppFn.constName? | return none
        let text ← ppExpr cls
        return some (head, " ".intercalate ((text.pretty 100000).split Char.isWhitespace |>.toStringList.filter (!·.isEmpty)))
      catch _ => return none
    let some (head, cls) := operation? | throwErrorAt stx "'{written}' has a meaning already. Write it in another way"
    let commands := #[s!"instance : {cls} := ⟨{name}⟩", s!"attribute [distill_unfold {head}] {name}"]
    for c in commands do command c
    return commands.map inLean
  let level (sign : String) : Nat :=
    if ["∈", "∉", "⊆", "⊂", "⊊", "⊏", "⊑", "≺", "≼", "≤", "≥", "∣", "<", ">", "~", "≈", "≡", "∼"].contains sign then 50 else if ["∩", "*", "×", "\\", "∘"].contains sign then 70 else 65
  let quoted (x : String) := s!"\"{x.replace "\\" "\\\\"}\""
  let (pattern, strength, fixity) := match parts with
    | [.object a, .signs sign, .object b] =>
      let n := level sign.trimAscii.toString
      (s!"{a}:{n + 1} {quoted s!" {sign.trimAscii} "} {b}:{n + 1}", toString n, "infix")
    | parts =>
      let shown := parts.map fun (p : WrittenPart) => match p with | .object x => s!"{x}:max" | .signs x => quoted x
      (" ".intercalate shown, "max", if parts.head? matches some (.signs _) then "prefix" else "postfix")
  let c := s!"notation:{strength} {pattern} => {name} {" ".intercalate params}"
  command c
  if let [sign] := signs then liftCoreM (registerDistillNotation name sign none fixity ((strength.toNat?).getD 1024) (some name))
  return #[inLean c]

/-- The words in "We may also say that A is a strict subset of B, or that A is strictly contained in B." and "We may also call it the product of A and B." -/
private def elabOtherWords (clause : Syntax) (binders : Array Binder) (register : Option WordClass → String → TermElabM Unit) : CommandElabM Unit := do
  let isCall := clause.isOfKind ``dncAlsoCall
  let params := explicitNames binders
  for said in clause[5].getSepArgs do
    let words := definedWords (mkNullNode #[said])
    let (wordClass?, words) ← if !isCall then pure (none, words) else match words with
      | "the" :: words => pure (some WordClass.operation, words)
      | _ => throwErrorAt said "say 'the', as in 'We may also call it the product of A and B.'"
    withRef said <| liftTermElabM (register wordClass? (formOf params words))

def elabDefinition (stx : Syntax) (preface : Preface) : CommandElabM Unit := onPaper <| forAuthor do
  -- Why there is no body has been said.
  if stx[8].isMissing || (stx[8].hasMissing && ![``ddbTerm, ``ddbWhere, ``ddbMatch].contains stx[8].getKind) then throwAbortCommand
  let title := extractTitlePhrase stx[2]
  let titleName ← declNameOfTitle title (preserveSingleCase := true)
  let rawBinders : Array Binder := stx[3].getArgs.map (⟨·⟩)
  let (body, written?) := withoutWritten stx[8]
  let (subject, body) ← withSubjectAbove body
  let binders := rawBinders ++ (← plainBinders (stx[4].getArgs ++ subject) (explicitBinders := true))
  let (otherWords, notationClauses) := (stx[5].getArgs ++ stx[7].getArgs ++ stx[9].getArgs).partition fun c => c.isOfKind ``dncAlsoSay || c.isOfKind ``dncAlsoCall
  let returnType? : Option Term := if stx[6].getNumArgs >= 2 then some ⟨stx[6][1]⟩ else none
  if let some word := body.find? fun s => s.isOfKind ``definedWord && (s.reprint.getD "").trimAscii.toString.toLower == "not" then
    throwErrorAt word "a definition says what a word means, and what is not so follows from it. Leave out 'not'"
  let named := (title ++ " " ++ ((preface.modifiers.show #[]).splitOn "-/").getLast!).split (fun (c : Char) => c.isWhitespace || ",;:()[]@\"".contains c) |>.toStringList.filter (!·.isEmpty)
  let english? ← readDefinition? body binders named
  let defined ← match english? with
    | some d => match returnType?, d.type? with
      | some type, some _ => throwErrorAt type "the sentence says already what kind of thing this is. Leave out '{type}'"
      | type?, _ => do
        let binders ← match d.form? with
          | some (_, form) => withConditions (← withImplicit d.binders form)
          | none => pure d.binders
        pure { d with type? := type? <|> d.type?, binders }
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
  elabWhole cmd
  let some info := definedAs? (← getEnv) fullName | return
  checkSymbols stx (info.value?.getD info.type)
  -- "if n = 4 * k for some integer k and n > 0": this can be another `n`.
  unless english?.isNone do checkNames body (info.value?.getD info.type)
  unless english?.isNone do
    let introduced := binders.flatMap fun b => if b.raw.isOfKind ``Lean.Parser.Term.instBinder then #[] else b.raw[1].getArgs.map (·.getId)
    checkWords #[body] introduced info.type
    -- "the lower set of n is {m | m < 1}" does not say what kind of number `m` is.
    if let .inl value := defined.value then
      let isClaim ← runTermElabM fun _ => forallTelescope info.type fun _ t => return t.isProp
      let claim ← if isClaim then pure value else match defined.type? with
        | some type => `(($value : $type) = ($value : $type))
        -- "The small set is {1, 2}": nothing in it has a name, and what is defined is still a set of some numbers.
        | none => `(∀ $(mkIdent definedName):ident, $(mkIdent definedName) = $value)
      runTermElabM fun _ => askForNumbers (mkNullNode (stx[4].getArgs ++ subject ++ #[body])) binders claim
        (let said := info.value?.getD info.type; if isClaim || defined.type?.isSome then said else .forallE definedName info.type.getForallBody said .default)
  if let some (wordClass?, form) := defined.form? then
    withRef body <| liftTermElabM (registerConceptOf wordClass? form fullName)
  for clause in otherWords do elabOtherWords clause binders (registerConceptOf · · fullName)
  -- "even" is already its name, so `Even` is not needed as another one.
  if title != shortName.toString || (findByDecl? (← getEnv) fullName).isNone then
    liftCoreM (registerName fullName title (some .definition))
  let notLines ← elabNotationClauses shortName fullName notationClauses
  let alone ← getEnv
  let notLines := notLines ++ (← written?.elim (pure #[]) (elabWritten · shortName fullName binders))
  if let some fullSpan := mkRpcSpan? (← getFileMap) (preface.start?.getD stx) stx then
    let names := if title == shortName.toString && defined.form?.isSome then [] else [s!"distill_name {title}"]
    let attributes := names ++ conceptAttributes (← getEnv) fullName
    let whole (text : String) := "\n".intercalate ([preface.modifiers.show attributes.toArray ++ text] ++ notLines.toList)
    -- A definition that is written in Lean stays as it is.
    let text (s : Syntax) := (s.unsetTrailing.reprint.getD "").trimAscii.toString
    let oneLine (s : String) := " ".intercalate ((s.split Char.isWhitespace).toStringList.filter (!·.isEmpty))
    let written : CommandElabM String := do
      let head := " ".intercalate <| ["def", toString shortName] ++ (← binders.toList.mapM textOfBinder) ++
        (returnType?.map fun type => s!": {oneLine (text type)}").toList
      return head ++ (if body.isOfKind ``ddbDefinedAs then s!" := {text body[2]}"
        else if body.isOfKind ``ddbMatch then s!"\n  {text body}" else s!" {text body}")
    let ways := (if english?.isSome then [] else [return whole (← textOfKept (← written))]) ++
      ([(fun o => o)] ++ moreTypes ++ [allArguments]).map fun options => return whole (← leanText shortName { defined with binders } options)
    let leanText ← if (← get).messages.hasErrors then pure ⟨.pure none⟩ else
      -- "We write A ∪ B for …" makes an instance, too.
      let now ← getEnv
      let others := if written?.isNone then #[] else (addedTo alone now).filter (!·.isInternal)
      Faithful.later? before fullName preface.modifiers ways others
    let metaVal : DistillDeclMeta := {
      declName := fullName, headerOrigin := .english, headerSpan := fullSpan, role? := some "definition", leanText }
    pushInfoLeaf (.ofCustomInfo { stx, value := Dynamic.mk metaVal })

/-- Command elaborator for `distill def <title> ...`, supporting term bodies, `defined as`,
pattern-matching equations, and inline notation/LaTeX clauses. -/
@[command_elab distillDefCmd]
def elabDistillDef : CommandElab := fun stx => elabDefinition stx {}

/-- What the words of a `distill phrase` command are for. -/
private def readWords (stx : Syntax) : CommandElabM (Option WordClass × String × Expr × List Name × Array Binder) := do
  let binders ← plainBinders stx[2].getArgs (explicitBinders := true)
  let some { form? := some (wordClass?, form), binders, value := .inl value, .. } ← readDefinition? stx[3] binders []
    | throwErrorAt stx[3] "expected a sentence such as 'We say that a and b are coprime if …'"
  let (value, levelParams) ← runTermElabM fun _ => Term.withoutErrToSorry <|
    Term.withAutoBoundImplicit <| Term.elabBinders binders fun xs => do
      let value ← Term.elabTerm value none
      Term.synthesizeSyntheticMVarsNoPostponing
      let xs ← Term.addAutoBoundImplicits xs none
      let value ← Term.levelMVarToParam (← instantiateMVars (← mkLambdaFVars xs (← instantiateMVars value)))
      return (value, (collectLevelParams {} value).params.toList)
  return (wordClass?, form, value, levelParams, binders)

/-- `distill phrase` and the like with a sentence: words for something that Lean can already say. -/
@[command_elab distillWordsCmd]
def elabDistillWords : CommandElab := fun stx => do
  let (wordClass?, form, value, levelParams, binders) ← readWords stx
  withRef stx[3] <| liftTermElabM (registerConcept wordClass? form none value levelParams)
  for clause in stx[4].getArgs do
    unless clause.isOfKind ``dncAlsoSay || clause.isOfKind ``dncAlsoCall do
      throwErrorAt clause "only other words can follow here, as in 'We may also say that …'"
    elabOtherWords clause binders (registerConcept · · none value levelParams)

/-- What a `distill phrase` command says that its words mean. -/
def valueOfWords (stx : Syntax) : CommandElabM Expr := return (← readWords stx).2.2.1

def elabStructureLike (stx : Syntax) (preface : Preface) : CommandElabM Unit := do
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
  let binderParts ← allBinders.toList.mapM textOfBinder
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
      String.intercalate "\n" ([preface.modifiers.show #[s!"distill_name {title}"] ++ (← textOfKept src)] ++ notLines.toList)
    let metaVal : DistillDeclMeta := {
      declName := fullName, headerOrigin := .english, headerSpan := fullSpan, role? := some "structure"
      leanText := ← Faithful.later? before fullName preface.modifiers [return leanFull] }
    pushInfoLeaf (.ofCustomInfo { stx, value := Dynamic.mk metaVal })

/-- Command elaborator for `distill structure <title> ... where ...`. -/
@[command_elab distillStructureCmd]
def elabDistillStructure : CommandElab := fun stx => elabStructureLike stx {}

def elabInductiveLike (stx : Syntax) (preface : Preface) : CommandElabM Unit := do
  let title := extractTitlePhrase stx[2]
  let shortName ← preface.name?.getDM (declNameOfTitle title (preserveSingleCase := true))
  let fullName := (← getCurrNamespace) ++ shortName
  let rawBinders : Array (TSyntax `Lean.Parser.Term.bracketedBinder) := stx[3].getArgs.map (⟨·⟩)
  let stmtBinders ← plainBinders stx[4].getArgs (explicitBinders := false)
  let allBinders := rawBinders ++ stmtBinders
  let binderParts ← allBinders.toList.mapM textOfBinder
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
      String.intercalate "\n" ([preface.modifiers.show #[s!"distill_name {title}"] ++ (← textOfKept src)] ++ notLines.toList)
    let metaVal : DistillDeclMeta := {
      declName := fullName, headerOrigin := .english, headerSpan := fullSpan, role? := some "inductive"
      leanText := ← Faithful.later? before fullName preface.modifiers [return leanFull] }
    pushInfoLeaf (.ofCustomInfo { stx, value := Dynamic.mk metaVal })

/-- Command elaborator for `distill inductive <title> ... where ...`. -/
@[command_elab distillInductiveCmd]
def elabDistillInductive : CommandElab := fun stx => elabInductiveLike stx {}

/-! ## What other definitions are made with -/

/-- Declare what `src` says, and record what it is in Lean. -/
def declareSaid (stx : Syntax) (preface : Preface) (fullName : Name) (title : String) (kind : ConceptKind) (role src : String)
    (othersBefore : Array String := #[]) (after : Array String := #[]) : CommandElabM Unit := do
  let before ← getEnv
  for other in othersBefore do elabCommandString stx other
  if (← get).messages.hasErrors then return
  -- Those that somebody can use, and not what Lean makes of them.
  let addedSince (old : Environment) : CommandElabM (Array Name) := do
    let keep (names : Array Name) (n : Name) (_ : ConstantInfo) := if old.contains n || n.isInternal then names else names.push n
    return (← getEnv).constants.foldStage2 keep #[]
  let others ← addedSince before
  elabCommandString stx (preface.modifiers.show ++ src)
  if (← get).messages.hasErrors || !(← getEnv).contains fullName then return
  liftCoreM (registerName fullName title (some kind))
  let declared ← getEnv
  for other in after do elabCommandString stx other
  if (← get).messages.hasErrors then return
  let others := others ++ (← addedSince declared)
  -- For whoever asks later what this is
  if stx.isOfKind `Distill.English.distillTextbook then
    modifyEnv (writtenDefinitionExt.addEntry · (fullName, markFormulas before (← getFileMap).source stx[4]))
  if let some fullSpan := mkRpcSpan? (← getFileMap) (preface.start?.getD stx) stx then
    let metaVal : DistillDeclMeta := {
      declName := fullName, headerOrigin := .english, headerSpan := fullSpan, role? := some role
      leanText := ← Faithful.later? before fullName preface.modifiers ((id :: moreTypes ++ [allArguments]).map fun options =>
        return String.join (← othersBefore.toList.mapM fun other => return (← textOfKept other options) ++ "\n\n") ++
          preface.modifiers.show #[s!"distill_name {title}"] ++ (← textOfKept src options) ++
          String.join (← after.toList.mapM fun other => return "\n\n" ++ (← textOfKept other options))) others }
    pushInfoLeaf (.ofCustomInfo { stx, value := Dynamic.mk metaVal })

/-! ## Operations of a type -/

def elabInstanceSaid (stx : Syntax) (preface : Preface) : CommandElabM Unit := onPaper <| forAuthor do
  let binders ← plainBinders stx[3].getArgs (explicitBinders := true)
  let (written, meaning) := (stx[6], stx[8])
  let isElement := written.getArgs[0]?.any fun s => s.isAtom && s.getAtomVal.trimAscii.toString == "the"
  let operation : Term := ⟨if written.isOfKind groupKind then written[0] else written⟩
  -- What is defined is compared with the objects of the lines above, all of them, so nothing in it is left out.
  for x in written.topDown do if x.isIdent || x.isOfKind numLitKind then recordUse x
  let isClaim := (meaning.find? (·.isToken "mean ")).isSome || meaning.getArgs.size > 2
  let (cls, value) ← runTermElabM fun _ =>
      Term.withAutoBoundImplicit <| Term.elabBinders binders fun xs => do
    -- There is no such operation yet, which is no mistake.
    let pending := (← getThe Term.State).pendingMVars
    let applied ← if isElement then do
        let type ← Term.elabType written[4]
        numberWithoutInstance type (written[2].isNatLit?.getD 0)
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
    return (← keep cls, ← keep (← mkLambdaFVars xs (← instantiateMVars value)))
  let name := if let some x := stx[2].getArgs[0]? then s!" {x.getId}" else ""
  let src := s!"instance{name} : {← textOf cls} := ⟨{← textOf value}⟩"
  if let some x := stx[2].getArgs[0]? then recordUse x
  let before ← getEnv
  elabCommandString stx (preface.modifiers.show ++ src)
  if (← get).messages.hasErrors then return
  let some name := (declaredHere (← getEnv)).find? fun n => !before.contains n && Meta.isInstanceCore before n == false | return
  let some name := if Meta.isInstanceCore (← getEnv) name then some name else none | return
  if let some fullSpan := mkRpcSpan? (← getFileMap) (preface.start?.getD stx) stx then
    let metaVal : DistillDeclMeta := {
      declName := name, headerOrigin := .english, headerSpan := fullSpan, role? := some "instance"
      leanText := ← Faithful.later? before name preface.modifiers <| (id :: moreTypes ++ [allArguments]).map fun options =>
        return preface.modifiers.show ++ (← textOfKept src options) }
    pushInfoLeaf (.ofCustomInfo { stx, value := Dynamic.mk metaVal })

/-- Command elaborator for `distill instance`. -/
@[command_elab distillInstanceCmd]
def elabDistillInstance : CommandElab := fun stx => elabInstanceSaid stx {}

end Distill.English
