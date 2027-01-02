import Distill.Informalize.Render
import Distill.Informalize.Members
import Distill.Core.Operations

/-!
# Definitions in English

Says a Lean definition with the sentences that `Distill.English.Definitions` reads: "Let n be an
integer. We say that n is even if there exists k such that n = 2 * k." A definition that would not
be read back as the same one is shown as Lean.
-/

namespace Distill.Informalize

open Lean Meta Distill.Core

/-- `n + 2` for `n.succ.succ`. -/
private partial def plusOnes (e : Expr) : Expr :=
  e.replace fun e => do
    let (base, count) := peel e 0
    if count == 0 then none else some (mkNatAdd (plusOnes base) (mkNatLit count))
where peel (e : Expr) (count : Nat) : Expr × Nat :=
  match e with
  | .app (.const ``Nat.succ _) n => peel n (count + 1)
  | _ => (e, count)

/-- "f 0 = 1 and f (n + 1) = (n + 1) * f n", for a function of one argument. -/
private def sayRecursion? (declName : Name) (name : Phrase) (type : Expr) : MetaM (Option Phrase) := do
  let .forallE _ domain codomain _ := type | return none
  if codomain.hasLooseBVars || codomain.isForall then return none
  let some equations ← getEqnsFor? declName | return none
  let equations ← equations.mapM fun eqn => do
    forallTelescope (← getConstInfo eqn).type fun xs equation => do
      -- "if n is not 0" has no place in such an equation.
      if ← xs.anyM fun x => do isProp (← inferType x) then return none
      withLCtx (← withReadableNames (← getLCtx)) (← getLocalInstances) do some <$> formulaPhrase (plusOnes equation)
  let some equations := equations.mapM id | return none
  if equations.isEmpty || equations.any (·.source.contains '\n') then return none
  return say "We define a function {f} from {A} to {B} by {equations}." [("f", name),
    ("A", ← formulaPhrase domain), ("B", ← formulaPhrase codomain), ("equations", listPhrases equations.toList)]

/-- The sentences make explicit parameters, and let Lean find the types. So they cannot introduce these. -/
private def cannotIntroduce (fvars : Array Expr) (inaccessible : Array FVarId) (conditions : Array Expr := #[]) : MetaM Bool :=
  fvars.anyM fun x => do
    if conditions.contains x then return false
    let d ← x.fvarId!.getDecl
    return (d.type.isSort && !d.type.isProp) == d.binderInfo.isExplicit || d.binderInfo.isInstImplicit ||
      (← isProp d.type) || inaccessible.contains d.fvarId

/-- A proposition that says what something means. -/
private def sayClaim (body : Expr) : MetaM Phrase := do
  let claim ← sayProp body
  if claim.hasWords then return claim else formulaPhrase body (← ppClaim body)

/-- What commands below a definition have given to it: the words of `distill adjective Even "even"`, and the operation of a class, such as `⊆`, that an instance makes of it.
A textbook has all of that in the definition. -/
structure Below where
  env : Environment
  operation? : Option Name := none
  /-- The words that the commands right below it give to it, in their order. Then everything together is one definition, and its sentences are what Distill reads. -/
  words? : Option (Array Concept) := none

/-- `A ⊆ B` for `Set.Subset A B`, if an instance below makes that of it -/
private def operationFor? (below : Below) (self : Expr) (explicit : Array Expr) : MetaM (Option Expr) := do
  -- `A ⊆ B` is the operation of the class for the arguments that are written, and of the type that this has.
  below.operation?.bindM fun c => observing? do
    let f ← mkConstWithFreshMVarLevels c
    let (xs, kinds, type) ← forallMetaTelescopeReducing (← inferType f)
    let places := (xs.zip kinds).filterMap fun (x, kind) => if kind.isExplicit then some x else none
    unless places.size == explicit.size && (← (places.zip explicit).allM fun (x, arg) => isDefEq x arg) && (← isDefEq type (← inferType self)) do failure
    for (x, kind) in xs.zip kinds do if kind.isInstImplicit then unless ← isDefEq x (← synthInstance (← instantiateMVars (← inferType x))) do failure
    let e ← instantiateMVars (mkAppN f xs)
    if e.hasExprMVar then failure else return e

/-- "A is a subset of B" and "A ⊆ B" for `Set.Subset A B`, if that is how it is said and written below. `isWritten` if there is a notation for it. -/
private def saidBelow (below : Below) (self : Expr) (explicit : Array Expr) (isWritten : Bool) : MetaM (Option Phrase × Option Phrase) := withEnv below.env do
  let operation? ← operationFor? below self explicit
  let forms := #[self] ++ operation?.toArray
  -- The first words that the commands below give to it
  let isClaim ← isProp self
  let given? ← (below.words?.getD #[]).findSomeM? fun c => forms.findSomeM? fun e => do
    let some said ← c.saidOf? e | return none
    return some (← if isClaim then said.claim else pure ("the " ++ said.one))
  let words? ← if given?.isSome then pure given? else forms.findSomeM? fun e => do
    if ← isProp e then
      let words ← sayProp e
      return if words.hasWords then some words else none
    return (← conceptOf? e [.value]).map ("the " ++ ·.one)
  -- A notation or a template for LaTeX does not show the name that Lean has for it.
  let written ← withOptions (·.setBool `pp.fieldNotation.generalized false) (formulaPhrase forms.back!)
  let name := (self.getAppFn.constName?.map (·.getString!)).getD ""
  let showsName := written.text.any fun
    | .math source latex? => (latex?.getD source).contains name
    | _ => false
  return (words?, if isWritten || !showsName then some written else none)

private def namesIn (text : String) : List String := ((text.split fun c => !(c.isAlphanum || c == '_' || c == '\'')).toStringList).filter (!·.isEmpty)

/-- "We may also say that P, that Q, or that R." and "We may also call it the product of A and B." -/
private def otherWords? (isClaim : Bool) (said : Array Phrase) : Option Phrase := do
  let last ← said.back?
  let that (p : Phrase) := if isClaim then "that " ++ p else p
  let all := said.pop.foldr (init := if said.size > 1 then "or " ++ that last else that last) fun p rest => that p ++ ", " ++ rest
  return if isClaim then say "We may also say {all}." [("all", all)] else say "We may also call it {all}." [("all", all)]

/-- "We may also say that A is a strict subset of B, or that A is strictly contained in B.", with the words that are not in the definition itself -/
private def sayOtherWords? (below : Below) (concepts : Array Concept) (self : Expr) (explicit : Array Expr) (words? : Option Phrase) : MetaM (Option Phrase) := withEnv below.env do
  let forms := #[self] ++ (← operationFor? below self explicit).toArray
  let isClaim ← isProp self
  let mut said : Array Phrase := #[]
  for c in concepts do
    let some one ← forms.findSomeM? fun e => c.saidOf? e | continue
    let phrase ← if isClaim then one.claim else pure ("the " ++ one.one)
    -- "the image of A" is short for "the image of A under f", which has been said.
    unless ← explicit.allM fun x => return namesIn phrase.source |>.contains (← x.fvarId!.getUserName).toString do continue
    unless (words?.toArray ++ said).any (·.source == phrase.source) do said := said.push phrase
  return otherWords? isClaim said

/-- A definition in sentences, if they say all of it. The second part is whether they also say what
Lean calls it, as "We define sq n to be n * n." does. The third one is whether Distill reads them as the same definition. What is only known `below` it is for the reader: the text
that Distill reads is the definition alone. -/
def sayDefinition? (declName : Name) (localName : String) (value : Expr) (below? : Option Below := none) (isWritten : Bool := false) :
    MetaM (Option (Array Phrase × Bool × Bool)) := do
  let env ← getEnv
  let info ← getConstInfo declName
  let isCompiled := value.getUsedConstants.any fun c =>
    isAuxRecursor env c || isRecCore env c || isMatcherCore env c
  if isCompiled then return (← sayRecursion? declName (mathPhrase localName) info.type).map (#[·], true, true)
  lambdaTelescope (withoutDefaults value) fun fvars body => withShownNames fvars fun inaccessible => do
    -- "b is positive": whoever uses the words does not say why, and Lean finds it. See `English.withConditions`.
    let isFoundByLean ← forallTelescope info.type fun xs _ => xs.mapM fun x => return (← x.fvarId!.getType).isAppOf ``autoParam
    let conditions := (fvars.zip isFoundByLean).filterMap fun (x, isFound) => if isFound then some x else none
    if ← cannotIntroduce fvars inaccessible conditions then return none
    let says ← withReducible (whnfR (← inferType body))
    if says.isSort && !says.isProp || body.isLambda then return none
    let introductions ← sayIntroductions fvars inaccessible body (inOrder := true)
    let self := mkAppN (.const declName (info.levelParams.map .param)) fvars
    let explicit ← fvars.filterM fun x => return (← x.fvarId!.getDecl).binderInfo.isExplicit && !conditions.contains x
    let applied : Phrase := (mathPhrase (" ".intercalate
      (localName :: (← explicit.toList.mapM fun x => return (← x.fvarId!.getUserName).toString))))
    let applied := { applied with text := (← formulaPhrase self).text }
    let whole? := below?
    let (below?, written?) ← try (below?.elim (pure (none, none)) (saidBelow · self explicit isWritten)) catch _ => pure (none, none)
    -- With all that belongs to it, this is what Distill reads. Otherwise it is what a reader sees in the place of the definition alone.
    let inPlaceOf (sentence shown : Phrase) : Phrase := if whole?.any (·.words?.isSome) then shown else sentence.shownAs shown
    let (sentence, saysName, isRead) ← if says.isProp then
        let claim ← sayClaim body
        let words ← sayProp self
        let asBelow (sentence : Phrase) : Phrase := match below?, written? with
          | some words, some written => inPlaceOf sentence (say "We say that {it}, and write {written}, if {claim}." [("it", words), ("written", written), ("claim", claim)])
          | some words, none => inPlaceOf sentence (say "We say that {it} if {claim}." [("it", words), ("claim", claim)])
          | none, some written => inPlaceOf sentence (say "We write {written} if {claim}." [("written", written), ("claim", claim)])
          | none, none => sentence
        if words.hasWords then pure (asBelow (say "We say that {it} if {claim}." [("it", words), ("claim", claim)]), false, true)
        else pure (asBelow (say "We define {it} to mean that {claim}." [("it", applied), ("claim", claim)]), true, true)
      else
        let value ← formulaPhrase body
        if value.source.contains '\n' then return none
        let isRead ← readsAs value.source body none
        let (it, saysName) := match ← conceptOf? self [.value] with
          | some said => ("the " ++ said.one, false)
          | none => (applied, true)
        let sentence := say "We define {it} to be {value}." [("it", it), ("value", value)]
        let sentence := match below?, written? with
          | some words, some written => inPlaceOf sentence (say "We define {it}, written {written}, to be {value}." [("it", words), ("written", written), ("value", value)])
          | some words, none => inPlaceOf sentence (say "We define {it} to be {value}." [("it", words), ("value", value)])
          | none, some written => inPlaceOf sentence (say "We write {written} for {value}." [("written", written), ("value", value)])
          | none, none => sentence
        pure (sentence, saysName, isRead)
    let others? ← match whole? with
      | some whole => match whole.words? with
        | some concepts => sayOtherWords? whole concepts self explicit below?
        | none => pure none
      | none => pure none
    return some ((introductions.push sentence) ++ others?.toArray, saysName, isRead)

/-- A concept that is not about a definition, in sentences and as a command in Lean. `others` are more words for the same. -/
def sayConceptMade? (c : Concept) (others : Array Concept := #[]) : MetaM (Option (Array Phrase × Option Faithful)) := do
  if c.sense == .type then return none
  lambdaTelescope c.value fun fvars body => withShownNames fvars fun inaccessible => do
    if ← cannotIntroduce fvars inaccessible then return none
    let some said ← c.saidOf? body | return none
    let introductions ← sayIntroductions fvars inaccessible body (inOrder := true)
    let sentence ← if c.sense == .value then
        pure (say "We define the {it} to be {value}." [("it", said.one), ("value", ← formulaPhrase body)])
      else do
        -- The words for the body can be the ones that are being explained.
        let (it, claim) := (← said.claim, ← sayClaim body)
        let claim ← if claim.source == it.source then formulaPhrase body else pure claim
        pure (say "We say that {it} if {claim}." [("it", it), ("claim", claim)])
    let others ← others.filterMapM fun other => do
      let some said ← other.saidOf? body | return none
      if c.sense == .value then return some ("the " ++ said.one) else return some (← said.claim)
    let sentences := (introductions.push sentence) ++ (otherWords? (c.sense != .value) others).toArray
    let (keyword, form) := c.written
    let binders ← formatFVarBinders fvars (omitAutoTypes := true)
    let write (binders body : String) := s!"distill {keyword} \"{form}\"{binders} := {body}"
    let mut lean? : Option Faithful := none
    for options in id :: moreTypes ++ [allArguments] do
      if lean?.isNone then
        let text := write binders (← withOptions options (ppExprClean body))
        lean? ← Faithful.words? c.value text (partsOfConcept keyword form)
    return some (sentences, lean?)

private def binderNames : Expr → List Name
  | .forallE x _ b _ => x :: binderNames b
  | _ => []

/-- What a structure is, for the reader: "We say that R is an equivalence if R is reflexive, …", or
"A point consists of a real number x and a real number y." -/
private def sayStructure (title : String) (info : InductiveVal) : MetaM Phrase := do
  let some ctor := info.ctors.head? | return ""
  forallBoundedTelescope (← getConstInfo ctor).type (some info.numParams) fun params rest => do
    forallTelescope rest fun fields result => withShownNames (params ++ fields) fun inaccessible => do
      let introductions ← sayIntroductions params inaccessible result (inOrder := true)
      let mut objects : List Phrase := []
      let mut facts : List Phrase := []
      for x in fields do
        let type ← inferType x
        if ← isProp type then
          facts := facts ++ [← sayProp type]
        else
          objects := objects ++ [← sayObject (← nameOf x) type]
      let sentence ← if ← isProp result then do
          let words ← sayProp result
          -- Each condition can be long, so it is numbered.
          let numbered := facts.zipIdx.map fun (p, i) => (s!"({i + 1}) " : Phrase) ++ p
          pure (say "We say that {it} if {facts}." [("it", words), ("facts", listPhrases (if facts.length > 1 then numbered else facts))])
        else
          let such : Phrase := if facts.isEmpty then "" else " such that " ++ listPhrases facts
          let noun? := (conceptsFor (← getEnv) info.name).find? (·.sense == .type)
          let it := match noun? with
            | some noun => s!"{(indefiniteArticle noun.words).capitalize} {noun.words}"
            | none => s!"The structure {title}"
          pure (say "{title} consists of {objects}{such}."
            [("title", (it : Phrase)), ("objects", listPhrases objects), ("such", such)])
      return joinSentences (introductions.push sentence).toList

/-- "The type Tree is defined inductively. Its elements are leaf, and …" -/
private def sayInductive (title : String) (info : InductiveVal) : MetaM Phrase := do
  let isRule ← forallTelescope info.type fun _ sort => return sort.isProp
  let (start, members) ← sayMembers info
  let kind := if isRule then "" else "The type "
  return joinSentences ([(s!"{kind}{title} is defined inductively." : Phrase), start] ++ members.toList.map (·.2))

/-- The sentences for an instance that gives a type one operation, such as "We define p + q to be …". -/
def sayInstance? (declName : Name) : MetaM (Option (Array Phrase)) := do
  let some (.defnInfo info) := (← getEnv).find? declName | return none
  forallTelescope info.type fun params cls => do
    -- What it needs, such as an operation of the elements, has no sentence here.
    unless params.isEmpty do return none
    let some name := cls.getAppFn.constName? | return none
    if (onlyField? (← getEnv) name).isNone then return none
    let some value ← (do
        let made ← whnfR info.value
        let some (ctor, args) := made.getAppFn.constName?.map (·, made.getAppArgs) | return none
        unless (← getEnv).find? ctor matches some (.ctorInfo _) do return none
        return args.back? : MetaM (Option Expr)) | return none
    lambdaTelescope value fun fvars body => withShownNames fvars fun inaccessible => do
      if ← cannotIntroduce fvars inaccessible then return none
      let some operation ← operationOf? cls (← mkConstWithLevelParams declName) fvars | return none
      let introductions ← sayIntroductions fvars inaccessible body (inOrder := true)
      let isElement := fvars.isEmpty
      let it ← formulaPhrase operation
      let type ← formulaPhrase cls.getAppArgs[0]!
      -- The type is said after it.
      let it := if isElement then { it with text := (mathPhrase it.source).text } else it
      let it := if isElement then say "the element {it} of {type}" [("it", it), ("type", type)] else it
      let sentence ← if ← isProp body then
          pure (say "We define {it} to mean that {claim}." [("it", it), ("claim", ← sayClaim body)])
        else pure (say "We define {it} to be {value}." [("it", it), ("value", ← formulaPhrase body)])
      return some (introductions.push sentence)

private def formatEnglishNotationLines (nots : Array NotationEntry) : Array String :=
  nots.map fun n =>
    let sym := n.symbol.replace "\\" "\\\\"
    let lp :=
      if n.isTemplate || n.latex != deriveDefaultLatex n.symbol then s!" in LaTeX \"{n.latex}\""
      else ""
    if n.symbol.isEmpty then s!"  LaTeX \"{n.latex}\""
    else
      match n.fixity with
      | "prefix" => s!"  prefix notation \"{sym}\"{lp}"
      | "postfix" => s!"  postfix notation \"{sym}\"{lp}"
      | "constant" => s!"  symbol \"{sym}\"{lp}"
      | _ => s!"  notation \"{sym}\"{lp}"

private def formatLeanNotationLines
    (declName : Name) (nots : Array NotationEntry) : Array String := Id.run do
  let mut out : Array String := #[]
  for n in nots do
    if !n.symbol.isEmpty then
      let sym := n.symbol.replace "\\" "\\\\"
      let line :=
        match n.fixity with
        | "prefix" => s!"prefix:{n.precedence} \"{sym}\" => {declName}"
        | "postfix" => s!"postfix:{n.precedence} \"{sym}\" => {declName}"
        | "constant" => s!"notation \"{sym}\" => {declName}"
        | _ => s!"infixl:{n.precedence} \" {sym} \" => {declName}"
      out := out.push line
    if n.isTemplate || n.symbol.isEmpty || n.latex != deriveDefaultLatex n.symbol then
      let escLatex := n.latex.replace "\\" "\\\\"
      out := out.push s!"attribute [distill_latex \"{escLatex}\"] {declName}"
  return out

/-- Whether a definition is a program that works with Lean's own syntax, such as a tactic. It is no mathematics, so no sentence says it. -/
def isProgram (env : Environment) (declName : Name) : Bool :=
  (env.find? declName).any fun info => !(info matches .thmInfo _) &&
    (info.type.getUsedConstants ++ ((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]).any fun c =>
      [`Lean.Expr, `Lean.Syntax, `Lean.TSyntax, `Lean.Meta, `Lean.Elab, `Lean.Parser, `Lean.PrettyPrinter, `Lean.Macro, `Lean.MacroM, `Lean.Name].any (·.isPrefixOf c)

/-- Render a non-proof declaration (`def`, `structure`, `inductive`, `axiom`, `opaque`) into UI
`RichText`, canonical `Distill.English` source, and Lean 4 source. The last part is how lines of the English are read, which can have more in it than they say: see `Below`. -/
def renderNonProofDecl (declName : Name) (role : String) (declType : Expr)
    (title? : Option String) (attachedNotations : Array NotationEntry)
    (leanText? : Option Faithful := none) (declBodyText? : Option String := none)
    (currNs : Name := .anonymous) (below? : Option Below := none) : MetaM (RichText × String × Option Faithful × Array (Nat × RichText)) := do
  let env ← getEnv
  let localStr := (declName.replacePrefix currNs .anonymous).toString
  let shortTitle := title?.getD localStr
  let syms := attachedNotations.filterMap fun n =>
    if n.symbol.isEmpty then none else some n.symbol
  let notUi : RichText :=
    if syms.isEmpty then #[]
    else #[.text "  (notation ", .math (String.intercalate ", " syms.toList), .text ")"]
  let engNots := formatEnglishNotationLines attachedNotations
  -- Lean's name can follow from the title.
  let isFromTitle := "_".intercalate (shortTitle.toLower.splitOn " ") == localStr
  let engAttr :=
    match title? with
    | some t =>
      if t.trimAscii.toString != localStr && !isFromTitle then s!"\nattribute [distill_name {t}] {localStr}"
      else ""
    | none => ""
  match env.find? declName with
  | some (.defnInfo di) =>
    let shown ← lambdaTelescope di.value fun fvars body => do
      let bStr ← formatFVarBinders fvars
      let retStr ← ppExprClean (← instantiateMVars (← inferType body))
      let bodyStr ← ppExprClean (← instantiateMVars body)
      let isCompiledRec := body.getUsedConstants.any fun c =>
        Lean.isAuxRecursor env c || Lean.isRecCore env c || Lean.Meta.isMatcherCore env c
      let (uiBody, eng) :=
        match isCompiledRec, declBodyText? with
        | true, some stripped =>
          let hdr := s!"distill def {localStr} {stripped}"
          let engStr :=
            if engNots.isEmpty then hdr else hdr ++ "\n" ++ String.intercalate "\n" engNots.toList
          (s!"{declName} {stripped}", engStr)
        | _, _ =>
          let lines :=
            #[s!"distill def {localStr}{bStr}"] ++ engNots ++ #[s!"  : {retStr} := {bodyStr}"]
          (s!"{declName}{bStr} : {retStr} := {bodyStr}", String.intercalate "\n" lines.toList)
      return (
        #[.text s!"Define {shortTitle}: ", .math uiBody] ++ notUi,
        eng ++ engAttr,
        leanText?, #[]
      )
    let isWritten := below?.isSome && !attachedNotations.isEmpty
    let some (sentences, saysName, isRead) ← try sayDefinition? declName localStr di.value below? isWritten catch _ => pure none | return shown
    let notUi := if isWritten then #[] else notUi
    let text := (joinSentences sentences.toList).text ++ notUi
    unless isRead do
      -- The lines are Lean, and a reader sees the sentences in their place.
      let places := (shown.2.1.splitOn "\n").length - 1
      let lines := if places == 0 || sentences.any (·.source.contains '\n') then #[] else
        let (first, last) := if places == 1 then (sentences, #[]) else (sentences.pop, sentences.back?.toArray)
        #[(1, (joinSentences first.toList).text)] ++ last.map fun sentence => (places, sentence.text)
      return (text, shown.2.1, shown.2.2.1, lines)
    -- Lean's name follows from the title, if no sentence says it.
    let title := title?.getD localStr
    let canTitle := saysName || isFromTitle
    -- The sentence gives it a name too: "by the definition of even".
    let isNamed := canTitle || (conceptsFor env declName).any (·.words == title)
    let lines := #[s!"distill def {if canTitle then title else localStr}"] ++ sentences.map ("  " ++ ·.source) ++ engNots
    return (text,
      "\n".intercalate lines.toList ++ (if isNamed then "" else engAttr), shown.2.2.1,
      if sentences.any (·.source.contains '\n') then #[] else sentences.mapIdx fun i sentence => (i + 1, sentence.text))
  | some (.inductInfo ind) =>
    let isStruct := role == "structure" || isStructure env declName
    let parents := if isStruct then (getStructureParentInfo env declName).map (·.structName) else #[]
    let inherited := parents.flatMap fun p => getStructureFieldsFlattened env p
    let (pPart, memberLines) ←
      forallBoundedTelescope ind.type (some ind.numParams) fun pfvars type => do
      let mut pStr ← formatFVarBinders pfvars
      -- What it extends, as its constructor has it.
      if !parents.isEmpty then
        let said ← parents.mapM fun p => do
          let some info := (getStructureParentInfo env declName).find? (·.structName == p) | return toString p
          ppExprClean (← instantiateForall (← getConstInfo info.projFn).type pfvars).bindingBody!
        pStr := s!"{pStr} extends {", ".intercalate said.toList}"
      if type.isForall || type.isProp then pStr := s!"{pStr} : {← ppExprClean type}"
      let mut mls : Array String := #[]
      let typeOf (constructor : Name) : MetaM Expr := do instantiateForall (← getConstInfo constructor).type pfvars
      if isStruct then
        mls ← forallTelescope (← typeOf ind.ctors[0]!) fun fields _ => fields.filterMapM fun x => do
          let name := (← x.fvarId!.getUserName).eraseMacroScopes
          let isInherited := inherited.contains name || ((getFieldInfo? env declName name).bind (·.subobject?)).isSome
          if isInherited then return none
          let default ← match ← defaultOf? declName name pfvars fields with
            | some value => pure s!" := {← ppExprClean value}" | none => pure ""
          return some s!"  {name} : {← ppExprClean (withoutDefaults (← inferType x))}{default}"
      else
        for cn in ind.ctors do
          let type ← typeOf cn
          -- The arguments with a name come before the colon.
          let named := (binderNames type).takeWhile (!·.hasMacroScopes) |>.length
          let said ← forallBoundedTelescope type (some named) fun xs type => return s!"{← formatFVarBinders xs} : {← ppExprClean type}"
          mls := mls.push s!"  | {(match cn with | .str _ s => s | _ => cn.toString)}{said}"
      return (pStr, mls)
    let kw := if isClass env declName then "class" else if isStruct then "structure" else "inductive"
    let engHdr :=
      #[s!"distill {kw} {if isFromTitle then shortTitle else localStr}{pPart}", "where"]
    let eng := String.intercalate "\n" (engHdr ++ memberLines).toList ++ engAttr
    if isStruct || !ind.isUnsafe then
      let shown ← try if isStruct then sayStructure shortTitle ind else sayInductive shortTitle ind catch _ => pure ""
      if !shown.text.isEmpty then return (shown.text ++ notUi, eng, leanText?, #[])
    let (uiLead, uiBody) :=
      if isStruct then
        let fs := String.intercalate "; " (memberLines.toList.map (·.trimAscii.toString))
        (s!"Structure {shortTitle} with fields: ", fs)
      else
        let cs := memberLines.toList.map fun l =>
          let t := l.trimAscii.toString
          if t.startsWith "| " then (t.drop 2).toString else t
        (s!"Inductive type {shortTitle}: ", String.intercalate " | " cs)
    return (#[.text uiLead, .math uiBody] ++ notUi, eng, leanText?, #[])
  | other =>
    let tyStr ← ppExprClean declType
    let uPart :=
      match other with
      | some (.axiomInfo ai) =>
        if ai.levelParams.isEmpty then ""
        else ".{" ++ String.intercalate ", " (ai.levelParams.map toString) ++ "}"
      | _ => ""
    let engHead :=
      if role == "axiom" then s!"axiom {localStr}{uPart} : {tyStr}"
      else s!"distill def {localStr} : {tyStr}"
    -- An axiom says something, as a theorem does.
    let stated? ← if role == "axiom" && (← isProp declType) then
        (try pure (some (← renderStatement declName declType).1.text) catch _ => pure none)
      else pure none
    return (
      stated?.getD #[.text s!"{role.capitalize} {shortTitle}: ", .math tyStr] ++ notUi,
      engHead ++ engAttr,
      leanText?, #[]
    )

end Distill.Informalize
