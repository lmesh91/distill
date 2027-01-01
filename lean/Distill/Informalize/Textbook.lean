import Distill.Core.Determined
import Distill.Core.Operations
import Distill.Informalize.Members
import Distill.Informalize.Groups

/-!
# Lean's declarations as a textbook has them

The other direction of `English/Textbook.lean`: a class on a type that extends `Add` and `Mul` and has laws is said as "A field is a set K
with binary operations + and * such that for all a, b, c ∈ K:". What only Lean needs, such as the names of the laws, is returned beside
the text. Nothing here has to be careful about whether the text says enough, since it is read again: see `Core.Sentences`.
-/

namespace Distill.Informalize

open Lean Meta Distill.Core

/-- A definition as a textbook has it. -/
structure TextbookText where
  title : String
  /-- With the spaces before each line. -/
  lines : Array (String × Phrase)
  /-- The names of the laws, for the line that only Lean reads. -/
  names : Array String := #[]
  /-- `[Add K]`, for operations that the class is about, and which are no part of it. -/
  before : Array String := #[]

/-- What the line above the text says that only Lean needs, after the name of the declaration. -/
def TextbookText.signature (t : TextbookText) : String :=
  String.join (t.before.toList.map (" " ++ ·)) ++ if t.names.isEmpty then "" else s!" \{{" ".intercalate t.names.toList}}"

private def articleFor (words : String) : String := (indefiniteArticle words).capitalize

/-- "binary operation" and `+` for `Add K`, and "element" and `0` for `Zero K`. -/
private def symbolOf? (cls inst K : Expr) : MetaM (Option (String × String)) := do
  withLocalDeclD `x K fun x => withLocalDeclD `y K fun y => do
    let print (xs : Array Expr) : MetaM (Option (String × Bool)) := do
      let some e ← (try operationOf? cls inst xs catch _ => pure none) | return none
      return some ((← ppExpr e).pretty 1000, (← inferType e).isProp)
    if let some (text, isProp) ← print #[x, y] then
      let some symbol := ((text.dropPrefix? "x ").bind (·.dropSuffix? " y")).map (·.toString) | return none
      return some (if isProp then "relation" else "binary operation", symbol)
    if let some (text, false) ← print #[x] then
      let symbol := if text.startsWith "x" then (text.drop 1).toString else (text.dropEnd 1).toString
      return some ("unary operation", symbol)
    if let some (text, _) ← print #[] then return some ("element", text)
    return none

private def plain (s : String) : Phrase := s

private def list (items : List String) : String := (listPhrases (items.map plain)).source

/-- "there exist x, y ∈ K such that x ≠ y", for elements of the set that the definition is about -/
private partial def sayExists? (claim : Expr) (names : Array Phrase := #[]) (set? : Option Expr := none) : MetaM (Option Phrase) := do
  if let (``Exists, #[K, .lam x _ body _]) := claim.consumeMData.getAppFnArgs then
    if K.isFVar && (← inferType K).isSort && set?.all (· == K) then
      return ← withLocalDeclD x.eraseMacroScopes K fun a => do sayExists? (body.instantiate1 a) (names.push (← formulaPhrase a)) K
  let some K := set? | return none
  let xs := names.toList.map (·.source) |> ", ".intercalate
  return say "there {exist} {xs} such that {claim}" [("exist", if names.size == 1 then "exists" else "exist"),
    ("xs", mathPhrase s!"{xs} ∈ {(← formulaPhrase K).source}"), ("claim", ← sayProp claim)]

/-- "If P and Q, then R" for `P → Q → R` -/
private partial def sayLaw (claim : Expr) (premises : Array Phrase) : MetaM Phrase := do
  if claim.isArrow then if ← isProp claim.bindingDomain! then
    return ← sayLaw claim.bindingBody! (premises.push (← sayProp claim.bindingDomain!))
  let said ← (← sayExists? claim).getDM (sayProp claim)
  if premises.isEmpty then return said.capitalize
  return say "If {premises}, then {claim}" [("premises", listPhrases premises.toList), ("claim", said)]

/-- What is said of `0` and `1` in a definition is about the elements that it gives. So `(0 : K) ≠ 1` is "0 ≠ 1" there. The text is
read again, and that way too. -/
private def aboutGiven (set : String) (elements : Array String) (p : Phrase) : Phrase :=
  -- Also `(-0 : K)`, if nothing is done with it. Otherwise it needs its brackets, and is left alone.
  let source (s : String) := elements.foldl (init := s) fun s n => ["", "⁻¹"].foldl (init := s.replace s!"(-{n} : {set}) =" s!"-{n} =") fun s after =>
    s.replace s!"({n}{after} : {set})" s!"{n}{after}"
  let picture (s : String) := ["\\neq", "="].foldl (init := s) fun s r => s.replace s!"\\mathrel\{{r}_\{{set}}}" r
  let parts (text : RichText) : RichText := text.map fun
    | .math s latex? => .math (source s) (latex?.map picture)
    | part => part
  { text := parts p.text, source := source p.source, sourceText? := p.sourceText?.map parts }

/-- "A field is a set K with …", for a class on a type. -/
private def saySet? (ind : InductiveVal) (operations? : Option OperationClass) : MetaM (Option TextbookText) := do
  let env ← getEnv
  unless isClass env ind.name do return none
  forallBoundedTelescope ind.type (some ind.numParams) fun params result => do
    let some K := params[0]? | return none
    let before := params.extract 1 params.size
    unless ← before.allM fun x => return (← x.fvarId!.getBinderInfo).isInstImplicit do return none
    -- With operations that are given, it can only have laws, and otherwise it has the operations.
    unless before.isEmpty || result.isProp do return none
    unless (← inferType K).isSort && (← K.fvarId!.getBinderInfo).isExplicit do return none
    forallTelescope (← instantiateForall (← getConstInfo ind.ctors[0]!).type params) fun fields _ => do
      let mut given : Array (String × Array String) := #[]
      let mut laws : Array (Name × Array Name × Expr) := #[]
      let mut letters : Array Name := #[]
      for x in before ++ fields do
        let d ← x.fvarId!.getDecl
        if d.binderInfo.isInstImplicit then
          if !before.isEmpty && !before.contains x then return none
          let classes ← match operations? with
            | some operations => do
              unless d.type.isAppOf operations.name do return none
              operations.classes.mapM fun name => do
                let cls ← mkAppM name #[K]
                return (cls, ← synthInstance cls)
            | none => pure #[(d.type, x)]
          for (cls, inst) in classes do
            let some (kind, symbol) ← symbolOf? cls inst K | return none
            given := match given.back? with
              | some (kind', symbols) => if kind == kind' then given.pop.push (kind, symbols.push symbol) else given.push (kind, #[symbol])
              | none => #[(kind, #[symbol])]
        else if ← isProp d.type then
          let mut names := #[]
          let mut type := d.type
          while type.isForall && type.bindingDomain! == K && type.bindingInfo!.isExplicit do
            names := names.push type.bindingName!.eraseMacroScopes
            type := type.bindingBody!
          for a in names do unless letters.contains a do letters := letters.push a
          laws := laws.push (d.userName.eraseMacroScopes, names, d.type)
        else return none
      if given.isEmpty || laws.isEmpty then return none
      let set := toString (← K.fvarId!.getUserName)
      let some title := wordsFor? env ind.name | return none
      -- `0 ≠ 1` as the first law is "distinct elements 0 and 1".
      let numeral? (e : Expr) : Option String := do
        let (``OfNat.ofNat, #[_, .lit (.natVal n), _]) := e.getAppFnArgs | none
        some (toString n)
      let isDistinct : Bool := (do
        let ("element", #[a, b]) ← given.back? | none
        let (_, _, first) ← laws[0]?
        let (``Ne, #[_, l, r]) := first.getAppFnArgs | none
        guard <| (← numeral? l) == a && (← numeral? r) == b && laws.size > 1).isSome
      let elements := given.flatMap fun (kind, symbols) => if kind == "element" then symbols else #[]
      let things := given.toList.map fun (kind, symbols) => match symbols.size, kind with
        | 1, "element" => s!"an element {symbols[0]!}"
        | 1, _ => s!"a {kind} {symbols[0]!}"
        | _, "element" => s!"{if isDistinct then "distinct " else ""}elements {list symbols.toList}"
        | _, _ => s!"{kind}s {list symbols.toList}"
      let forAll : Phrase := if letters.isEmpty then "" else
        " for all " ++ mathPhrase s!"{", ".intercalate (letters.toList.map toString)} ∈ {set}"
      let first := say "{A} {title} is a set {set} with {things} such that{forAll}:" [("A", articleFor title), ("title", title), ("set", mathPhrase set),
        ("things", listPhrases (things.map plain)), ("forAll", forAll)]
      let said ← (if isDistinct then laws.extract 1 else laws).mapM fun (_, names, type) => do
        let rec inside (names : List Name) (type : Expr) : MetaM Phrase := match names with
          | [] => sayLaw type #[]
          | n :: rest => withLocalDeclD n K fun a => inside rest (type.bindingBody!.instantiate1 a)
        return ("  ", say "- {claim}." [("claim", aboutGiven set elements (← inside names.toList type))])
      return some { title, lines := #[("  ", first)] ++ said, names := laws.map (toString ·.1)
                    before := ← before.mapM fun x => return s!"[{← ppExpr (← inferType x)}]" }

/-- What a class gives, in groups of the same kind: "binary operations + and *", "an element 0" -/
private def sayGiven (operations : Array (String × Array String)) : List String :=
  operations.toList.map fun (kind, symbols) => match symbols.size, kind with
    | 1, "element" => s!"an element {symbols[0]!}"
    | 1, _ => s!"a {kind} {symbols[0]!}"
    | _, _ => s!"{kind}s {list symbols.toList}"

/-- "A field is a commutative ring K that is also a division ring.", for a class that begins with others that have words -/
private def sayIs? (ind : InductiveVal) : MetaM (Option TextbookText) := do
  let env ← getEnv
  let parents := (getStructureParentInfo env ind.name).map (·.structName)
  unless isClass env ind.name && ind.numParams == 1 && !parents.isEmpty do return none
  let inherited (field : Name) : Bool := parents.any fun p => p.getString! == field.toString.drop 2 || (findField? env p field).isSome
  let own := (getStructureFields env ind.name).filter fun f => !inherited f && (isSubobjectField? env ind.name f).isNone
  forallBoundedTelescope ind.type (some 1) fun params _ => do
    let #[K] := params | return none
    unless (← inferType K).isSort && (← K.fvarId!.getBinderInfo).isExplicit do return none
    withLocalDecl `inst .instImplicit (← mkAppM ind.name #[K]) fun self => do
      let mut nouns : Array SaidConcept := #[]
      let mut given : Array (String × Array String) := #[]
      for p in parents do
        let cls ← mkAppM p #[K]
        if let some said ← conceptOf? cls [.ofType] then
          -- What is after "with" comes after all of these.
          unless given.isEmpty do return none
          nouns := nouns.push said
        else
          let some (kind, symbol) ← symbolOf? cls (← synthInstance cls) K | return none
          given := match given.back? with
            | some (kind', symbols) => if kind == kind' then given.pop.push (kind, symbols.push symbol) else given.push (kind, #[symbol])
            | none => #[(kind, #[symbol])]
      let some first := nouns[0]? | return none
      let mut laws : Array (Name × Array Name × Expr) := #[]
      let mut letters : Array Name := #[]
      for f in own do
        if (getEffectiveDefaultFnForField? env ind.name f).isSome || (getAutoParamFnForField? env ind.name f).isSome then return none
        let type ← inferType (← mkProjection self f)
        unless ← isProp type do return none
        let mut names := #[]
        let mut rest := type
        while rest.isForall && rest.bindingDomain! == K && rest.bindingInfo!.isExplicit do
          names := names.push rest.bindingName!.eraseMacroScopes
          rest := rest.bindingBody!
        for a in names do unless letters.contains a do letters := letters.push a
        laws := laws.push (f, names, type)
      let set := toString (← K.fvarId!.getUserName)
      let some title := wordsFor? env ind.name | return none
      let others := nouns.toList.drop 1 |>.map fun said => withArticle said.one
      let also : Phrase := if others.isEmpty then "" else " that is also " ++ listPhrases others
      let withGiven : Phrase := if given.isEmpty then "" else " with " ++ listPhrases ((sayGiven given).map plain)
      let forAll : Phrase := if letters.isEmpty then "" else
        " for all " ++ mathPhrase s!"{", ".intercalate (letters.toList.map toString)} ∈ {set}"
      let start := say "{A} {title} is {noun} {set}{also}{given}" [("A", articleFor title), ("title", title), ("noun", withArticle first.one),
        ("set", mathPhrase set), ("also", also), ("given", withGiven)]
      if laws.isEmpty then return some { title, lines := #[("  ", start ++ ".")] }
      let said ← laws.mapM fun (_, names, type) => do
        let rec inside (names : List Name) (type : Expr) : MetaM Phrase := match names with
          | [] => sayLaw type #[]
          | n :: rest => withLocalDeclD n K fun a => inside rest (type.bindingBody!.instantiate1 a)
        return ("  ", say "- {claim}." [("claim", ← inside names.toList type)])
      return some { title, lines := #[("  ", start ++ " such that" ++ forAll ++ ":")] ++ said, names := laws.map (toString ·.1) }

/-- Whether a law is shown with a name such as `IsLeftRegular`, for which there are no words. That is no sentence of a textbook. -/
private def showsLeanName (law : Expr) (said : String) : MetaM Bool := do
  let env ← getEnv
  let words := (said.splitToList fun c => !(isIdRest c || c == '.')).filter (· != "")
  return law.getUsedConstants.any fun c => (findByDecl? env c).isNone && words.any fun w => w == c.toString || w.endsWith s!".{c.getString!}" || w == c.getString!

/-- A definition by everything that a class has, wherever it has it from, and the names of what follows from that. "A group is a set G with a
binary operation *, an element 1, and a unary operation ⁻¹ such that …" for Mathlib's `Group`, which extends `DivInvMonoid`, which extends
others that no reader has heard of. The text does not make the same declaration, so somebody has to see that it says the same: `describes`
in `English/Textbook.lean`. -/
def sayInFull? (name : Name) : MetaM (Option (TextbookText × Array Name)) := do
  let env ← getEnv
  let some (.inductInfo ind) := env.find? name | return none
  unless isClass env name && isStructure env name && ind.numParams == 1 do return none
  forallBoundedTelescope ind.type (some 1) fun params result => do
    let #[K] := params | return none
    -- For a set in any universe. `Type` alone is something that the text would not say.
    unless (← inferType K) matches .sort (.succ (.param _)) do return none
    unless !result.isProp && (← K.fvarId!.getBinderInfo).isExplicit do return none
    withLocalDecl `inst .instImplicit (← mkAppM name #[K]) fun self => do
      let { said, computed } ← determinedBy self
      let mut given : Array (String × Array String) := #[]
      for f in said.filter (!·.isLaw) do
        -- Something that is written with a symbol
        let some (kind, symbol) ← symbolClasses.findSomeM? fun (cls, _) => do
            let some cls ← (try some <$> mkAppM cls #[K] catch _ => pure none) | return none
            let some inst ← synthInstance? cls | return none
            let some field := onlyField? env cls.getAppFn.constName! | return none
            unless ← withReducibleAndInstances (isDefEq (← mkProjection inst field) f.value) do return none
            symbolOf? cls inst K
          | return none
        given := match given.findIdx? (·.1 == kind) with
          | some i => given.modify i fun (kind, symbols) => (kind, symbols.push symbol)
          | none => given.push (kind, #[symbol])
      -- "with binary operations + and *, elements 0 and 1, and a unary operation -"
      let order := ["binary operation", "relation", "element", "unary operation"]
      given := (given.qsort fun a b => (order.idxOf a.1) < (order.idxOf b.1)).map fun (kind, symbols) =>
        (kind, if kind == "element" then symbols.qsort (· < ·) else if symbols.contains "+" then #["+"] ++ symbols.filter (· != "+") else symbols)
      let laws := said.filter (·.isLaw)
      if given.isEmpty || laws.isEmpty then return none
      let set := toString (← K.fvarId!.getUserName)
      let elements := given.flatMap fun (kind, symbols) => if kind == "element" then symbols else #[]
      let mut letters : Array Name := #[]
      let mut lines := #[]
      for law in laws do
        let mut names := #[]
        let mut type := law.type
        while type.isForall && type.bindingDomain! == K && type.bindingInfo!.isExplicit do
          names := names.push type.bindingName!.eraseMacroScopes
          type := type.bindingBody!
        for a in names do unless letters.contains a do letters := letters.push a
        let rec inside (names : List Name) (type : Expr) : MetaM Phrase := match names with
          | [] => sayLaw type #[]
          | n :: rest => withLocalDeclD n K fun a => inside rest (type.bindingBody!.instantiate1 a)
        let claim := aboutGiven set elements (← inside names.toList law.type)
        if ← showsLeanName law.type claim.source then return none
        lines := lines.push ("  ", say "- {claim}." [("claim", claim)])
      let some title := wordsFor? env name | return none
      let forAll : Phrase := if letters.isEmpty then "" else
        " for all " ++ mathPhrase s!"{", ".intercalate (letters.toList.map toString)} ∈ {set}"
      let first := say "{A} {title} is a set {set} with {things} such that{forAll}:" [("A", articleFor title), ("title", title), ("set", mathPhrase set),
        ("things", listPhrases ((sayGiven given).map plain)), ("forAll", forAll)]
      return some ({ title, lines := #[("  ", first)] ++ lines }, (computed.filter (!·.isLaw)).map (·.name))

/-- "An interval consists of integers a and b such that a ≤ b." -/
private def sayRecord? (ind : InductiveVal) : MetaM (Option TextbookText) := do
  let env ← getEnv
  unless !isClass env ind.name && ind.numParams == 0 && (getStructureParentInfo env ind.name).isEmpty do return none
  if (← inferType ind.type).isSort && ind.type == .sort 0 then return none
  forallTelescope (← getConstInfo ind.ctors[0]!).type fun fields _ => do
    let mut groups : Array (Expr × Array String) := #[]
    let mut laws : Array (Name × Expr) := #[]
    for x in fields do
      let d ← x.fvarId!.getDecl
      if (getEffectiveDefaultFnForField? env ind.name d.userName).isSome then return none
      if ← isProp d.type then laws := laws.push (d.userName, d.type) else
        if !laws.isEmpty then return none
        groups := match groups.back? with
          | some (type, names) => if type == d.type then groups.pop.push (type, names.push d.userName.toString) else groups.push (d.type, #[d.userName.toString])
          | none => #[(d.type, #[d.userName.toString])]
    if groups.isEmpty then return none
    let some objects := (← groups.mapM fun (type, names) => do
        if let #[name] := names then return some (← sayObject name type)
        let some noun ← typeNoun? type | return none
        let phrase : Phrase := noun.many ++ " " ++ listPhrases (names.toList.map mathPhrase)
        return some phrase).mapM id | return none
    let some title := wordsFor? env ind.name | return none
    let start := say "{A} {title} consists of {objects}" [("A", articleFor title), ("title", title), ("objects", listPhrases objects.toList)]
    let lines ← match laws with
      | #[] => pure #[("  ", start ++ ".")]
      | #[(_, claim)] => pure #[("  ", start ++ " such that " ++ (← sayProp claim) ++ ".")]
      | _ => return some { title, names := laws.map (toString ·.1), lines := #[("  ", start ++ " such that:")] ++
          (← laws.mapM fun (_, claim) => return ("  ", say "- {claim}." [("claim", ← sayLaw claim #[])])) }
    return some { title, lines, names := laws.map (toString ·.1) }

/-- "The binary trees are defined inductively by the following rules:" -/
private def sayRules? (ind : InductiveVal) : MetaM (Option TextbookText) := do
  let env ← getEnv
  unless ind.numParams == 0 && ind.numIndices == 0 && ind.type == .sort 1 do return none
  let some one := wordsFor? env ind.name | return none
  let many := pluralize one
  let mut lines : Array (String × Phrase) := #[("  ", (s!"The {many} are defined inductively by the following rules:" : Phrase))]
  for c in ind.ctors do
    let some rule ← forallTelescope (← getConstInfo c).type fun args _ => withShownNames args fun hidden => do
        let mut groups : Array (Expr × Array String) := #[]
        for x in args do
          let d ← x.fvarId!.getDecl
          if !d.binderInfo.isExplicit || (← isProp d.type) || hidden.contains d.fvarId then return none
          let name := toString (← x.fvarId!.getUserName)
          groups := match groups.back? with
            | some (type, names) => if type == d.type then groups.pop.push (type, names.push name) else groups.push (d.type, #[name])
            | none => #[(d.type, #[name])]
        let premises ← groups.mapM fun (type, names) => do
          let isSelf := type.isConstOf ind.name
          let noun? ← if isSelf then pure none else typeNoun? type
          if !isSelf && noun?.isNone then return none
          let word := if names.size == 1 then (noun?.map (·.one.source)).getD one else (noun?.map (·.many.source)).getD many
          let words : Phrase := if names.size == 1 then withArticle (word : Phrase) else word
          return some (listPhrases (names.toList.map mathPhrase) ++ (if names.size == 1 then " is " else " are ") ++ words)
        let some premises := premises.mapM id | return none
        let name := c.getString!
        let letters ← args.toList.mapM fun x => return toString (← x.fvarId!.getUserName)
        let made := if args.isEmpty then plain name.capitalize else
          mathPhrase s!"{name}({", ".intercalate letters})"
        let conclusion := made ++ " is " ++ withArticle (one : Phrase)
        return some (if premises.isEmpty then ("- " : Phrase) ++ conclusion ++ "." else
          say "- If {premises}, then {conclusion}." [("premises", listPhrases premises.toList), ("conclusion", conclusion)])
      | return none
    lines := lines.push ("  ", rule)
  return some { title := many, lines := lines.push ("  ", (s!"These are the only {many}." : Phrase)) }

/-- `declName` as a textbook has it, if there is such a text. With `operations?`, its definition has them, too. -/
def sayTextbook? (declName : Name) (operations? : Option OperationClass := none) : MetaM (Option TextbookText) := do
  let env ← getEnv
  let some (.inductInfo ind) := env.find? declName | return none
  if !isStructure env declName then return ← sayRules? ind
  if isClass env declName then (do if let some said ← saySet? ind operations? then return said else if operations?.isSome then return none else sayIs? ind) else sayRecord? ind

end Distill.Informalize
