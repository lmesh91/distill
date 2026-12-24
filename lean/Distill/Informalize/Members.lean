import Distill.Informalize.Render

/-!
# Structures and inductive types in words

What a structure is made of: "It consists of an element e of G and a function f from G to G, such that
for every a, f a = a." There is one line for each field, or for each way to make something of an
inductive type. The lines explain the source, and are not Distill source themselves.
-/

namespace Distill.Informalize

open Lean Meta Distill.Core

/-- "natural number n", "element e of G" -/
private def namedObject (name : String) (type : Expr) : MetaM Phrase := do
  -- "a function from M to M → M" is how Lean sees it.
  if let .forallE _ a (.forallE _ b c _) _ := type then
    if a == b && b == c && !a.hasLooseBVars then
      return say "binary operation {x} on {type}" [("x", mathPhrase name), ("type", ← formulaPhrase a)]
  match ← typeNoun? type with
  | some noun => return noun.named [mathPhrase name]
  | none => return say "element {x} of {type}" [("x", mathPhrase name), ("type", ← formulaPhrase type)]

/-- "a natural number n", "an element e of G" -/
def sayObject (name : String) (type : Expr) : MetaM Phrase := withArticle <$> namedObject name type

def nameOf (x : Expr) : MetaM String := return toString (← x.fvarId!.getUserName).eraseMacroScopes

/-- "node l n r for an element l of Tree, a natural number n, and an element r of Tree" -/
private def sayConstructor (made : Expr) (args : Array Expr) : MetaM Phrase := do
  let mut objects := #[]
  let mut conditions := #[]
  for x in args do
    let d ← x.fvarId!.getDecl
    if ← isProp d.type then conditions := conditions.push (← sayProp d.type)
    else if d.binderInfo.isExplicit then objects := objects.push (← sayObject (← nameOf x) d.type)
  let mut said ← formulaPhrase made
  unless objects.isEmpty do said := said ++ " for " ++ listPhrases objects.toList
  unless conditions.isEmpty do said := said ++ " such that " ++ listPhrases conditions.toList
  return said

/-- A list with one item on each line: "x, y, and z". What follows it starts with `after`. -/
private def listLines (items : Array Phrase) (after : String := "") : Array Phrase :=
  items.mapIdx fun i item => item ++ (match items.size - i with
    | 1 => after
    | 2 => if items.size == 2 then " and" else ", and"
    | _ => ",")

/-- What the members of `ind` are, by name, and the sentence that they complete. -/
def sayMembers (ind : InductiveVal) : MetaM (Phrase × Array (Name × Phrase)) := do
  let env ← getEnv
  let name := ((findByDecl? env ind.name).map (·.phrase)).getD ind.name.getString!
  forallBoundedTelescope ind.type (some ind.numParams) fun params type => withShownNames params fun hidden => do
    let introductions ← sayIntroductions params hidden type (inOrder := true)
    let typeOf (constructor : Name) : MetaM Expr := do instantiateForall (← getConstInfo constructor).type params
    let isRule ← forallTelescope type fun _ sort => return sort.isProp
    let (start, members) ←
      if isStructure env ind.name then do
        let members ← forallTelescope (← typeOf ind.ctors[0]!) fun fields _ => do
          let isObject ← fields.mapM fun x => return !(← isProof x)
          -- A property can come before an object. Then each is said by itself.
          let objects := isObject.toList.takeWhile (·) |>.length
          let inOrder := (isObject.extract objects isObject.size).all (!·)
          let said ← fields.mapIdxM fun i x => do
            let type ← inferType x
            if isObject[i]! then sayObject (← nameOf x) type
            else return (if i == objects || !inOrder then "such that " else "") ++ (← sayProp type)
          let lines := if !inOrder then listLines said "." else
            let hasProperties := objects < fields.size
            listLines (said.extract 0 objects) (if hasProperties then "," else ".") ++
              listLines (said.extract objects said.size) "."
          return (← fields.mapM fun x => return Name.mkSimple (← nameOf x)).zip lines
        pure (s!"The structure {name} consists of", members)
      else do
        let members ← ind.ctors.toArray.mapM fun c => do
          let type ← typeOf c
          let said ← if isRule then sayProp type else
            forallTelescope type fun args _ => withShownNames args fun _ => do
              sayConstructor (mkAppN (← mkConstWithLevelParams c) (params ++ args)) args
          return (Name.mkSimple c.getString!, said)
        pure (if isRule then s!"{name} holds only in these cases:" else s!"The elements of {name} are",
          (members.map (·.1)).zip (listLines (members.map (·.2)) "."))
    return (joinSentences (introductions.toList ++ [(start : Phrase)]), members)

/-- The value of a field if nobody gives it one. It can be about the parameters and the other fields. -/
def defaultOf? (structName field : Name) (params fields : Array Expr) : MetaM (Option Expr) := do
  let some function := getEffectiveDefaultFnForField? (← getEnv) structName field | return none
  let value := (← getConstInfoDefn function).value
  let value ← lambdaTelescope value fun xs body => do
    let mut given := #[]
    for x in xs.extract params.size do
      let name ← x.fvarId!.getUserName
      let some y ← fields.findM? fun y => return (← y.fvarId!.getUserName) == name | return none
      given := given.push y
    return some (body.replaceFVars xs (params.extract 0 xs.size ++ given))
  return value.map fun v => if v.isAppOfArity ``id 2 then v.appArg! else v

/-- What `ind` is made of, in the sentences that `Distill.English.Definitions` reads, each about the member with this name. Nothing if
one of them has no such sentence. -/
def sayEachMember? (ind : InductiveVal) : MetaM (Option (Array (Name × Phrase))) := do
  let env ← getEnv
  forallBoundedTelescope ind.type (some ind.numParams) fun params type => withShownNames params fun _ => do
    let typeOf (constructor : Name) : MetaM Expr := do instantiateForall (← getConstInfo constructor).type params
    if isStructure env ind.name then
      forallTelescope (← typeOf ind.ctors[0]!) fun fields _ => do
        let mut said := #[]
        for x in fields do
          let d ← x.fvarId!.getDecl
          let name := d.userName.eraseMacroScopes
          let info? := getFieldInfo? env ind.name name
          if info?.any (·.subobject?.isSome) || !d.binderInfo.isExplicit then return none
          let type := withoutDefaults d.type
          if ← isProp type then
            said := said.push (name, say "It satisfies ({name}) {claim}." [("name", toString name), ("claim", ← sayProp type)])
          else said := said.push (name, say "It has {object}." [("object", ← sayObject (toString name) type)])
        for x in fields do
          let name := (← x.fvarId!.getUserName).eraseMacroScopes
          if let some value ← defaultOf? ind.name name params fields then
            said := said.push (keyOfDefault name, say "By default, {name} is {value}." [("name", mathPhrase (toString name)), ("value", ← formulaPhrase value)])
        return some said
    else
      let isRule ← forallTelescope type fun _ sort => return sort.isProp
      let mut said := #[]
      for c in ind.ctors do
        let name := Name.mkSimple c.getString!
        let type ← typeOf c
        if isRule then
          said := said.push (name, say "It holds ({name}) that {claim}." [("name", toString name), ("claim", ← sayProp type)])
          continue
        let some sentence ← forallTelescope type fun args _ => withShownNames args fun _ => do
            let mut objects : Array Phrase := #[]
            let mut names : Array String := #[]
            for x in args do
              let d ← x.fvarId!.getDecl
              if !d.binderInfo.isExplicit || (← isProp d.type) then return none
              names := names.push (← nameOf x)
              objects := objects.push ("every " ++ (← namedObject (← nameOf x) d.type))
            let made : Phrase := mathPhrase (" ".intercalate (toString name :: names.toList))
            -- "node(l, n, r)", since "node l n r" would be typeset as a product.
            let made := { made with text := (← formulaPhrase (mkAppN (← mkConstWithLevelParams c) (params ++ args))).text }
            let every : Phrase := if objects.isEmpty then "" else " for " ++ listPhrases objects.toList
            return some (say "It has the element {made}{every}." [("made", made), ("every", every)])
          | return none
        said := said.push (name, sentence)
      return some said

/-- The lines of an English header, counted from its first one, with what to show for them. `lineOf?`
says where a member is, and where `where` is. -/
def memberLines (declName : Name) (lineOf? : String → Option Nat) : MetaM (Array MemberLine) := do
  let some (.inductInfo ind) := (← getEnv).find? declName | return #[]
  if (lineOf? "where").isNone then
    -- It is written in sentences.
    let some said ← sayEachMember? ind | return #[]
    return said.filterMap fun (name, sentence) => (lineOf? name.toString).map fun line => { line, text := sentence.text }
  let (start, members) ← sayMembers ind
  let lines := (lineOf? "where").toArray.map fun line => { line, text := start.text : MemberLine }
  return lines ++ members.filterMap fun (name, said) =>
    (lineOf? name.toString).map fun line => { line, text := said.text }

end Distill.Informalize
