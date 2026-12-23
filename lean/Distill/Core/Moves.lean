import Distill.Core.Formula
import Distill.Core.Methods
import Distill.Core.Connectives

/-!
# The moves of a proof

A proof is made of few kinds of step, whatever language and words it is written in. `Move` lists
them. Both directions of Distill go through it:

- `Distill.English` reads a sentence as a `Move` whose formulas are still syntax, and carries it out.
- `Distill.Informalize` finds the `Move` that a Lean step makes, and `Move.say` puts it in words.

So a new kind of step is added here, and new words for one are not: they go in
`Distill.English.Wordings`, or in `Move.say` below.
-/

namespace Distill.Core

open Lean Meta

/-- What `Let` and `Suppose` introduce. -/
inductive Intro (φ : Type) where
  /-- An object: `Let x.` or `Let x : T.` -/
  | object (x : φ) (type : Option φ := none)
  /-- An object given by a fact about it: `Let x ∈ A.` -/
  | member (fact : φ)
  | fact (fact : φ)
  /-- Objects with what is said of them, in one phrase: `Let n be an even integer.` -/
  | described (names : Array φ) (phrase : φ)
  deriving Inhabited

/-- How a claim relates to the steps before it. -/
inductive Manner where
  | plain
  /-- It follows in the same way as the last claim did. -/
  | similarly
  /-- It is a fact that we already have. -/
  | known
  /-- It is a part of a fact that we already have. -/
  | inParticular
  deriving Inhabited, BEq

/-- What a goal is split into. -/
inductive Parts where
  | inclusions
  | directions
  | parts
  /-- The goals of an extensionality lemma, which is the reason. -/
  | extensional
  deriving Inhabited, BEq

/-- A link of a calculation: `claim` is `a = right`, where `a` is what the last link ended with. -/
structure Link (φ ρ : Type) where
  claim : φ
  right : φ
  facts : Array φ
  reason : ρ
  deriving Inhabited

/-- One step of a proof. `φ` is the type of its formulas, and `ρ` the type of its reasons. -/
inductive Move (φ ρ : Type) where
  | introduce (items : Array (Intro φ))
  /-- `claims` follow from `facts`. `closes` if the claim is what we had to show. -/
  | claim (claims facts : Array φ) (reason : ρ) (manner : Manner) (closes : Bool)
  /-- `claim` follows from the last general claim, for these particular `objects`. -/
  | apply (objects : Array φ) (claim : φ) (reason : ρ)
  /-- With these facts, it suffices to show `goal`. -/
  | reduce (goal : φ) (reason : ρ) (facts : Array φ := #[])
  /-- The steps inside this one show `goal`. -/
  | prove (goal : φ) (reason : ρ)
  | split (parts : Array φ) (into : Parts) (reason : ρ)
  /-- Consider the cases of `about`: a disjunction, another fact that can hold for different reasons,
  or an object of an inductive type. Without it, the cases are whether something holds. -/
  | cases (about : Option φ) (count : Option Nat)
  /-- The case that gives `facts`, about `objects`. -/
  | case (facts : Array φ) (objects : Array Name)
  /-- An existence statement gives `objects` with these `facts`. It is one of `sources`, or follows
  from them, or is the last one mentioned. Without `objects`, `facts` is one phrase that names them:
  "an even integer n". -/
  | obtain (objects facts sources : Array φ) (reason : ρ)
  /-- What the goal says exists: these `values` for `objects`. `works` if nothing is left to show. -/
  | witness (objects values : Array φ) (works : Bool)
  /-- Call these `values` by the names `objects` from now on. -/
  | define (objects values : Array φ)
  /-- The case where `fact` holds goes in the same way as the case before it. -/
  | sameCase (fact : φ)
  /-- Suppose, for contradiction, that `fact` holds. A contradiction is left to show. -/
  | suppose (contrary : φ)
  /-- This is a contradiction. It is one with `facts`, if there are any. -/
  | contradiction (facts : Array φ) (reason : ρ)
  /-- Prove the contrapositive, which is `goal`. -/
  | contrapose (goal : Option φ)
  /-- Show the goal by induction on `object`, or on the only thing in it that this makes sense for. -/
  | induct (object : Option φ)
  /-- The base case of an induction, or its step. `closes` if there is nothing to say about it. -/
  | inductionCase (isStep closes : Bool)
  /-- Suppose that what we show by induction holds for `object`. -/
  | supposeFor (object : φ)
  /-- Suppose `fact` without loss of generality. That the other case follows is to be shown. -/
  | wlog (fact : φ)
  /-- Nothing is left to show. -/
  | done
  /-- The proof is left out. -/
  | omit
  /-- "a = b (since …) = c (by …)", or the same with other relations. -/
  | calculate (start : φ) (links : Array (Link φ ρ))
  /-- Inequalities and equations, each with what it is multiplied by, whose sum is false. -/
  | addUp (terms : Array (Option φ × φ))
  /-- What automation did goes on, but is too long to show. -/
  | shortened
  deriving Inhabited

/-! ## Reasons -/

/-- How to refer to a theorem. -/
inductive TheoremName where
  | named (phrase : String)
  | leanName
  /-- By what it says about the objects of the proof, if that is short. -/
  | statement (f : Formula)
  deriving Inhabited

structure Citation where
  declName : Name
  name : TheoremName
  deriving Inhabited

/-- Why a step holds: theorems, or else unfolding a definition or a method. -/
structure Reason where
  theorems : Array Citation := #[]
  definition? : Option NameEntry := none
  /-- A tactic that a library has a name for, such as "arithmetic". -/
  method? : Option Method := none
  deriving Inhabited

def Reason.isNone (r : Reason) : Bool :=
  r.theorems.isEmpty && r.definition?.isNone && r.method?.isNone

/-- A theorem by its name in English, or else in Lean. -/
private def Citation.byName (c : Citation) : MetaM Phrase := do
  if let .named phrase := c.name then return ← theoremPhrase c.declName phrase
  let name := toString (privateToUserName c.declName)
  theoremPhrase c.declName name (.code name)

/-- What a theorem says, if that is short enough to be a reason. -/
private def Citation.statement? (c : Citation) : MetaM (Option Phrase) := do
  let .statement f := c.name | return none
  let s ← f.print
  if s.isEmpty || s.length > 60 || s.contains '\n' then return none
  let latex? := (← f.phrase).text[0]?.bind fun | .math _ latex? => latex? | _ => none
  return some (← theoremPhrase c.declName s (.math s latex?))

/-- The reason in three grammatical forms. -/
private structure SaidReason where
  /-- After a claim: " by extensionality", or nothing. -/
  after : Phrase := ""
  /-- Before one: "By extensionality, ", or nothing. -/
  before : Phrase := ""
  names : Phrase := ""
  /-- What the theorems say, if that is the reason. A sentence with facts puts these first. -/
  statements : List Phrase := []
  /-- It has a name that only Lean uses, which reads better at the start of a sentence. -/
  isLeanName := false

private def Reason.say (r : Reason) : MetaM SaidReason := do
  if !r.theorems.isEmpty then
    let statements ← r.theorems.toList.mapM (·.statement?)
    if statements.all (·.isSome) then
      let statements := statements.filterMap id
      let names := listPhrases statements
      return { statements, after := " since " ++ names, before := "Since " ++ names ++ ", ", names }
    let names := listPhrases (← r.theorems.toList.mapM (·.byName))
    let isLeanName := r.theorems.any fun c => !(c.name matches .named _)
    return { after := " by " ++ names, before := "By " ++ names ++ ", ", names, isLeanName }
  if let some m := r.method? then
    return { after := s!" by {m.name}", before := s!"By {m.name}, ", names := m.name }
  let some d := r.definition? | return {}
  let name ← definitionPhrase d.declName s!"definition of {d.phrase}"
  return {
    names := "the " ++ name
    after := " by the " ++ name
    before := "By the definition of " ++ (← definitionPhrase d.declName d.phrase) ++ ", " }

private def relationPhrase (symbol : String) : Phrase :=
  let latex := [("=", "="), ("≤", "\\le"), ("<", "<"), ("≥", "\\ge"), (">", ">"), ("↔", "\\iff"), ("⊆", "\\subseteq"),
    ("∣", "\\mid"), ("≠", "\\neq")].lookup symbol
  { text := #[.math symbol latex], source := symbol }

/-! ## Moves in words -/

/-- "x = 3" for each object with its value. -/
private def givenValues (objects values : Array Formula) : MetaM (List Phrase) :=
  (objects.zip values).toList.mapM fun (x, v) => do
    let (x, v) := (← x.phrase, ← v.phrase)
    let latex? (p : Phrase) := match p.text with | #[.math _ latex?] => latex? | _ => none
    let latex := do return s!"{← latex? x} = {← latex? v}"
    let source := s!"{x.source} = {v.source}"
    -- "k = k" is about two things that have the same name.
    return { source, text := if x.source == v.source then x.text else #[.math source latex] }

/-- The words for a move. Everything that Distill writes about a proof is here, and
`Tests.MovesRoundTrip` checks that it can read all of it back as the same move. -/
def Move.say (move : Move Formula Reason) : MetaM Phrase := Phrase.capitalize <$> go move
where go : Move Formula Reason → MetaM Phrase
  | .introduce items => do
    -- The kind of the objects, if one word fits all of them: "natural number".
    let kinds : List (Option SaidConcept) ← items.toList.filterMapM fun
      | .object x none => return some (← x.kind?)
      | .fact _ => return none
      | _ => return some none
    let kind? := match kinds with
      | some kind :: _ => if kinds.all fun k => k.any fun k : SaidConcept => k.one.source == kind.one.source then some kind else none
      | _ => none
    let ofKind (objects : List Phrase) : Phrase := match kind? with
      | none => listPhrases objects
      | some kind => listPhrases objects ++ " be " ++ (if objects.length == 1 then withArticle kind.one else kind.many)
    let introduced ← items.toList.mapM fun
      | .object x none => return (true, ← x.phrase)
      | .object x (some type) =>
        return (true, Core.say "{x} : {type}" [("x", ← x.phrase), ("type", ← type.phrase)])
      | .member f => return (true, ← f.phrase)
      | .fact f => return (false, ← f.asClaim)
      | .described _ f => return (true, ← f.phrase)
    let sayOne := fun (isObject, p) =>
      if isObject then Core.say "Let {it}." [("it", ofKind [p])] else Core.say "Suppose that {it}." [("it", p)]
    let sentences := introduced.map sayOne
    -- Distill source has a sentence for each, and the reader sees them joined.
    let source := joinSentences sentences "\n"
    let (objects, facts) := (introduced.filter (·.1), introduced.filter (!·.1))
    let slots := [("objects", ofKind (objects.map (·.2))), ("facts", listPhrases (facts.map (·.2)))]
    let inOrder := (introduced.dropWhile (·.1)).all (!·.1)
    let hasMember := items.any fun | .member _ => true | _ => false
    let shown :=
      if items.isEmpty then Core.say "Introduce the goal variables."
      else if !inOrder || (hasMember && items.size > 1) ||
          (facts.length > 1 && facts.any (·.2.hasWords)) then
        joinSentences sentences
      else if facts.isEmpty then
        Core.say (if hasMember || kind?.isSome then "Let {objects}." else "Let {objects} be arbitrary.") slots
      else if objects.isEmpty then Core.say "Suppose that {facts}." slots
      else Core.say "Let {objects} and suppose that {facts}." slots
    return shown.writtenAs source
  | .claim claims facts reason manner closes => do
    let r ← reason.say
    -- "Since P and Q, P and Q" would say everything twice.
    let facts := if claims.size == 1 && facts.size > 1 &&
      facts.all (claims[0]!.conjuncts.contains ·.expr) && claims[0]!.conjuncts.all fun p => facts.any (·.expr == p) then #[] else facts
    if let #[said] := claims then if ← said.isFalse then
      let slots := [("facts", ← sayFacts facts), ("by", r.after)]
      return Core.say (if facts.isEmpty then "This is a contradiction{by}."
        else "Since {facts}, we have a contradiction{by}.") slots
    let factsFirst := facts.isEmpty || r.statements.isEmpty
    let slots := [("claims", ← sayClaims claims),
      ("facts", ← sayFacts facts (before := if factsFirst then [] else r.statements)),
      ("by", if factsFirst then r.after else ""), ("names", r.names)]
    if closes then
      if manner == .known then
        let known := [("claims", ← listFormulas claims (Formula.asFact · (allInWords := claims.size == 1)))]
        return (Core.say "We already know that {claims}, which is what we needed to show." known).writtenAs
          (Core.say "Therefore, {claims}." slots)
      if manner == .inParticular then
        return Core.say "In particular, {claims}." [("claims", ← listFormulas claims (Formula.asFact · (allInWords := claims.size == 1)))]
      -- "Therefore" follows on from something. A reason comes first instead.
      if facts.isEmpty && !reason.isNone then return r.before ++ slots[0]!.2 ++ "."
      if r.isLeanName then return Core.say "By {names}, since {facts}, {claims}." slots
      return Core.say (if facts.isEmpty then "Therefore, {claims}{by}."
        else "Since {facts}, {claims}{by}.") slots
    let similarly := manner == .similarly
    return Core.say (match facts.isEmpty, similarly with
      | true, true => "Similarly, we have that {claims}{by}."
      | true, false => "We have that {claims}{by}."
      | false, true => "Similarly, because {facts}, we have that {claims}{by}."
      | false, false => "Because {facts}, we have that {claims}{by}.") slots
  | .apply objects result reason => do
    return Core.say "Applying this claim to {objects} gives {claim}{by}."
      [("objects", ← listFormulas objects), ("claim", ← result.asClaim), ("by", (← reason.say).after)]
  | .reduce goal reason facts => do
    let r ← reason.say
    let slots := [("goal", ← goal.asClaim), ("by", r.before),
      ("facts", ← sayFacts facts)]
    let said := Core.say (match reason.isNone, facts.isEmpty with
      | true, true => "It suffices to show that {goal}."
      | true, false => "Since {facts}, it suffices to show that {goal}."
      | false, true => "{by}it suffices to show that {goal}."
      | false, false => "{by}since {facts}, it suffices to show that {goal}.") slots
    if !goal.expr.consumeMData.isFalse || !reason.isNone || !facts.isEmpty then return said
    return { said with text := #[.text "It suffices to find a contradiction."] }
  | .prove goal _ => do
    if ← goal.isFalse then return "We derive a contradiction."
    -- The steps inside give the reason.
    return Core.say "We show that {goal}." [("goal", ← goal.asClaim)]
  | .split parts into reason => do
    let r ← reason.say
    let ps ← parts.toList.mapM (·.asClaim)
    let two := parts.size == 2
    let (source, shown) := match into with
      | .inclusions => ("We show both inclusions.", "{by}we show both inclusions: {parts}.")
      | .directions => ("We show both directions.", "{by}we show both directions: {parts}.")
      | .extensional =>
        if two then ("We prove both parts.", "{by}we show both parts: {parts}.")
        else ("We apply extensionality.", "{by}we apply extensionality.")
      | .parts =>
        let done := if two then "We prove both parts." else "We prove all parts."
        (if reason.isNone then done else r.before.source ++ done.decapitalize,
          if reason.isNone then "It suffices to show {numbered}."
          else "{by}it suffices to show {numbered}.")
    let numbered := ps.zipIdx.map fun (p, i) => (s!"({i + 1}) " : Phrase) ++ p
    let slots := [("by", r.before), ("parts", listPhrases ps), ("numbered", listPhrases numbered)]
    return { text := (Core.say shown slots).text, source }
  | .cases about count => do
    let count := count.elim "the possible cases" fun n => s!"{caseCountWord n} cases"
    let some about := about | return Core.say "We consider {cases}." [("cases", count)]
    let slots := [("about", ← about.asClaim), ("cases", (count : Phrase))]
    let isFact ← withMCtx about.mctx <| withLCtx about.lctx {} <| isProp about.expr
    if isFact then return Core.say "Since {about}, we consider {cases}." slots
    return Core.say "We consider {cases} for {about}." slots
  | .case facts objects => do
    let objects := listPhrases <| objects.toList.map fun x =>
      { text := #[.math (toString x)], source := toString x }
    let several := (withoutRepeats facts).size != 1
    if !several && objects.source.isEmpty then
      let fact ← facts[0]!.asClaim
      -- "Case n is even holds" has two verbs.
      return Core.say (if fact.hasWords then "In the case where {fact}:" else "Case {fact} holds.") [("fact", fact)]
    let verb := if several then "hold" else "holds"
    return Core.say (if objects.source.isEmpty then "Case {facts} {verb}."
      else "Case {facts} {verb} for some {objects}.")
      [("facts", ← sayFacts facts), ("verb", verb), ("objects", objects)]
  | .obtain objects facts sources reason => do
    -- "x ∈ A" is said together with the object.
    let isMember := objects.size == 1 && facts[0]?.any fun f =>
      f.expr.isAppOfArity ``Membership.mem 5 && f.expr.appArg! == objects[0]!.expr
    let (named, facts) := if isMember then (facts.extract 0 1, facts.extract 1) else (objects, facts)
    let r ← reason.say
    -- A definition says no more than what it is applied to.
    let r := if sources.isEmpty || reason.definition?.isNone then r else {}
    let slots := [("objects", ← listFormulas named), ("facts", ← sayClaims facts),
      ("sources", ← sayFacts sources), ("by", r.before)]
    let such := if facts.isEmpty then "" else " such that {facts}"
    if sources.isEmpty && facts.isEmpty && !isMember then
      return Core.say "Let {objects} be such an element." slots
    if sources.isEmpty && r.before.source.isEmpty then
      return Core.say (if isMember then s!"Choose \{objects}{such}." else s!"Let \{objects} be{such}.") slots
    let since := if sources.isEmpty then "" else "Since {sources}, "
    let sentence := Core.say s!"\{by}{since}we can choose \{objects}{such}." slots
    return if r.before.source.isEmpty then sentence else
      Core.say (s!"\{by}{since.decapitalize}we can choose \{objects}{such}.") slots
  | .define objects values => return Core.say "Let {given}." [("given", listPhrases (← givenValues objects values))]
  | .sameCase fact => return Core.say "The same argument works if {fact}." [("fact", ← fact.asClaim)]
  | .witness objects values works => do
    let given ← givenValues objects values
    return Core.say (if !works then "Take {given}."
      else if given.length == 1 then "We claim that {given} works." else "We claim that {given} work.")
      [("given", listPhrases given)]
  | .suppose contrary => do
    return Core.say "Suppose, for contradiction, that {fact}." [("fact", ← contrary.asClaim)]
  | .contradiction facts reason => do
    if facts.isEmpty then return Core.say "This is a contradiction{by}." [("by", (← reason.say).after)]
    return Core.say (if facts.size > 1 then "Since {facts}, we have a contradiction{by}."
      else "This contradicts the fact that {facts}{by}.")
      [("facts", ← sayFacts facts), ("by", (← reason.say).after)]
  | .contrapose none => return "We prove the contrapositive."
  | .contrapose (some goal) => do
    return Core.say "We prove the contrapositive: {goal}." [("goal", ← goal.asClaim)]
  | .induct none => return "We proceed by induction."
  | .induct (some object) => do
    return Core.say "We proceed by induction on {object}." [("object", ← object.phrase)]
  | .inductionCase isStep closes => return match isStep, closes with
    | false, false => "Base case:"
    | true, false => "Inductive step:"
    | false, true => "The base case is clear."
    | true, true => "The inductive step is clear."
  | .supposeFor object => do
    return Core.say "Suppose that the claim holds for {object}." [("object", ← object.phrase)]
  | .wlog fact => do
    return Core.say "Without loss of generality, suppose that {fact}." [("fact", ← fact.asClaim)]
  | .done => return "We are done."
  | .omit => return ("Proof omitted (gap)." : Phrase).writtenAs "Proof omitted."
  | .calculate start links => do
    let mut chain ← start.phrase
    for link in links do
      let some symbol := ← link.claim.symbol? | return {}
      chain := chain ++ " " ++ relationPhrase symbol ++ " " ++ (← link.right.phrase)
      let facts ← sayFacts link.facts
      let r ← link.reason.say
      let slots := [("facts", facts), ("by", r.names), ("definition", r.after)]
      if link.facts.any link.claim.same then
        chain := chain ++ " (by assumption)"
        continue
      chain := chain ++ match link.facts.isEmpty, r.names.source.isEmpty with
        | true, true => ""
        | false, true => Core.say " (since {facts})" slots
        | true, false => Core.say " (by {by})" slots
        | false, false => Core.say " (by {by}, since {facts})" slots
    return Core.say "We have {chain}." [("chain", chain)]
  | .addUp terms => do
    let terms ← terms.toList.mapM fun (times?, term) => do
      let term ← term.asFact
      let some times := times? | return term
      return Core.say "{times} times {term}" [("times", ← times.phrase), ("term", term)]
    return Core.say (if terms.length == 1 then "This contradicts {terms}."
      else "Adding {terms} gives a contradiction.") [("terms", listPhrases terms)]
  | .shortened => return "The rest is long and is not shown."

end Distill.Core
