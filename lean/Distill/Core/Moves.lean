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
  /-- Consider the cases of `disjunction`, or whether some proposition holds. -/
  | cases (disjunction : Option φ) (count : Nat)
  /-- The case that gives `facts`, about `objects`. -/
  | case (facts : Array φ) (objects : Array Name)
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
  return some (← theoremPhrase c.declName s (.math s))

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

/-! ## Moves in words -/

/-- The words for a move. Everything that Distill writes about a proof is here, and
`Tests.MovesRoundTrip` checks that it can read all of it back as the same move. -/
def Move.say : Move Formula Reason → MetaM Phrase
  | .introduce items => do
    let introduced ← items.toList.mapM fun
      | .object x none => return (true, ← x.phrase)
      | .object x (some type) =>
        return (true, Core.say "{x} : {type}" [("x", ← x.phrase), ("type", ← type.phrase)])
      | .member f => return (true, ← f.phrase)
      | .fact f => return (false, ← f.asClaim)
      | .described _ f => return (true, ← f.phrase)
    let sayOne := fun (isObject, p) =>
      Core.say (if isObject then "Let {it}." else "Suppose that {it}.") [("it", p)]
    let sentences := introduced.map sayOne
    -- Distill source has a sentence for each, and the reader sees them joined.
    let source := "\n".intercalate (sentences.map (·.source))
    let (objects, facts) := (introduced.filter (·.1), introduced.filter (!·.1))
    let slots := [("objects", listPhrases (objects.map (·.2))), ("facts", listPhrases (facts.map (·.2)))]
    let inOrder := (introduced.dropWhile (·.1)).all (!·.1)
    let hasMember := items.any fun | .member _ => true | _ => false
    let shown :=
      if items.isEmpty then Core.say "Introduce the goal variables."
      else if !inOrder || (hasMember && items.size > 1) ||
          (facts.length > 1 && facts.any (·.2.hasWords)) then
        joinSentences sentences
      else if facts.isEmpty then Core.say "Let {objects}." slots
      else if objects.isEmpty then Core.say "Suppose that {facts}." slots
      else Core.say "Let {objects} and suppose that {facts}." slots
    return { text := shown.text, source }
  | .claim claims facts reason manner closes => do
    let r ← reason.say
    -- "Since P and Q, P and Q" would say everything twice.
    let facts := if claims.size == 1 && facts.size > 1 &&
      facts.all (claims[0]!.conjuncts.contains ·.expr) && claims[0]!.conjuncts.all fun p => facts.any (·.expr == p) then #[] else facts
    let factsFirst := facts.isEmpty || r.statements.isEmpty
    let slots := [("claims", ← sayClaims claims),
      ("facts", ← sayFacts facts (before := if factsFirst then [] else r.statements)),
      ("by", if factsFirst then r.after else ""), ("names", r.names)]
    if closes then
      if manner == .known then
        let known := [("claims", ← listFormulas claims (Formula.asFact · (allInWords := claims.size == 1)))]
        return {
          text := (Core.say "We already know that {claims}, which is what we needed to show." known).text
          source := (Core.say "Therefore, {claims}." slots).source }
      if manner == .inParticular then
        return Core.say "In particular, {claims}." [("claims", ← listFormulas claims (Formula.asFact · (allInWords := claims.size == 1)))]
      if r.isLeanName then
        return Core.say (if facts.isEmpty then "By {names}, {claims}."
          else "By {names}, since {facts}, {claims}.") slots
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
    return Core.say (match reason.isNone, facts.isEmpty with
      | true, true => "It suffices to show that {goal}."
      | true, false => "Since {facts}, it suffices to show that {goal}."
      | false, true => "{by}it suffices to show that {goal}."
      | false, false => "{by}since {facts}, it suffices to show that {goal}.") slots
  | .prove goal reason => do
    let r ← reason.say
    let goal := [("goal", ← goal.asClaim)]
    let sentence := Core.say "We show that {goal}." goal
    if reason.theorems.isEmpty then return sentence
    -- The steps inside give the reason in the source.
    return { sentence with
      text := (Core.say "We show that {goal} (by {names})." (("names", r.names) :: goal)).text }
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
  | .cases disjunction count => do
    let some words := caseCountWord? count | return ""
    let some d := disjunction | return Core.say "We consider {n} cases." [("n", words)]
    return Core.say "Since {disjunction}, we consider {n} cases."
      [("disjunction", ← d.asClaim), ("n", words)]
  | .case facts objects => do
    let objects := listPhrases <| objects.toList.map fun x =>
      { text := #[.math (toString x)], source := toString x }
    let verb := if (withoutRepeats facts).size == 1 then "holds" else "hold"
    return Core.say (if objects.source.isEmpty then "Case {facts} {verb}."
      else "Case {facts} {verb} for some {objects}.")
      [("facts", ← sayFacts facts), ("verb", verb), ("objects", objects)]
  | .done => return "We are done."
  | .omit => return { text := #[.text "Proof omitted (gap)."], source := "Proof omitted." }
  | .calculate start links => do
    let mut chain ← start.phrase
    for link in links do
      let some symbol := ← link.claim.symbol? | return {}
      chain := chain ++ " " ++ mathPhrase symbol ++ " " ++ (← link.right.phrase)
      let facts ← listFormulas link.facts Formula.asFact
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
