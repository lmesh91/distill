import Distill.Core.Hover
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

/-- One step of a proof. `φ` is the type of its formulas, and `ρ` the type of its reasons. -/
inductive Move (φ ρ : Type) where
  | introduce (items : Array (Intro φ))
  /-- `claims` follow from `facts`. `closes` if the claim is what we had to show. -/
  | claim (claims facts : Array φ) (reason : ρ) (manner : Manner) (closes : Bool)
  /-- `claim` follows from the last general claim, for these particular `objects`. -/
  | apply (objects : Array φ) (claim : φ) (reason : ρ)
  /-- It suffices to show `goal`. -/
  | reduce (goal : φ) (reason : ρ)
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
  /-- There are `objects` with these `facts`, because of `sources`. This is either what was to be
  shown, or a claim that names the objects. -/
  | exist (objects facts sources : Array φ) (reason : ρ)
  /-- What the goal says exists: these `values` for `objects`. `works` if nothing is left to show. -/
  | witness (objects values : Array φ) (works : Bool)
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
  deriving Inhabited

/-! ## Reasons -/

/-- How to refer to a theorem. -/
inductive TheoremName where
  | named (phrase : String)
  | leanName
  /-- By what it says, if that is short. -/
  | statement (f : Formula)
  | unnamed
  deriving Inhabited

structure Citation where
  declName : Name
  name : TheoremName
  deriving Inhabited

/-- Why a step holds: theorems, or else unfolding a definition. -/
structure Reason where
  theorems : Array Citation := #[]
  definition? : Option NameEntry := none
  deriving Inhabited

def Reason.isNone (r : Reason) : Bool := r.theorems.isEmpty && r.definition?.isNone

private structure SaidCitation where
  phrase : Phrase
  isStatement := false
  isLeanName := false

private def Citation.say (c : Citation) : MetaM SaidCitation := do
  let unnamed := theoremPhrase c.declName "a lemma from the Lean library"
  match c.name with
  | .named phrase => return { phrase := ← theoremPhrase c.declName phrase }
  | .leanName =>
    let name := toString c.declName
    return { phrase := ← theoremPhrase c.declName name (.code name), isLeanName := true }
  | .unnamed => return { phrase := ← unnamed }
  | .statement f =>
    let s ← f.print
    if s.isEmpty || s.length > 60 || s.contains '\n' then return { phrase := ← unnamed }
    return { phrase := ← theoremPhrase c.declName s (.math s), isStatement := true }

/-- The reason in three grammatical forms. -/
private structure SaidReason where
  /-- After a claim: " by extensionality", or nothing. -/
  after : Phrase := ""
  /-- Before one: "By extensionality, ", or nothing. -/
  before : Phrase := ""
  names : Phrase := ""
  /-- It has a name that only Lean uses, which reads better at the start of a sentence. -/
  isLeanName := false

private def Reason.say (r : Reason) : MetaM SaidReason := do
  if !r.theorems.isEmpty then
    let cited ← r.theorems.toList.mapM (·.say)
    let names := listPhrases (cited.map (·.phrase))
    let isStatement := cited.all (·.isStatement)
    return {
      after := (if isStatement then " since " else " by ") ++ names
      before := (if isStatement then "Since " else "By ") ++ names ++ ", "
      names, isLeanName := cited.any (·.isLeanName) }
  let some d := r.definition? | return {}
  return {
    after := " by the " ++ (← definitionPhrase d.declName s!"definition of {d.phrase}")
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
      | .fact f => return (false, ← f.phrase)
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
      else if !inOrder || (hasMember && items.size > 1) then
        joinSentences sentences
      else if facts.isEmpty then Core.say "Let {objects}." slots
      else if objects.isEmpty then Core.say "Suppose that {facts}." slots
      else Core.say "Let {objects} and suppose that {facts}." slots
    return { text := shown.text, source }
  | .claim claims facts reason manner closes => do
    let r ← reason.say
    let slots := [("claims", ← listFormulas claims), ("facts", ← listFormulas facts Formula.asFact),
      ("by", r.after), ("names", r.names)]
    if closes then
      if manner == .known then
        let known := [("claims", ← listFormulas claims Formula.asFact)]
        return {
          text := (Core.say "We already know that {claims}, which is what we needed to show." known).text
          source := (Core.say "Therefore, {claims}." slots).source }
      if manner == .inParticular then
        return Core.say "In particular, {claims}." [("claims", ← listFormulas claims Formula.asFact)]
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
      [("objects", ← listFormulas objects), ("claim", ← result.phrase), ("by", (← reason.say).after)]
  | .reduce goal reason => do
    let r ← reason.say
    let slots := [("goal", ← goal.phrase), ("by", r.before)]
    return Core.say (if reason.isNone then "It suffices to show that {goal}."
      else "{by}it suffices to show that {goal}.") slots
  | .prove goal reason => do
    let r ← reason.say
    let goal := [("goal", ← goal.phrase)]
    let sentence := Core.say "We show that {goal}." goal
    if reason.theorems.isEmpty then return sentence
    -- The steps inside give the reason in the source.
    return { sentence with
      text := (Core.say "We show that {goal} (by {names})." (("names", r.names) :: goal)).text }
  | .split parts into reason => do
    let r ← reason.say
    let ps ← parts.toList.mapM (·.phrase)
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
    let slots := [("about", ← about.phrase), ("cases", (count : Phrase))]
    let isFact ← withMCtx about.mctx <| withLCtx about.lctx {} <| isProp about.expr
    if isFact then return Core.say "Since {about}, we consider {cases}." slots
    return Core.say "We consider {cases} for {about}." slots
  | .case facts objects => do
    let objects := listPhrases <| objects.toList.map fun x =>
      { text := #[.math (toString x)], source := toString x }
    let verb := if (withoutRepeats facts).size == 1 then "holds" else "hold"
    return Core.say (if objects.source.isEmpty then "Case {facts} {verb}."
      else "Case {facts} {verb} for some {objects}.")
      [("facts", ← listFormulas facts Formula.asFact), ("verb", verb), ("objects", objects)]
  | .obtain objects facts sources reason => do
    -- "x ∈ A" is said together with the object.
    let isMember := objects.size == 1 && facts[0]?.any fun f =>
      f.expr.isAppOfArity ``Membership.mem 5 && f.expr.appArg! == objects[0]!.expr
    let (named, facts) := if isMember then (facts.extract 0 1, facts.extract 1) else (objects, facts)
    let r ← reason.say
    let slots := [("objects", ← listFormulas named), ("facts", ← listFormulas facts),
      ("sources", ← listFormulas sources Formula.asFact), ("by", r.before)]
    let such := if facts.isEmpty then "" else " such that {facts}"
    if sources.isEmpty && facts.isEmpty && !isMember then
      return Core.say "Let {objects} be such an element." slots
    if sources.isEmpty && r.before.source.isEmpty then
      return Core.say (if isMember then s!"Choose \{objects}{such}." else s!"Let \{objects} be{such}.") slots
    let since := if sources.isEmpty then "" else "Since {sources}, "
    let sentence := Core.say s!"\{by}{since}we can choose \{objects}{such}." slots
    return if r.before.source.isEmpty then sentence else
      Core.say (s!"\{by}{since.decapitalize}we can choose \{objects}{such}.") slots
  | .exist objects facts sources reason => do
    let r ← reason.say
    let slots := [("objects", ← listFormulas objects), ("facts", ← listFormulas facts),
      ("sources", ← listFormulas sources Formula.asFact), ("by", r.after)]
    return Core.say (if sources.isEmpty then "Then {facts} for some {objects}{by}."
      else "Since {sources}, {facts} for some {objects}{by}.") slots
  | .witness objects values works => do
    let given ← (objects.zip values).toList.mapM fun (x, v) => do
      return Core.say "{x} = {v}" [("x", ← x.phrase), ("v", ← v.phrase)]
    return Core.say (if !works then "Take {given}."
      else if given.length == 1 then "We claim that {given} works." else "We claim that {given} work.")
      [("given", listPhrases given)]
  | .suppose contrary => do
    return Core.say "Suppose, for contradiction, that {fact}." [("fact", ← contrary.phrase)]
  | .contradiction facts reason => do
    if facts.isEmpty then return Core.say "This is a contradiction{by}." [("by", (← reason.say).after)]
    return Core.say "This contradicts the fact that {facts}{by}."
      [("facts", ← listFormulas facts Formula.asFact), ("by", (← reason.say).after)]
  | .contrapose none => return "We prove the contrapositive."
  | .contrapose (some goal) => do
    return Core.say "We prove the contrapositive: {goal}." [("goal", ← goal.phrase)]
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
    return Core.say "Without loss of generality, suppose that {fact}." [("fact", ← fact.phrase)]
  | .done => return "We are done."
  | .omit => return { text := #[.text "Proof omitted (gap)."], source := "Proof omitted." }

end Distill.Core
