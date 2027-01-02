import Distill.Core.Citations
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
  /-- It is only stated, as in the outline of a proof: "If P, then Q." -/
  | stated
  /-- It is stated after its converse. -/
  | conversely
  /-- It follows from what was just said: "So P." -/
  | next
  deriving Inhabited, BEq

/-- What a goal is split into. -/
inductive Parts where
  | inclusions
  | directions
  | parts
  /-- What is enough for the goal, which does not say so itself. -/
  | enough
  /-- The parts that are left after some have been shown. -/
  | others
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
  /-- What the goal says exists: these `values` for `objects`. `works` if nothing is left to show. `facts` say why a
  counterexample is one. -/
  | witness (objects values : Array φ) (works : Bool) (facts : Array φ := #[])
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
  /-- Show the goal by induction on `object`, or on the only thing in it that this makes sense for. In a strong
  induction the goal is supposed for everything smaller. -/
  | induct (object : Option φ) (isStrong : Bool)
  /-- The base case of an induction, or its step. `closes` if there is nothing to say about it. -/
  | inductionCase (isStep closes : Bool)
  /-- Suppose that what we show by induction holds for `object`. This is `fact`, if Lean says it. -/
  | supposeFor (object : φ) (fact? : Option φ := none)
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
  /-- By what it says in general, as a library puts it. -/
  | fact (sentence : String)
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
  /-- Facts that the reader is only reminded of: "by assumption". See `FactOrigin`. -/
  known : Array Formula := #[]
  deriving Inhabited

def Reason.isNone (r : Reason) : Bool :=
  r.theorems.isEmpty && r.definition?.isNone && r.method?.isNone && r.known.isEmpty

/-- All its theorems are said by what they say, as in "as squares are never negative". -/
private def Reason.saysOnlyFacts (r : Reason) : Bool :=
  !r.theorems.isEmpty && r.theorems.all (·.name matches .fact _)

/-- The words that need "the" before them: "by the triangle inequality", but "by associativity". -/
private def takesArticle (name : String) : Bool :=
  let head := (((name.splitOn " of ").headD "").splitOn " for ").headD ""
  (head.splitOn "'s").length == 1 && !name.startsWith "the " &&
    ["inequality", "theorem", "lemma", "law", "principle", "formula", "criterion", "identity", "algorithm",
     "property", "test", "rule"].contains ((head.splitOn " ").getLastD "")

/-- A theorem by the name that a proof in Lean gives it. -/
def leanTheoremPhrase (declName : Name) : MetaM Phrase :=
  let name := toString (privateToUserName declName)
  theoremPhrase declName name (.code name)

/-- A theorem by its name in English, or else in Lean. -/
private def Citation.byName (c : Citation) : MetaM Phrase := do
  if let .named phrase := c.name then
    let said ← theoremPhrase c.declName phrase
    return if takesArticle phrase then said.shownAs ("the " ++ said) else said
  leanTheoremPhrase c.declName

/-- What a theorem says, if that is short enough to be a reason. -/
private def Citation.statement? (c : Citation) : MetaM (Option Phrase) := do
  let .statement f := c.name | return none
  let said ← f.asClaim
  if said.source.isEmpty || said.source.length > 60 || said.source.contains '\n' then return none
  let link := (← theoremPhrase c.declName said.source).text
  let linked (words : RichText) : RichText := link.map fun
    | .atom info _ => .atom info words
    | part => part
  return some { said with text := linked said.text, sourceText? := said.sourceText?.map linked }

/-- What a theorem says in general, if a library says it. -/
private def Citation.fact? (c : Citation) : MetaM (Option Phrase) := do
  let .fact sentence := c.name | return none
  let written ← theoremPhrase c.declName sentence
  return some <| written.shownAs { text := written.text.map fun
    | .atom info _ => .atom info (factText sentence)
    | part => part }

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
  /-- In a calculation: "by algebra", or "as closed sets are complements of open ones". -/
  inside : Phrase := ""

/-- "homomorphisms preserve products and inverses": facts that differ in one word share the others. -/
private def listFacts (facts : List Phrase) : Phrase :=
  let start (p : Phrase) := " ".intercalate (p.source.splitOn " ").dropLast
  let last (p : Phrase) := (p.source.splitOn " ").getLast!
  match facts with
  | p :: q :: _ =>
    if facts.all (start · == start p) && !p.source.contains '$' && last p != last q then
      listPhrases facts |>.shownAs ((start p ++ " " : String) ++ listPhrases (facts.map fun p =>
        { source := last p, text := p.text.map fun
          | .atom info _ => .atom info #[.text (last p)]
          | part => part }))
    else listPhrases facts
  | _ => listPhrases facts

private partial def Reason.say (r : Reason) : MetaM SaidReason := do
  if !r.known.isEmpty then
    let known := listPhrases (← formulaPhrases r.known Formula.sayOrigin)
    let rest ← say { r with known := #[] }
    if rest.inside.source.isEmpty then
      return { after := " by " ++ known, before := "By " ++ known ++ ", ", names := known, inside := "by " ++ known }
    -- "by assumption and algebra", "by assumption, as squares are never negative"
    let isNoun := rest.statements.isEmpty && !r.saysOnlyFacts
    if isNoun then
      let names := known ++ " and " ++ rest.names
      return { after := " by " ++ names, before := "By " ++ names ++ ", ", names, inside := "by " ++ names }
    return { rest with
      names := known ++ ", " ++ rest.inside, inside := "by " ++ known ++ ", " ++ rest.inside
      after := " by " ++ known ++ ", " ++ rest.inside, before := "By " ++ known ++ ", and " ++ rest.inside ++ ", " }
  if !r.theorems.isEmpty then
    let statements ← r.theorems.toList.mapM (·.statement?)
    if statements.all (·.isSome) then
      let statements := statements.filterMap id
      let names := listPhrases statements
      return { statements, after := " since " ++ names, before := "Since " ++ names ++ ", ", names, inside := "since " ++ names }
    let (facts, named) := r.theorems.partition (·.name matches .fact _)
    let names := listPhrases (← named.toList.mapM (·.byName))
    let facts := listFacts (← facts.toList.filterMapM (·.fact?))
    let isLeanName := named.any fun c => !(c.name matches .named _)
    if facts.source.isEmpty then
      return { after := " by " ++ names, before := "By " ++ names ++ ", ", names, isLeanName, inside := "by " ++ names }
    if named.isEmpty then
      return { after := ", as " ++ facts, before := "As " ++ facts ++ ", ", names := facts, inside := "as " ++ facts }
    return {
      names := names ++ ", and as " ++ facts, inside := "by " ++ names ++ ", and as " ++ facts
      after := " by " ++ names ++ ", as " ++ facts, before := "By " ++ names ++ ", and as " ++ facts ++ ", " }
  if let some m := r.method? then
    return { after := s!" by {m.name}", before := s!"By {m.name}, ", names := m.name, inside := s!"by {m.name}" }
  let some d := r.definition? | return {}
  let name ← definitionPhrase d.declName s!"definition of {d.phrase}"
  return {
    names := "the " ++ name
    inside := "by the " ++ name
    after := " by the " ++ name
    before := "By the definition of " ++ (← definitionPhrase d.declName d.phrase) ++ ", " }

/-- Formulas next to each other as one. -/
def joinedLatex (text : RichText) : String :=
  String.join <| text.toList.map fun
    | .math s latex? => latex?.getD s
    | part => part.plain

private def joinFormulas (text : RichText) (source : String) : RichText := #[.math source (joinedLatex text)]

private def relationPhrase (symbol : String) : Phrase :=
  let latex := [("=", "="), ("≤", "\\le"), ("<", "<"), ("≥", "\\ge"), (">", ">"), ("↔", "\\iff"), ("⊆", "\\subseteq"),
    ("∣", "\\mid"), ("≠", "\\neq")].lookup symbol
  -- A chain of equivalences is about propositions, which are said in words.
  if symbol == "↔" then { text := #[.text "if and only if"], source := symbol, sourceText? := some #[.math symbol latex] }
  else { text := #[.math symbol latex], source := symbol }

/-! ## Moves in words -/

/-- What a sentence speaks of, but for what only repeats the steps around it -/
def Move.formulas : Move φ ρ → Array φ
  | .claim claims facts _ _ _ => claims ++ facts
  | .apply objects said _ => objects.push said
  | .reduce goal _ facts => facts.push goal
  | .prove goal _ => #[goal]
  | .split parts _ _ => parts
  | .case facts _ => facts
  | .obtain objects facts sources _ => objects ++ facts ++ sources
  | .witness objects values _ facts => objects ++ values ++ facts
  | .define objects values => objects ++ values
  | .suppose fact | .sameCase fact | .wlog fact => #[fact]
  | .contradiction facts _ => facts
  | .contrapose goal => goal.toArray
  | .cases about _ | .induct about _ => about.toArray
  | .supposeFor object fact? => #[object] ++ fact?.toArray
  | .calculate start links => links.foldl (init := #[start]) fun out link => out.push link.claim ++ link.facts
  | .addUp terms => terms.flatMap fun (a, b) => a.toArray.push b
  | .introduce _ | .inductionCase _ _ | .done | .omit | .shortened => #[]

/-- The same move with other reasons. -/
def Move.mapReason (f : ρ → ρ) : Move φ ρ → Move φ ρ
  | .claim claims facts reason manner closes => .claim claims facts (f reason) manner closes
  | .apply objects said reason => .apply objects said (f reason)
  | .reduce goal reason facts => .reduce goal (f reason) facts
  | .prove goal reason => .prove goal (f reason)
  | .split parts into reason => .split parts into (f reason)
  | .obtain objects facts sources reason => .obtain objects facts sources (f reason)
  | .contradiction facts reason => .contradiction facts (f reason)
  | .calculate start links => .calculate start (links.map fun l => { l with reason := f l.reason })
  | m => m

/-- Whether a reason says what a theorem says, and not its name. -/
private def Reason.saysFact (r : Reason) : Bool := r.theorems.any (·.name matches .fact _)

/-- For the source: a theorem that a reader knows by what it says is found by its name. -/
private def Reason.byName (r : Reason) : Reason :=
  { r with theorems := r.theorems.map fun c => if c.name matches .fact _ then { c with name := .leanName } else c }

/-- The reasons that a move gives. -/
def Move.reasons : Move φ ρ → Array ρ
  | .claim _ _ r _ _ | .apply _ _ r | .reduce _ r _ | .prove _ r | .split _ _ r | .obtain _ _ _ r | .contradiction _ r => #[r]
  | .calculate _ links => links.map (·.reason)
  | _ => #[]

/-- The same move, without the facts that have an origin among what it rests on: the reason has them. -/
private def Move.byOrigin (move : Move Formula Reason) : Move Formula Reason :=
  let split (facts : Array Formula) (r : Reason) : Array Formula × Reason :=
    let (known, facts) := facts.partition fun f => f.origin? matches some (.choice _) | some .assumption | some .inductiveHypothesis
    (facts, { r with known })
  match move with
  | .claim claims facts r manner closes => let (facts, r) := split facts r; .claim claims facts r manner closes
  | .reduce goal r facts => let (facts, r) := split facts r; .reduce goal r facts
  | .obtain objects facts sources r =>
    let (sources, r') := split sources r
    -- A definition says no more than what it is applied to.
    .obtain objects facts sources (if r'.known.isEmpty then r' else { r' with definition? := none })
  | m => m

/-- Whether an object is shown by another name than its own, because that is taken. -/
private def isRenamed (x : Formula) (shown : String) : Bool :=
  ((x.expr.fvarId?.bind x.lctx.find?).map fun d => toString d.userName != shown).getD false


/-- "x = 3" for each object with its value. -/
private def givenValues (objects values : Array Formula) : MetaM (List Phrase) :=
  (objects.zip values).toList.mapM fun (x, v) => do
    let x' := x
    let (x, v) := (← x.phrase, ← v.phrase)
    let source := s!"{x.source} = {v.source}"
    let latex? (p : Phrase) := match p.text with | #[.math _ latex?] => latex? | _ => none
    let latex := do return s!"{← latex? x} = {← latex? v}"
    let both : Phrase :=
      { source, text := if latex.isSome then #[.math source latex] else joinFormulas (x.text ++ #[.math " = "] ++ v.text) source }
    -- If the name is taken, it means something else to the reader.
    return if x.source == v.source || isRenamed x' x.source then both.shownAs v else both

/-- The objects and `m`, if this says that m is as small as possible: "for all a' and b', if they are a solution, then a + b ≤ a' + b'". A solution is what the objects
themselves are known to be: "a ≤ x for every x ∈ S" says so only if a ∈ S, and if that is all that is said of a. -/
private def smallest? (fact : Formula) : MetaM (Option (List Name × Formula)) := withLCtx fact.lctx #[] do
  forallTelescope fact.expr fun xs body => do
    let (``LE.le, #[_, _, least, other]) := body.consumeMData.getAppFnArgs | return none
    let ys ← xs.filterM fun x => return !(← isProp (← inferType x))
    -- Something has to be known of a solution, or this says only that a number is the smallest one of all.
    if ys.isEmpty || ys.size == xs.size then return none
    let rec go (a b : Expr) (found : List (Expr × Expr)) : Option (List (Expr × Expr)) :=
      if ys.contains b then if found.any fun (y, x) => y == b && x != a then none else if a.isFVar then some ((b, a) :: found) else none
      else match a, b with
        | .app f x, .app g y => (go f g found).bind (go x y)
        | .mdata _ a, b | a, .mdata _ b => go a b found
        | a, b => if a == b then some found else none
    let some pairs := go least other [] | return none
    if pairs.isEmpty then return none
    let isSolution ← withoutModifyingState do
      let values ← ys.mapM fun y => do match pairs.lookup y with
        | some x => return x
        | none => mkFreshExprMVar (← inferType y)
      let conditions ← (xs.filter (!ys.contains ·)).flatMapM fun h => do return conjunctsOf ((← inferType h).replaceFVars ys values)
      let mut known := #[]
      for d in fact.lctx do
        let type ← instantiateMVars d.type
        if !d.isImplementationDetail && type != fact.expr && (← isProp type) then known := known ++ conjunctsOf type
      let isMet ← conditions.allM fun p => known.anyM fun q => withReducible (isDefEq p q)
      let conditions ← conditions.mapM (instantiateMVars ·)
      let objects := pairs.map (·.2)
      return isMet && known.all fun q => conditions.contains q || !objects.any fun x => (q.find? (· == x)).isSome
    unless isSolution do return none
    let objects ← ys.toList.filterMapM fun y => (pairs.lookup y).mapM fun x => x.fvarId!.getUserName
    return some (if objects.length == ys.size then objects else [], { fact with expr := least })

/-- Whether a fact says that what is known of some objects is known of no smaller ones -/
def saysSmallest (fact : Formula) : MetaM Bool := return (← smallest? fact).isSome

/-- The words for a move. Everything that Distill writes about a proof is here, and
`Tests.MovesRoundTrip` checks that it can read all of it back as the same move. -/
def Move.say (move : Move Formula Reason) : MetaM Phrase := do
  let shown := move.byOrigin
  let said ← Phrase.capitalize <$> go shown
  if !shown.reasons.any fun r => r.saysFact || !r.known.isEmpty then return said
  return said.writtenAs (← Phrase.capitalize <$> go (move.mapReason (·.byName)))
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
    let ofKind (objects : List Phrase) (kind? := kind?) : Phrase := match kind? with
      | none => listPhrases objects
      | some kind => listPhrases objects ++ " be " ++ (if objects.length == 1 then withArticle kind.one else kind.many)
    let say_ (items : Array (Intro Formula)) : MetaM (List (Bool × Phrase × Option SaidConcept)) := items.toList.mapM fun
      | .object x none => return (true, ← x.phrase, ← x.kind?)
      | .object x (some type) =>
        return (true, Core.say "{x} : {type}" [("x", ← x.phrase), ("type", ← type.phrase)], none)
      | .member f => do
        return (true, ← (← f.printing (asNoun? f.expr)).getDM f.phrase, none)
      | .fact f => return (false, ← f.asClaim, none)
      | .described _ f => return (true, ← f.phrase, none)
    let sayOne := fun (isObject, p, kind?) =>
      if isObject then Core.say "Let {it}." [("it", ofKind [p] kind?)] else Core.say "Suppose that {it}." [("it", p)]
    -- Distill source has a sentence for each fact and for objects of each kind, and the reader sees them joined.
    let alike := (← say_ items).foldl (init := []) fun (out : List (List Phrase × (Bool × Phrase × Option SaidConcept))) item =>
      match out.getLast?, item with
      | some (objects, first@(true, _, some kind)), (true, x, some kind') =>
        if kind.one.source == kind'.one.source then out.dropLast ++ [(objects ++ [x], first)] else out ++ [([x], item)]
      | _, _ => out ++ [([item.2.1], item)]
    let source := joinSentences (alike.map fun (objects, item) => if objects.length > 1 then
      Core.say "Let {it}." [("it", ofKind objects item.2.2)] else sayOne item) "\n"
    -- "Let ε > 0", as the goal has just said what `ε` is.
    let items := items.foldl (init := #[]) fun out item => match out.back?, item with
      | some (.object x none), .fact f => if isBoundOn x.expr f.expr then out.pop.push (.member f) else out.push item
      | _, _ => out.push item
    let introduced ← say_ items
    let sentences := introduced.map sayOne
    let (objects, facts) := (introduced.filter (·.1), introduced.filter (!·.1))
    let slots := [("objects", ofKind (objects.map (·.2.1))), ("facts", listPhrases (facts.map (·.2.1)))]
    let inOrder := (introduced.dropWhile (·.1)).all (!·.1)
    let hasMember := items.any fun | .member _ => true | _ => false
    let shown :=
      if items.isEmpty then Core.say "Introduce the goal variables."
      else if !inOrder || (hasMember && items.size > 1) ||
          (facts.length > 1 && facts.any (·.2.1.hasWords)) then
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
      if manner == .stated then return "This leads to a contradiction."
      let slots := [("facts", ← sayFacts facts), ("by", r.after)]
      if (followsWord? facts).isSome then
        return (Core.say "Since {facts}, we have a contradiction{by}." slots).shownAs (Core.say "This is a contradiction{by}." slots)
      return Core.say (if facts.isEmpty then "This is a contradiction{by}."
        else "Since {facts}, we have a contradiction{by}.") slots
    if manner == .next && facts.isEmpty then return Core.say "So {claims}{by}." [("claims", ← sayClaims claims), ("by", r.after)]
    if manner matches .stated | .conversely then
      let said := (← sayClaims claims) ++ r.after ++ "."
      return if manner == .conversely then "Conversely, " ++ said else said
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
      if let some word := followsWord? facts then if factsFirst then
        return (Core.say "Since {facts}, {claims}{by}." slots).shownAs (Core.say (word ++ " {claims}{by}.") slots)
      if r.isLeanName then return Core.say "By {names}, since {facts}, {claims}." slots
      return Core.say (if facts.isEmpty then "Therefore, {claims}{by}."
        else "Since {facts}, {claims}{by}.") slots
    let similarly := manner == .similarly
    -- "Because P and Q, we have that P" tells the reader nothing.
    if !closes && facts.size == 1 && reason.isNone && claims.all (fun c => facts[0]!.conjuncts.contains c.expr) then return {}
    -- Two ways to write the same, such as `¬ 0 ≤ x` and `x < 0`, or the same with a cast.
    let about (f : Formula) := (collectFVars {} f.expr).fvarIds.qsort (·.name.quickLt ·.name)
    let mayBeSame (f : Formula) := claims.size == 1 && about f == about claims[0]!
    if ← (facts.filter mayBeSame).anyM fun f => return joinedLatex (← f.asClaim).text == joinedLatex slots[0]!.2.text then return {}
    let said := Core.say (match facts.isEmpty, similarly with
      | true, true => "Similarly, we have that {claims}{by}."
      | true, false => "We have that {claims}{by}."
      | false, true => "Similarly, because {facts}, we have that {claims}{by}."
      | false, false => "Because {facts}, we have that {claims}{by}.") slots
    if let (some word, true, false) := (followsWord? facts, factsFirst, similarly) then
      return said.shownAs (Core.say (word ++ " {claims}{by}.") slots)
    return said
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
    if reason.definition?.isSome && !facts.isEmpty then
      -- The fact names the definition: "Since f is injective, it suffices to show that f a = f b."
      return Core.say "Since {facts}, it suffices to show that {goal}." slots
    if !goal.expr.consumeMData.isFalse || !reason.isNone || !facts.isEmpty then return said
    return said.shownAs "It suffices to find a contradiction."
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
      -- The goal says what they are.
      | .directions => ("We show both directions.", "{by}we show both directions.")
      | .extensional =>
        if two then ("We prove both parts.", "{by}we show both parts: {parts}.")
        else ("We apply extensionality.", "{by}we apply extensionality.")
      | .others => (if two then "We prove both parts." else "We prove all parts.", "{by}we show the other parts.")
      | .enough => (if two then "We prove both parts." else "We prove all parts.", "{by}it suffices to show {numbered}.")
      | .parts =>
        let done := if two then "We prove both parts." else "We prove all parts."
        (if reason.isNone then done else "{by}" ++ done.decapitalize,
          if reason.isNone then (if two then "We show both parts." else "We show all parts.")
          else "{by}it suffices to show {numbered}.")
    let numbered := ps.zipIdx.map fun (p, i) => (s!"({i + 1}) " : Phrase) ++ p
    let slots := [("by", r.before), ("parts", listPhrases ps), ("numbered", listPhrases numbered)]
    return (Core.say shown slots).writtenAs (Core.say source slots)
  | .cases about count => do
    let count := count.elim "the possible cases" fun n => s!"{caseCountWord n} cases"
    let some about := about | return Core.say "We consider {cases}." [("cases", count)]
    let slots := [("about", ← about.asClaim), ("cases", (count : Phrase))]
    let isFact ← withMCtx about.mctx <| withLCtx about.lctx {} <| isProp about.expr
    if isFact then
      let said := Core.say "Since {about}, we consider {cases}." slots
      if about.origin? matches some .inductiveHypothesis then
        return said.shownAs (Core.say "By {origin}, we consider {cases}." (("origin", ← about.sayOrigin) :: slots))
      return if (followsWord? #[about]).isSome then said.shownAs (Core.say "We consider {cases}." slots) else said
    return Core.say "We consider {cases} for {about}." slots
  | .case facts objects => do
    let objects := listPhrases <| objects.toList.map fun x =>
      { text := #[.math (toString x)], source := toString x }
    let several := (withoutRepeats facts).size != 1
    if !several && objects.source.isEmpty then
      return Core.say "In the case where {fact}:" [("fact", ← facts[0]!.asClaim)]
    if objects.source.isEmpty then return Core.say "In the case where {facts}:" [("facts", ← sayFacts facts)]
    let verb := if several then "hold" else "holds"
    let some_ := if objects.source.isEmpty then "" else " for some {objects}"
    let slots := [("facts", ← sayFacts facts), ("verb", verb), ("objects", objects)]
    return (Core.say (s!"Case \{facts} \{verb}{some_}.") slots).shownAs
      (Core.say (s!"In the case where \{facts}{some_}:") slots)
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
      let said := Core.say "Let {objects} be such an element." slots
      if objects.size != 1 then return said.shownAs (Core.say "Let {objects} be as in this statement." slots)
      let name := slots[0]!.2.source
      -- "an N", "a k": how the letter is read decides.
      let article := if "aefhilmnorsxAEFHILMNORSX".contains (name.front) then "an" else "a"
      return said.shownAs (Core.say s!"Fix such {article} \{objects}." slots)
    if sources.isEmpty && r.before.source.isEmpty then
      if let (#[x], #[fact]) := (objects, facts) then
        if let some (_, a, value) := fact.expr.consumeMData.eq? then if a == x.expr then
          let said := Core.say "Let {objects} be such that {facts}." slots
          if !value.consumeMData.isLambda then return said.shownAs (Core.say "Let {facts}." slots)
          let slots := [("x", ← x.phrase), ("value", ← fact.printing (sayAbout value))]
          return said.shownAs (Core.say "Let {x} be {value}." slots)
      return Core.say (if isMember then s!"Choose \{objects}{such}." else s!"Let \{objects} be{such}.") slots
    let since := if sources.isEmpty then "" else "Since {sources}, "
    let sentence := Core.say s!"\{by}{since}we can choose \{objects}{such}." slots
    if r.before.source.isEmpty then if let some word := followsWord? sources then
      return sentence.shownAs (Core.say s!"{word} we can choose \{objects}{such}." slots)
    return if r.before.source.isEmpty then sentence else
      Core.say (s!"\{by}{since.decapitalize}we can choose \{objects}{such}.") slots
  | .define objects values => return Core.say "Let {given}." [("given", listPhrases (← givenValues objects values))]
  | .sameCase fact => return Core.say "The same argument works if {fact}." [("fact", ← fact.asClaim)]
  | .witness objects values works facts => do
    -- Only an author says why a counterexample is one. Distill has that as a step.
    unless facts.isEmpty do throwError "there is no sentence for a value with a reason"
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
  | .induct none isStrong => return if isStrong then "We proceed by strong induction." else "We proceed by induction."
  | .induct (some object) isStrong => do
    let said (object : Phrase) := Core.say (if isStrong then "We proceed by strong induction on {object}."
      else "We proceed by induction on {object}.") [("object", object)]
    -- An induction on `4 ≤ n` is one on `n`.
    let some x ← object.comparedVariable? | return said (← object.phrase)
    return (said (← object.phrase)).shownAs (said x)
  | .inductionCase isStep closes => return match isStep, closes with
    | false, false => "Base case:"
    | true, false => "Inductive step:"
    | false, true => "The base case is clear."
    | true, true => "The inductive step is clear."
  | .supposeFor object _ => do
    return Core.say "Suppose that the claim holds for {object}." [("object", ← object.phrase)]
  | .wlog fact => do
    if let some (objects, measure) ← smallest? fact then
      let solution : Phrase := if objects.isEmpty then "" else Core.say " ({all})" [("all", mathPhrase (", ".intercalate (objects.map toString)))]
      return Core.say "Choose a solution{objects} with {measure} minimal." [("objects", solution), ("measure", ← measure.phrase)]
    return Core.say "Without loss of generality, suppose that {fact}." [("fact", ← fact.asClaim)]
  | .done => return "We are done."
  | .omit => return ("Proof omitted (gap)." : Phrase).writtenAs "Proof omitted."
  | .calculate start links => do
    -- Propositions that are equivalent are said in words: "n is even if and only if …".
    let isLogic := links.all fun l => l.claim.expr.consumeMData.isAppOfArity ``Iff 2
    let say_ (f : Formula) : MetaM Phrase := do
      if isLogic then return (← f.phrase).shownAs (← f.asClaim) else f.phrase
    let shown (p : Phrase) : String := joinedLatex p.text
    let mut last ← say_ start
    let mut chain := last
    for link in links do
      let some symbol := ← link.claim.symbol? | return {}
      let right ← say_ link.right
      -- Lean can change how something is written, such as a cast, without a difference for the reader.
      if (right.source == last.source || shown right == shown last) && (isLogic || links.size > 1) then continue
      let r ← link.reason.say
      let slots := [("facts", ← sayFacts link.facts), ("by", r.inside)]
      let why : Phrase := if link.facts.any link.claim.same then " (by assumption)" else
        match link.facts.isEmpty, r.inside.source.isEmpty with
        | true, true => ""
        | false, true => Core.say " (since {facts})" slots
        | true, false => Core.say " ({by})" slots
        | false, false => Core.say " ({by}, since {facts})" slots
      -- At the end of a chain, "1 = 1" only says that what comes before it is true.
      let isTrue := isLogic && link.right.expr.consumeMData.eq?.any fun (_, a, b) => a == b
      let next := " " ++ relationPhrase symbol ++ " " ++ right
      let shown : Phrase := if isTrue then ", which is true"
        else if isLogic && chain.source != last.source then ", " ++ relationPhrase symbol ++ " " ++ right else next
      chain := chain ++ next.shownAs shown ++ why
      last := right
      if isTrue then break
    if isLogic && chain.source == (← say_ start).source then return {}
    return Core.say (if isLogic then "We have that {chain}." else "We have {chain}.") [("chain", chain)]
  | .addUp terms => do
    let terms ← terms.toList.mapM fun (times?, term) => do
      let term ← term.asFact
      let some times := times? | return term
      return Core.say "{times} times {term}" [("times", ← times.phrase), ("term", term)]
    return Core.say (if terms.length == 1 then "This contradicts {terms}."
      else "Adding {terms} gives a contradiction.") [("terms", listPhrases terms)]
  | .shortened => return "The rest is long and is not shown."

/-- Whether there is something to say that `sentence` does not: "Since P, we have that P" has no words, and "Since P, we have that Q" says "We have that P, so Q" again.
Only whoever says it knows that, so a plan asks here. -/
def Move.saysMoreThan (move : Move Formula Reason) (sentence : String) : MetaM Bool := do
  let said ← move.say
  return !said.text.isEmpty && onlyWords said.source != onlyWords sentence

end Distill.Core
