import Distill.Core.Concepts
import Distill.Core.Hover

/-!
# Propositions in words

The other direction of `Distill.English.Grammar`: "for every natural number n, if n is even then …"
for `∀ n : Nat, Even n → …`. A concept that a library names is said with its words, unless it has a
notation, which mathematicians prefer.
-/

namespace Distill.Core

open Lean Meta

/-! ## Concepts -/

/-- How a concept is said of something: its words, with what fills the slots. -/
structure SaidConcept where
  concept : Concept
  subjects : Array Expr
  /-- Up to the last word of the noun itself: "function" -/
  singular : Phrase
  plural : Phrase
  /-- The rest: "from A to B". A name goes before it. -/
  tail : Phrase

/-- Put `more` after `p`. -/
private def followedBy (p more : Phrase) : Phrase := if more.source.isEmpty then p else p ++ " " ++ more

def SaidConcept.one (c : SaidConcept) : Phrase := followedBy c.singular c.tail
def SaidConcept.many (c : SaidConcept) : Phrase := followedBy c.plural c.tail

/-- "function f from A to B", "natural numbers m and n" -/
def SaidConcept.named (c : SaidConcept) (names : List Phrase) : Phrase :=
  followedBy ((if names.length > 1 then c.plural else c.singular) ++ " " ++ listPhrases names) c.tail

/-- What the reader sees when pointing at `label`, which are words for `c`. -/
def Concept.hoverInfo (c : Concept) (label : String) : MetaM AtomInfo :=
  match c.decl? with
  | some decl => constHoverInfo .definition label decl
  | none => return { kind := .definition, title := label, leanName? := some (toString c.id), doc? := c.doc? }

mutual

/-- The words of `c` for `e`, if `e` is an instance of it. -/
partial def Concept.saidOf? (c : Concept) (e : Expr) : MetaM (Option SaidConcept) :=
  withoutModifyingState <| withNewMCtxDepth do
    let levels ← c.levelParams.mapM fun _ => mkFreshLevelMVar
    let value := c.value.instantiateLevelParams c.levelParams levels
    let (args, _, _) ← forallMetaTelescope (← inferType value)
    let body := (mkAppN value args).headBeta
    unless ← withReducible (isDefEq body e) do return none
    let names ← args.mapM fun a => return (← a.mvarId!.getDecl).userName
    let argument (n : Name) : MetaM (Option Expr) := do
      let some i := names.idxOf? n | return none
      let a ← instantiateMVars args[i]!
      return if a.hasExprMVar then none else some a
    let fill (form : Array FormPart) : MetaM (Option Phrase) := do
      let mut words : Array (Phrase ⊕ String) := #[]
      for part in form do
        match part with
        | .word w => words := words.push (.inr w)
        | .slot n =>
          let some a ← argument n | return none
          -- "list of natural numbers"
          let kind? ← if words.back? matches some (.inr "of") then conceptOf? a [.type] (!·.isOpen) else pure none
          let said ← match kind? with
            | some kind => pure kind.many
            | none =>
              let filler ← formulaPhrase a
              -- "set of elements of α", as nobody says "set of α".
              let isKind := words.back? matches some (.inr "of") && !c.words.startsWith "element" && (← whnf (← inferType a)).isSort
              pure (if isKind then say "elements of {type}" [("type", filler)] else filler)
          words := words.push (.inl said)
      -- Words next to each other are one link to the definition.
      let mut parts : List Phrase := []
      let mut run : List String := []
      for w in words.toList.map some ++ [none] do
        if let some (.inr w) := w then run := run ++ [w]; continue
        unless run.isEmpty do
          let label := " ".intercalate run
          let link ← if areTelling run then pure (TextPart.atom (← c.hoverInfo label) #[.text label])
            else pure (.text label)
          parts := parts ++ [{ text := #[link], source := label }]
          run := []
        if let some (.inl p) := w then parts := parts ++ [p]
      let out := match parts with
        | [] => ("" : Phrase)
        | p :: ps => ps.foldl (init := p) fun out q => out ++ " " ++ q
      return some out
    -- Only a noun can have a name inside it.
    let split (form : Array FormPart) := if c.wordClass == .noun then headOf form + 1 else form.size
    let head (form : Array FormPart) := fill (form.extract 0 (split form))
    let some singular ← head c.singular | return none
    let some plural ← head c.plural | return none
    let some tail ← fill (c.singular.extract (split c.singular) c.singular.size) | return none
    let subjects ← c.subjects.mapM argument
    if subjects.any (·.isNone) then return none
    return some { concept := c, subjects := subjects.filterMap (·), singular, plural, tail }

/-- The concept that `e` is about, if there are words for it. -/
partial def conceptOf? (e : Expr) (senses : List Sense) (accept : Concept → Bool := fun _ => true) : MetaM (Option SaidConcept) := do
  let e := e.consumeMData
  let st := getConcepts (← getEnv)
  let key := headKey e
  if key.isAnonymous then return none
  let ids := st.byHead.getD key #[]
  -- What this file names, and what it names first, comes before the rest.
  let concepts := ids.filterMap st.byId.get?
  let env ← getEnv
  let concepts := concepts.filter (·.isLocal env) ++ concepts.filter (!·.isLocal env)
  for c in concepts do
    if senses.contains c.sense && accept c then
      if let some said ← c.saidOf? e then return some said
  return none

end

/-- The noun for a type, such as "natural number" or "function from A to B". Not for a noun that leaves
out a type, such as "set": what it is a set of has to be clear from the context. -/
def typeNoun? (type : Expr) : MetaM (Option SaidConcept) := do
  conceptOf? type [.type] (!·.isOpen)

/-- "a set", "an integer" -/
def withArticle (noun : Phrase) : Phrase :=
  (indefiniteArticle ((noun.source.splitOn " ").headD "") ++ " " : String) ++ noun

/-- `P` is written with a symbol, such as `a ≤ b`, and not only by applying a function. -/
private def hasNotation (e : Expr) : MetaM Bool := do
  let stx ← PrettyPrinter.delab e
  return !(stx.raw.isOfKind ``Parser.Term.app || stx.raw.isIdent || stx.raw.isOfKind ``Parser.Term.explicit)

/-- "n is even", "A and B are disjoint", "a divides b", or that it is not so. -/
def SaidConcept.claim (said : SaidConcept) (isNegated : Bool := false) : MetaM Phrase := do
  let subjects ← said.subjects.toList.mapM fun s => formulaPhrase s
  let isPlural := subjects.length > 1
  let is := (if isPlural then " are " else " is ") ++ (if isNegated then "not " else "")
  let rest : Phrase := match said.concept.wordClass with
    | .adjective => is ++ said.one
    | .noun => if isPlural then is ++ said.many else is ++ withArticle said.one
    | .operation => ""
    | .verb =>
      if isNegated then (if isPlural then " do not " else " does not ") ++ said.many
      else " " ++ (if isPlural then said.many else said.one)
  return listPhrases subjects ++ rest

/-- `e`, or that it is not so, in the words of a concept. -/
private def sayConcept? (e : Expr) (isNegated : Bool) : MetaM (Option Phrase) := do
  if (← conceptKeyKnown e) == false || (← hasNotation e) then return none
  let some said ← conceptOf? e [.property, .ofType] | return none
  return some (← said.claim isNegated)
where
  conceptKeyKnown (e : Expr) : MetaM Bool :=
    return (getConcepts (← getEnv)).byHead.contains (headKey e)

/-! ## Propositions in words -/

/-- What a proposition is made of at the top, if there are words for it. -/
private inductive Shape where
  | forEvery | implies | iff | exists_ | and | or | not
  deriving BEq

private partial def shapeOf? (e : Expr) : MetaM (Option Shape) := do
  match e.consumeMData with
  | .forallE _ type body _ =>
    if body.hasLooseBVar 0 then return some .forEvery
    return if ← isProp type then some .implies else none
  | e =>
    if e.isAppOfArity ``And 2 then return some .and
    if e.isAppOfArity ``Or 2 then return some .or
    if e.isAppOfArity ``Iff 2 then return some .iff
    if e.isAppOfArity ``Exists 2 then return some .exists_
    -- `¬ (P → Q)` needs words, and `x ∉ A` does not.
    if e.isAppOfArity ``Not 1 then if (← shapeOf? e.appArg!).isSome then return some .not
    return none

/-- Say a proposition in words: "for every x, if P then Q" instead of `∀ x, P → Q`. This is the only
place that does so. The words are text, and only what they are about is mathematics.

Words do not show how a proposition is put together as well as symbols do. So "and" and "or" only join
simple propositions, except that the last part can go on. Anything deeper is left as a formula.

With `objectsLast`, a simple claim about every object comes before the objects, as in "since
f n = g n for every n, f x = g x". -/
partial def sayProp (e : Expr) (objectsLast : Bool := false) : MetaM Phrase := do
  let e ← instantiateMVars e
  if (← shapeOf? e).isNone then return ← simple e
  let hasObjects := (e.find? fun e => e.isForall || e.isAppOf ``Exists).isSome
  -- The types of objects are said if they do not follow from the rest.
  let needsTypes ← if !hasObjects then pure false else
    let plain ← withOptions (·.setBool `pp.piBinderTypes false) (ppExprClean e)
    pure !(← readsAs plain e)
  go needsTypes e
where
  formula (e : Expr) : MetaM Phrase := do
    let e := e.consumeMData
    -- Lean prints this as `¬x ∈ A`.
    if e.isAppOfArity ``Not 1 && e.appArg!.isAppOfArity ``Membership.mem 5 then
      let member := e.appArg!
      return ← formulaPhrase e s!"{← ppExprClean member.appArg!} ∉ {← ppExprClean member.appFn!.appArg!}"
    -- With the types that Lean needs, since `2 / 3 < 1` is about natural numbers.
    if ← isProp e then formulaPhrase e (← ppClaim e) else formulaPhrase e
  /-- A proposition without connectives. -/
  simple (e : Expr) : MetaM Phrase := do
    let e := e.consumeMData
    let (body, isNegated) := if e.isAppOfArity ``Not 1 then (e.appArg!, true) else (e, false)
    if let some said ← sayConcept? body isNegated then return said
    formula e
  isSimple (e : Expr) : MetaM Bool := return (← shapeOf? e).isNone
  /-- `P ∧ Q ∧ R` is `[P, Q, R]`. -/
  parts (op : Name) (e : Expr) : List Expr :=
    if e.consumeMData.isAppOfArity op 2 then e.consumeMData.appFn!.appArg! :: parts op e.consumeMData.appArg! else [e]
  /-- Go under a binder, with a name that says enough about its type. -/
  bind (needsTypes : Bool) (x : Name) (type body : Expr) (index : Nat)
      (k : Phrase → Option SaidConcept → Expr → MetaM Phrase) : MetaM Phrase := do
    -- "for every x" about another `x` than the one in context would confuse.
    let isTaken (name : String) : MetaM Bool := return (← getLCtx).usesUserName (.mkSimple name)
    let name := cleanBinderName x false index
    let name ← if ← isTaken name then
        pure ((← ["y", "z", "w", "u", "v", s!"{name}'"].findM? fun n => return !(← isTaken n)).getD name)
      else pure name
    let noun? ← if needsTypes then typeNoun? type else pure none
    let mut shown := mathPhrase name
    if needsTypes && noun?.isNone then shown := shown ++ " : " ++ (← formulaPhrase type)
    withLocalDeclD (.mkSimple name) type fun v => k shown noun? (body.instantiate1 v).headBeta
  /-- "natural numbers m and n and every set A" -/
  sayObjects (xs : List (Phrase × Option SaidConcept)) : Phrase := Id.run do
    let mut groups : List (List Phrase × Option SaidConcept) := []
    for (x, noun?) in xs do
      match groups.getLast?, noun? with
      | some (ys, some n), some noun =>
        if n.one.source == noun.one.source then groups := groups.dropLast ++ [(ys ++ [x], some n)]
        else groups := groups ++ [([x], noun?)]
      | some (ys, none), none => groups := groups.dropLast ++ [(ys ++ [x], none)]
      | _, _ => groups := groups ++ [([x], noun?)]
    let say_ : List Phrase × Option SaidConcept → Phrase
      | (xs, none) => listPhrases xs
      | (xs, some n) => n.named xs
    let quantifier (g : List Phrase × Option SaidConcept) : Phrase := if g.1.length > 1 && g.2.isSome then "all " else "every "
    match groups with
    | [] => return ""
    | first :: more =>
      return more.foldl (init := ("for " : Phrase) ++ quantifier first ++ say_ first) fun out g =>
        out ++ " and " ++ quantifier g ++ say_ g
  go (needsTypes : Bool) (e : Expr) (vars : List (Phrase × Option SaidConcept) := []) : MetaM Phrase := do
    let e := e.consumeMData
    let forEvery (body : Phrase) : Phrase := if vars.isEmpty then body else sayObjects vars ++ ", " ++ body
    match ← shapeOf? e, e with
    | some .forEvery, .forallE x type body _ =>
      bind needsTypes x type body vars.length fun x noun? body => go needsTypes body (vars ++ [(x, noun?)])
    | some .implies, .forallE _ p q _ =>
      let isFlat ← (parts ``And p).allM isSimple
      let p ← if isFlat then go needsTypes p else formula p
      -- "if P, then if Q, then R" is easier to follow with commas.
      let isNested := (← shapeOf? q) == some .implies || q.isForall
      return forEvery (say (if isNested then "if {p}, then {q}" else "if {p} then {q}")
        [("p", p), ("q", ← go needsTypes q)])
    | some .iff, _ =>
      let sides := [e.appFn!.appArg!, e.appArg!]
      let areFlat ← sides.allM fun p => do
        match ← shapeOf? p with
        | none => return true
        | some .and => (parts ``And p).allM isSimple
        | some .or => (parts ``Or p).allM isSimple
        | _ => return false
      unless areFlat do return forEvery (← formula e)
      let sides ← sides.mapM (go needsTypes ·)
      return forEvery (sides[0]! ++ " if and only if " ++ sides[1]!)
    | some .exists_, _ =>
      let .lam x type body _ := e.appArg! | return forEvery (← formula e)
      return forEvery (← bind needsTypes x type body vars.length fun x noun? body => do
        let object := match noun? with
          | some n => withArticle (n.named [x])
          | none => x
        return say "there exists {x} such that {body}" [("x", object), ("body", ← go needsTypes body)])
    | some .not, _ => return forEvery ("it is not the case that " ++ (← go needsTypes e.appArg!))
    | some shape, _ =>
      let ps := parts (if shape == .and then ``And else ``Or) e
      unless ← ps.dropLast.allM isSimple do return forEvery (← formula e)
      let last ← match ← shapeOf? ps.getLast! with
        | some .and | some .or | some .iff | some .not => formula ps.getLast!
        | _ => go needsTypes ps.getLast!
      let word := if shape == .and then " and " else " or "
      let first ← ps.dropLast.mapM simple
      return forEvery (first.foldr (init := last) fun p out => p ++ word ++ out)
    | none, _ =>
      if objectsLast && !vars.isEmpty then return (← simple e) ++ " " ++ sayObjects vars
      return forEvery (← simple e)

/-! ## What something means -/

/-- What the reader is told about a definition, theorem or concept on request. -/
structure Explanation extends AtomInfo where
  /-- What it means, in words: "n is even if there exists k such that n = 2k." -/
  meaning? : Option RichText := none
  deriving Inhabited, FromJson, ToJson

/-- `new` means `body`. `said?` is what to call `new`, if it is not a formula. -/
private def sayMeaning (new body : Expr) (said? : Option SaidConcept) : MetaM Phrase := do
  if ← isProp body then
    let claim ← said?.elim (sayProp new) (·.claim)
    return say "{claim} if {body}." [("claim", claim), ("body", ← sayProp body)]
  match said? with
  | none => return (← formulaPhrase (← mkEq new body)) ++ "."
  | some said =>
    let slots := [("name", said.one), ("body", ← formulaPhrase body)]
    return if said.concept.wordClass == .operation then say "The {name} is {body}." slots
      else say "A {name} is an element of {body}." slots

/-- What `name` means: a definition, or a concept that a library gives words and a meaning. -/
private def meaningOf? (name : Name) : MetaM (Option Phrase) := do
  let env ← getEnv
  if let some c := (getConcepts env).byId.get? name then
    return ← lambdaTelescope c.value fun _ body => do
      let some said ← c.saidOf? body | return none
      return some (← sayMeaning body body said)
  let some (.defnInfo info) := env.find? name | return none
  lambdaTelescope info.value fun xs body => do
    -- What Lean makes of a recursive definition is not what its author wrote.
    if body.getUsedConstants.any fun c => isAuxRecursor env c || isRecCore env c || isMatcherCore env c then
      return none
    let new := mkAppN (.const name (info.levelParams.map .param)) xs
    return some (← sayMeaning new body none)

/-- Everything there is to say about `name`, called `title`. -/
def explain (kind : AtomKind) (title : String) (name : Name) : MetaM Explanation := do
  let info ← match (getConcepts (← getEnv)).byId.get? name with
    | some c => c.hoverInfo title
    | none => constHoverInfo kind title name
  let meaning? ← try meaningOf? name catch _ => pure none
  return { info with kind, meaning? := meaning?.map (·.text), sourceLine? := sourceLineOf? (← getEnv) name }

end Distill.Core
