import Distill.Core.InFull
import Distill.Core.Concepts
import Distill.Core.Hover
import Distill.Core.SomeNumber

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

/-- "`x` is positive if `0 < x`", for a word that is about no definition and that nobody has explained -/
private def Concept.meaningInWords (c : Concept) : MetaM String :=
  lambdaTelescope c.value fun _ meaning => do
    let words := " ".intercalate (c.singular.toList.map fun | .word w => w | .slot x => s!"`{x}`")
    let says := s!"`{← ppExprClean meaning}`"
    return match c.wordClass, c.subjects with
      | .adjective, #[x] => s!"`{x}` is {words} if {says}."
      | .noun, #[x] => s!"`{x}` is {if "aeiou".contains (words.front) then "an" else "a"} {words} if {says}."
      | .verb, #[x] => s!"`{x}` {words} if {says}."
      | _, _ => s!"This is {says}."

/-- What the reader sees when pointing at `label`, which are words for `c`. -/
def Concept.hoverInfo (c : Concept) (label : String) : MetaM AtomInfo :=
  match c.decl? with
  | some decl => do
    let info ← constHoverInfo .definition label decl
    -- What a library says about its word is for readers. What Lean says about `Int` is for programmers.
    return if c.doc?.isSome then { info with doc? := c.doc?, summary? := c.doc? } else info
  | none => return { kind := .definition, title := label, leanName? := some (toString c.id), doc? := c.doc?, summary? := ← match c.doc? with
      | some says => pure says
      | none => c.meaningInWords }

mutual

/-- The words of `c` for `e`, if `e` is an instance of it. -/
partial def Concept.saidOf? (c : Concept) (e : Expr) : MetaM (Option SaidConcept) :=
  withoutModifyingState <| withNewMCtxDepth do
    let levels ← c.levelParams.mapM fun _ => mkFreshLevelMVar
    let value := c.value.instantiateLevelParams c.levelParams levels
    let (args, infos, _) ← forallMetaTelescope (← inferType value)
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
          -- and "function from ℕ to sets of numbers"
          let isPlace := words.back? matches some (.inr "to") && a.isApp
          let kind? ← if words.back? matches some (.inr "of") || isPlace then conceptOf? a [.type] (!·.isOpen) else pure none
          let said ← match kind? with
            | some kind => pure kind.many
            | none =>
              let filler ← formulaPhrase a
              -- "set of elements of α", as nobody says "set of α". But "subgroup of G" is about a group.
              let hasStructure ← (args.zip infos).anyM fun (x, info) => do
                return info.isInstImplicit && (← instantiateMVars (← inferType x)).getAppArgs.contains a
              let isKind := words.back? matches some (.inr "of") && !c.words.startsWith "element" &&
                !hasStructure && (← whnf (← inferType a)).isSort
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
  -- What this file names, and what is about fewer things, comes before the rest.
  let concepts := ids.filterMap st.byId.get?
  let env ← getEnv
  -- `gcd(gcd(a, b), c) = 1` is about three numbers, and not about `gcd(a, b)` and `c`.
  let specificFirst (cs : Array Concept) :=
    let specific := cs.filter (·.isSpecific)
    specific.filter (·.subjects.size > 2) ++ specific.filter (·.subjects.size ≤ 2) ++ cs.filter (!·.isSpecific)
  let concepts := specificFirst (concepts.filter (·.isLocal env)) ++ specificFirst (concepts.filter (!·.isLocal env))
  for c in concepts do
    if senses.contains c.sense && accept c then
      if let some said ← c.saidOf? e then return some said
  let some c := conceptOfName? env key | return none
  if senses.contains c.sense && accept c then c.saidOf? e else return none

end

/-- The noun for a type, such as "natural number" or "function from A to B". Not for a noun that leaves
out a type, such as "set": what it is a set of has to be clear from the context. -/
def typeNoun? (type : Expr) : MetaM (Option SaidConcept) := do
  conceptOf? type [.type] (!·.isOpen)

/-- The noun for the objects of a type, or "element of T" if nothing else is known about them. -/
def objectNoun? (type : Expr) : MetaM (Option SaidConcept) := do
  let type ← instantiateMVars type
  if let some said ← typeNoun? type then return some said
  if type.isSort || type.isForall || (← isProp type) || (← isClass? type).isSome then return none
  return some { concept := default, subjects := #[], singular := "element", plural := "elements"
                tail := "of " ++ (← formulaPhrase type) }

/-- "a set", "an integer" -/
def withArticle (noun : Phrase) : Phrase :=
  (indefiniteArticle ((noun.source.splitOn " ").headD "") ++ " " : String) ++ noun

/-- `P` is written with a symbol, such as `a ≤ b`, and not only by applying a function. -/
private def hasNotation (e : Expr) : MetaM Bool := do
  if let .const c _ := e.getAppFn then return ← cached (·.notations) (c, e.getAppNumArgs) (look e)
  look e
where look (e : Expr) : MetaM Bool := do
  let stx ← PrettyPrinter.delab e
  return !(stx.raw.isIdent || [``Parser.Term.app, ``Parser.Term.proj, ``Parser.Term.explicit].any stx.raw.isOfKind)

/-- Whether there are words for a part of this, and not only a formula. -/
def Phrase.hasWords (p : Phrase) : Bool := p.text.size > 1

/-- What a sentence is about. It does not start with a bare `x ↦ x²`, but with "the function x ↦ x²". -/
def sayAbout (e : Expr) : MetaM Phrase := do
  let said ← formulaPhrase e
  let .lam _ type _ _ := e.consumeMData | return said
  let isRelation ← lambdaTelescope e fun _ body => isProp body
  let kind := if isRelation then "relation" else if type.isConstOf ``Nat then "sequence" else "function"
  return said.shownAs (s!"the {kind} " ++ said)

/-- "n is even", "A and B are disjoint", "a divides b", or that it is not so. -/
def SaidConcept.claim (said : SaidConcept) (isNegated : Bool := false) : MetaM Phrase := do
  let subjects ← said.subjects.toList.mapM sayAbout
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
  if !(← conceptKeyKnown e) then return none
  let isWritten ← hasNotation e
  let some said ← conceptOf? e [.property, .ofType] (fun c => c.isSpecific || !isWritten) | return none
  return some (← said.claim isNegated)
where
  conceptKeyKnown (e : Expr) : MetaM Bool :=
    return (getConcepts (← getEnv)).byHead.contains (headKey e)

/-- Whether an adjective is known for what `e` says, which is quick to see. -/
def hasAdjective (env : Environment) (e : Expr) : Bool :=
  let concepts := getConcepts env
  (concepts.byHead.getD (headKey e) #[]).any fun id => (concepts.byId.get? id).any (·.wordClass == .adjective)

/-- What `e` says of its only subject with an adjective: "f" and "injective". -/
def saidOfOne? (e : Expr) : MetaM (Option (Phrase × Phrase)) := do
  let e := e.consumeMData
  if !hasAdjective (← getEnv) e then return none
  let isAdjective (c : Concept) := c.wordClass == .adjective && c.subjects.size == 1
  let concepts := getConcepts (← getEnv)
  let found := (concepts.byHead.getD (headKey e) #[]).filterMap concepts.byId.get? |>.filter isAdjective
  if found.isEmpty then return none
  let isWritten ← hasNotation e
  if isWritten && !found.any (·.isSpecific) then return none
  let some said ← conceptOf? e [.property, .ofType] (fun c => c.isSpecific || !isWritten) | return none
  let #[subject] := said.subjects | return none
  if !isAdjective said.concept then return none
  return some (← sayAbout subject, said.one)

/-- "c be an upper bound of A" for `c ∈ upperBounds A`, after "Let". -/
def asNoun? (e : Expr) : MetaM (Option Phrase) := do
  let e := e.consumeMData
  let concepts := getConcepts (← getEnv)
  let isNoun (c : Concept) := c.isSpecific && c.wordClass == .noun && c.subjects.size == 1
  if !(concepts.byHead.getD (headKey e) #[]).any fun id => (concepts.byId.get? id).any isNoun then return none
  let some said ← conceptOf? e [.property] isNoun | return none
  let #[subject] := said.subjects | return none
  return some ((← formulaPhrase subject) ++ " be " ++ withArticle said.one)

/-- Several facts, each with what it says of one subject. Those that share the adjective or the subject
are one: "f and g are injective", "A is closed and bounded". -/
def joinSaid (facts : List (Phrase × Option (Phrase × Phrase))) : List Phrase := Id.run do
  let same (p q : Phrase) := p.source == q.source
  let mut out : List (Phrase × List Phrase × List Phrase) := []
  for (fact, said?) in facts do
    let some (subject, adjective) := said? | out := out ++ [(fact, [], [])]; continue
    let fits : Phrase × List Phrase × List Phrase → Bool
      | (_, [x], [a]) => same x subject != same a adjective
      | (_, [x], _ :: _) => same x subject
      | (_, _ :: _, [a]) => same a adjective
      | _ => false
    match out.findIdx? fits with
    | none => out := out ++ [(fact, [subject], [adjective])]
    | some i => out := out.modify i fun (fact, subjects, adjectives) =>
      if subjects.any (same subject) then (fact, subjects, adjectives ++ [adjective])
      else (fact, subjects ++ [subject], adjectives)
  return out.map fun (fact, subjects, adjectives) =>
    if subjects.length + adjectives.length ≤ 2 then fact
    else listPhrases subjects ++ (if subjects.length > 1 then " are " else " is ") ++ listPhrases adjectives

/-- Whether `p` compares `x` with something else, so that "for every ε > 0" can say both. -/
def isBoundOn (x p : Expr) : Bool :=
  let p := p.consumeMData
  let args := p.getAppArgs
  let sides? := match p.getAppFn.constName? with
    | some ``Membership.mem => if args.size == 5 then some (args[4]!, args[3]!) else none
    | some c => if [``GT.gt, ``LT.lt, ``GE.ge, ``LE.le].contains c && args.size == 4 then some (args[2]!, args[3]!) else none
    | none => none
  sides?.any fun (a, b) => a == x && !b.containsFVar x.fvarId!

/-- A name for a bound variable that no variable in context has, so that "for every x" is never about
another `x` than the reader knows. -/
def boundName (x : Name) (index : Nat := 0) : MetaM String := do
  let isTaken (name : String) : MetaM Bool := return (← getLCtx).usesUserName (.mkSimple name)
  let name := cleanBinderName x false index
  if !(← isTaken name) then return name
  return (← ["y", "z", "w", "u", "v", s!"{name}'"].findM? fun n => return !(← isTaken n)).getD name

/-- `a ≠ b` for `¬ a = b`, and `b < a` for `¬ a ≤ b`, if that is the same in this order. A number comes last: `x < 0`. -/
private def opposite? (e : Expr) : MetaM (Option Expr) := do
  let (``Not, #[p]) := e.getAppFnArgs | return none
  if let (``Eq, #[_, a, b]) := p.consumeMData.getAppFnArgs then return some (← mkAppM ``Ne #[a, b])
  let (c, #[_, _, a, b]) := p.consumeMData.getAppFnArgs | return none
  let (theorem_, a, b) ← match c with
    | ``LE.le => pure (``Std.not_le, a, b)
    | ``GE.ge => pure (``Std.not_le, b, a)
    | ``LT.lt => pure (``Std.not_lt, a, b)
    | ``GT.gt => pure (``Std.not_lt, b, a)
    | _ => return none
  try
    let type ← inferType (← mkAppOptM theorem_ #[none, none, none, none, none, a, b])
    let some (l, r) := type.iff? | return none
    if !(← withReducible (isDefEq l e)) then return none
    -- Now it says that `b` is less than `a`.
    if !a.hasFVar || c == ``GE.ge || c == ``GT.gt then return some r
    return some (← mkAppM (if theorem_ == ``Std.not_le then ``GT.gt else ``GE.ge) #[a, b])
  catch _ => return none

/-! ## Propositions in words -/

/-- What a proposition is made of at the top, if there are words for it. -/
private inductive Shape where
  | forEvery | implies | iff | exists_ | and | or | not
  deriving BEq

/-- `P → False` as `¬ P`, which means the same. -/
private def asNegation (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if let .forallE _ p (.const ``False _) _ := e then if ← isProp p then return mkNot p
  return e

private partial def shapeOf? (e : Expr) : MetaM (Option Shape) := do
  match ← asNegation e with
  | .forallE _ type body _ =>
    if body.hasLooseBVar 0 then return some .forEvery
    return if ← isProp type then some .implies else some .forEvery
  | e =>
    if e.isAppOfArity ``And 2 then return some .and
    if e.isAppOfArity ``Or 2 then return some .or
    if e.isAppOfArity ``Iff 2 then return some .iff
    if e.isAppOfArity ``Exists 2 then return some .exists_
    -- `¬ (P → Q)` needs words, and `x ∉ A` does not.
    if e.isAppOfArity ``Not 1 then
      if e.appArg!.consumeMData.isAppOfArity ``Not 1 || (← shapeOf? e.appArg!).isSome then return some .not
    return none

/-- Whether the type of every bound variable follows from what it is a member of: in `∀ x ∈ A, x ∈ B`, it
is what `A` is a set of. Asking Lean to read the formula finds this out too, but takes a hundred times
as long. -/
private def typesFollow (e : Expr) : MetaM Bool := do
  let hasBinder (e : Expr) : Bool := (e.find? (·.isBinding)).isSome
  let set? (p : Expr) : Option Expr := do
    let (``Membership.mem, #[_, _, _, set, .bvar 0]) := p.consumeMData.getAppFnArgs | none
    if set.hasLooseBVars then none else some set
  let set? := match e.consumeMData with
    | .forallE _ _ (.forallE _ p q _) _ => if q.hasLooseBVar 0 || hasBinder q then none else set? p
    | .app (.app (.const ``Exists _) _) (.lam _ _ body _) =>
      match body.consumeMData.getAppFnArgs with
      | (``And, #[p, q]) => if hasBinder q then none else set? p
      | _ => none
    | _ => none
  let some set := set? | return false
  -- `∅` alone does not say of what. With an object in it, it does.
  (collectFVars {} set).fvarIds.anyM fun x => do
    let type ← x.getType
    return !type.isSort && (← isClass? type).isNone

/-- Whether `x ∈ A` says of what type `x` is, since `A` is about objects with a type of their own. -/
private def saysType (p : Expr) : MetaM Bool := do
  let (``Membership.mem, #[_, _, _, set, _]) := p.consumeMData.getAppFnArgs | return false
  (collectFVars {} set).fvarIds.anyM fun x => do
    let type ← x.getType
    return !type.isSort && (← isClass? type).isNone

/-- For sentences that Distill puts in the place of others. A detail names each fact by itself, since the steps around it do. -/
register_option distill.describesObjects : Bool := {
  defValue := false
  descr := "say what holds of all objects with their kind, as in \"there exist positive integers a and b\""
}

/-- For explanations, which are read as text. The author's `2 ∣ a` is a formula, and stays one. -/
register_option distill.saysDivides : Bool := {
  defValue := false
  descr := "say that 2 divides a in words, and not as a formula"
}

/-- What the words so far are about, which decides how much "and" can add to them. -/
private inductive Scope where
  | nothing
  /-- After "for every" or "there exists", with the objects. -/
  | about (objects : Array Expr)
  /-- After "if", inside a sentence about `objects`. -/
  | if_ (objects : Array Expr)

private def Scope.objects : Scope → Array Expr
  | .nothing => #[]
  | .about xs | .if_ xs => xs

/-- Whether "and" can be followed by the words for `e`. "If", "for every" and "there exists" start a new
claim if they are not about the objects of this one, and so does "if" after "if": see `outOfScope?` in
`Distill.English.Grammar`. -/
private def Scope.goesOnWith (scope : Scope) (shape? : Option Shape) (e : Expr) : Bool :=
  let isAboutThem := scope.objects.any fun x => e.containsFVar x.fvarId!
  match scope, shape? with
  | .nothing, _ | _, none => true
  | .if_ _, some .implies => false
  | .if_ xs, some .forEvery => xs.isEmpty || isAboutThem
  | .if_ _, _ => true
  | .about _, _ => isAboutThem

/-- An object after "for every", perhaps with a bound: "n > 0". -/
private structure SaidObject where
  shown : Phrase
  noun? : Option SaidConcept
  isBounded : Bool := false

/-- `∀ {x : T}, P` as `∀ x : T, P`, as it is said. -/
private partial def withExplicitBinders : Expr → Expr
  | .forallE x t b _ => .forallE x (withExplicitBinders t) (withExplicitBinders b) .default
  | .lam x t b i => .lam x (withExplicitBinders t) (withExplicitBinders b) i
  | .app f a => .app (withExplicitBinders f) (withExplicitBinders a)
  | e => e

/-- Whether a proposition introduces a number of a kind that Lean could have chosen, or something about them. -/
private def hasGuessable (e : Expr) : Bool :=
  (e.find? fun e => e.isBinding && mentionsGuessed e.bindingDomain!).isSome

/-- Say a proposition in words: "for every x, if P then Q" instead of `∀ x, P → Q`. This is the only
place that does so. The words are text, and only what they are about is mathematics.

Words do not show how a proposition is put together as well as symbols do. So "and" and "or" only join
simple propositions, except that the last part can go on. Anything deeper is left as a formula.

With `objectsLast`, a simple claim about every object comes before the objects, as in "since
f n = g n for every n, f x = g x". -/
partial def sayProp (e : Expr) (objectsLast : Bool := false) : MetaM Phrase := do
  let e ← instantiateMVars e
  -- "Not P x for every x" would be about every x that it is not so.
  -- "There exists y such that P x y for every x" could mean a different y for each x.
  if objectsLast && (e.consumeMData.isAppOfArity ``Not 1 || e.consumeMData.isAppOfArity ``Exists 2) then return ← sayProp e
  cachedPhrase s!"say {objectsLast} {distill.describesObjects.get (← getOptions)} {distill.saysDivides.get (← getOptions)}" e do
  let hasObjects := (e.find? fun e => e.isForall || e.isAppOf ``Exists).isSome
  -- The types of objects are said if they do not follow from the rest.
  let needsTypes ← if !hasObjects then pure false else if ← isOfSeveralKinds e then pure true else if ← typesFollow e then pure false else
    let plain ← withOptions (·.setBool `pp.piBinderTypes false) (ppExprClean (withExplicitBinders e))
    if !(← readsAs plain e) then pure true else
    -- "For every n, n + 0 = n" is only about natural numbers because Lean has to take something.
    if !hasGuessable e then pure false else pure !(← withSomeNumber (readsAs plain e))
  -- They are missing in formulas for the same reason, and left out there if they follow.
  withOptions (fun o => if needsTypes then (o.setBool `pp.funBinderTypes true).setBool `pp.piBinderTypes true
      else o.setBool `pp.piBinderTypes false) do
    let said ← go needsTypes e
    let ps := parts ``And e
    if objectsLast || ps.length < 2 || said.hasWords || (← ps.allM isSimple) then return said
    -- Alone, claims that are put together themselves can be told apart by semicolons.
    let ps ← ps.mapM (sayProp ·)
    return said.shownAs (ps.dropLast.foldr (init := "and " ++ ps.getLast!) fun (p out : Phrase) => p ++ "; " ++ out)
where
  /-- "1 and n are coprime" can be about natural numbers and about integers: a library has these words for both. -/
  isOfSeveralKinds (e : Expr) : MetaM Bool := do
    let env ← getEnv
    let st := getConcepts env
    -- `Nat.Coprime` is only about natural numbers. `x ∈ s`, `a < b` and `¬P` are said in the same way of everything, and what stands beside them says of what.
    let isOfOneKind (c : Name) := Id.run do
      let some info := env.find? c | return false
      let mut type := info.type
      while true do
        let .forallE _ T rest bi := type | break
        let T := T.consumeMData
        if bi.isExplicit && !T.hasLooseBVars && !T.isProp && (T.getAppFn.isConst || T.isForall) then return true
        type := rest
      return false
    return e.getUsedConstants.any fun c => (st.byHead.getD c #[]).any fun id =>
      match st.byId[id]? with
      | some said => said.sense != .type && isOfOneKind c && (withWords st said).any fun other => headKey other.value.getLambdaBody != c
      | none => false
  withWords (st : ConceptState) (c : Concept) : Array Concept := st.byId.fold (init := #[]) fun found _ other =>
    if other.singular == c.singular && other.id != c.id then found.push other else found
  formula (e : Expr) : MetaM Phrase := do
    let e := e.consumeMData
    -- Lean prints this as `¬x ∈ A`.
    if e.isAppOfArity ``Not 1 && e.appArg!.isAppOfArity ``Membership.mem 5 then
      let member := e.appArg!
      return ← formulaPhrase e s!"{← ppExprClean member.appArg!} ∉ {← ppExprClean member.appFn!.appArg!}"
    if let some (_, a, b) := (e.not?).bind (·.eq?) then return ← formula (← mkAppM ``Ne #[a, b])
    -- With the types that Lean needs, since `2 / 3 < 1` is about natural numbers.
    let said ← formulaPhrase e (← if ← isProp e then ppClaim e else ppExprClean e)
    let some opposite ← opposite? e | return said
    let shown ← formulaPhrase opposite
    -- The document shows the source, typeset as what it means.
    match shown.text with
    | #[.math _ (some latex)] => return { said with text := shown.text, sourceText? := some #[.math said.source latex] }
    | _ => return said.shownAs shown
  /-- A proposition without connectives. -/
  simple (e : Expr) (isPart : Bool := false) : MetaM Phrase := do
    let e ← asNegation e
    let (body, isNegated) := if e.isAppOfArity ``Not 1 then (e.appArg!, true) else (e, false)
    -- "x is rational" for `¬ Irrational x`
    if isNegated then if let some said ← sayConcept? e (isNegated := false) then return said
    if let some said ← sayConcept? body isNegated then return said
    if distill.saysDivides.get (← getOptions) && body.isAppOfArity ``Dvd.dvd 4 then
      let slots := [("m", ← formulaPhrase (body.getArg! 2)), ("x", ← formulaPhrase body.appArg!)]
      return say (if isNegated then "{m} does not divide {x}" else "{m} divides {x}") slots
    -- "P is false", but `a ≠ b` and `x ∉ A`.
    if isNegated then
      let body ← instantiateMVars body
      if body.getAppFn.isFVar then
        let body ← formulaPhrase body
        return if isPart then "not " ++ body else body ++ " is false"
      -- There is `≠`, `∉` and `≥` for `¬ a < b`. A sign without an opposite needs its words: "a is not congruent to 1 modulo 3", and not "¬a ≡ 1 (mod 3)".
      if !body.isAppOf ``Eq && !body.isAppOf ``Membership.mem && (← opposite? e).isNone then
        if let some said ← conceptOf? body [.property, .ofType] (fun _ => true) then return ← said.claim true
    formula e
  isSimple (e : Expr) : MetaM Bool := return (← shapeOf? e).isNone
  /-- `P ∧ Q ∧ R` is `[P, Q, R]`. -/
  parts (op : Name) (e : Expr) : List Expr :=
    if e.consumeMData.isAppOfArity op 2 then e.consumeMData.appFn!.appArg! :: parts op e.consumeMData.appArg! else [e]
  /-- Go under a binder, with a name that says enough about its type. -/
  bind {α : Type} (needsTypes : Bool) (x : Name) (type body : Expr) (index : Nat)
      (k : Phrase → Option SaidConcept → (object body : Expr) → MetaM α) : MetaM α := do
    let name ← boundName x index
    let noun? ← if needsTypes then typeNoun? type else pure none
    let mut shown := mathPhrase name
    if needsTypes && noun?.isNone then
      let type_ ← ppExprClean type
      let typed := shown ++ " : " ++ (← formulaPhrase type)
      -- To a reader, a group is a set.
      shown := if type.isFVar then typed.shownAs { text := #[.math s!"{name} ∈ {type_}" s!"{name} \\in {type_}"] } else typed
    withLocalDeclD (.mkSimple name) type fun v => k shown noun? v (body.instantiate1 v).headBeta
  /-- "there exists δ > 0 such that P" for `∃ δ, δ > 0 ∧ P`. -/
  bounded (needsTypes : Bool) (x : Phrase) (noun? : Option SaidConcept) (v body : Expr) : MetaM (Phrase × Expr) := do
    let (``And, #[p, q]) := body.consumeMData.getAppFnArgs | return (x, body)
    if isBoundOn v p && (noun?.isSome || !needsTypes || (← saysType p)) then return (← formula p, q) else return (x, body)
  /-- Objects of one kind next to each other, where nothing is said of one alone. -/
  groupObjects (needsTypes : Bool) (xs : List SaidObject) : List (List Phrase × SaidObject) := Id.run do
    let mut groups : List (List Phrase × SaidObject) := []
    for x in xs do
      let isSame := groups.getLast?.any fun (_, y) => match y.noun?, x.noun? with
        | some n, some noun => n.one.source == noun.one.source
        -- Each `x : T` has its own "every".
        | none, none => !needsTypes
        | _, _ => false
      -- In "all numbers a and n > 0", both are positive.
      let isAlone := x.isBounded || groups.getLast?.any (·.2.isBounded)
      groups := match groups.getLast? with
        | some (ys, y) => if isSame && !isAlone then groups.dropLast ++ [(ys ++ [x.shown], y)] else groups ++ [([x.shown], x)]
        | none => [([x.shown], x)]
    return groups
  /-- "every natural number n and every set A" -/
  sayObjects (needsTypes : Bool) (xs : List SaidObject) : Phrase := Id.run do
    let groups := groupObjects needsTypes xs
    let say_ : List Phrase × SaidObject → Phrase := fun (xs, x) => x.noun?.elim (listPhrases xs) (·.named xs)
    let quantifier (g : List Phrase × SaidObject) : Phrase := if g.1.length > 1 && g.2.noun?.isSome then "all " else "every "
    match groups with
    | [] => return ""
    | first :: more =>
      let said := more.foldl (init := ("for " : Phrase) ++ quantifier first ++ say_ first) fun out g =>
        -- What comes after "for every n > 0" can depend on it.
        out ++ (if groups.any (·.2.isBounded) then ", for " else " and ") ++ quantifier g ++ say_ g
      if more.length < 2 then return said
      return said.shownAs (("for " : Phrase) ++ listPhrases (groups.map fun g => quantifier g ++ say_ g))
  /-- The objects of `∃ x y, P`, with the words for `P`. -/
  existing (needsTypes : Bool) (e : Expr) (index : Nat) (objects : Array Expr := #[]) : MetaM (List SaidObject × Phrase) := do
    let (``Exists, #[_, .lam x type body _]) := e.consumeMData.getAppFnArgs
      | return ([], ← go needsTypes e (.about objects))
    bind (needsTypes || saysNumber type body) x type body index fun x noun? v body => do
      let (shown, rest) ← bounded needsTypes x noun? v body
      let (more, said) ← existing needsTypes rest (index + 1) (objects.push v)
      return ({ shown, noun?, isBounded := shown.source != x.source } :: more, said)
  /-- "There exists k such that n = 2 * k" leaves open whether `k` is an integer. If it is in a set, that says it. -/
  saysNumber (type body : Expr) : Bool :=
    type.isConst && !match body.consumeMData.getAppFnArgs with
      | (``And, #[p, _]) => p.isAppOf ``Membership.mem
      | (``Membership.mem, _) => true
      | _ => false
  /-- What the facts `ps` say of each of `xs` alone, with the same adjectives, and the other facts: "positive" for `0 < a` and `0 < b`. -/
  sharedAdjectives (xs : List Expr) (ps : List Expr) : MetaM (List Phrase × List Expr) := do
    let mut said : List (Expr × Phrase) := []
    let mut others := []
    -- "less than b" says something of two objects.
    let isAdjective (c : Concept) := c.wordClass == .adjective && c.subjects.size == 1 && c.singular.all (· matches .word _)
    for p in ps do
      match ← conceptOf? p [.property] isAdjective with
      | some s => match s.subjects.toList.filter xs.contains with
        | [x] => said := said ++ [(x, s.one)]
        | _ => others := others ++ [p]
      | none => others := others ++ [p]
    let of (x : Expr) := said.filterMap fun (y, a) => if x == y then some a else none
    let first := (xs.head?.map of).getD []
    if first.isEmpty || !xs.all fun x => (of x).map (·.source) == first.map (·.source) then return ([], ps)
    return (first, others)
  /-- "there exist positive integers a, b, and c such that P", if all objects are of one kind and the same is known of each of them. -/
  described? (e : Expr) (index : Nat) (objects : Array (Expr × Phrase) := #[]) (kind? : Option SaidConcept := none) : MetaM (Option Phrase) := do
    if let (``Exists, #[_, .lam x type body _]) := e.consumeMData.getAppFnArgs then
      return ← bind true x type body index fun x noun? v body => do
        let some noun := noun? | return none
        if kind?.any (·.one.source != noun.one.source) then return none
        described? body (index + 1) (objects.push (v, x)) (some noun)
    let (adjectives, facts@(_ :: _)) ← sharedAdjectives (objects.toList.map (·.1)) (parts ``And e) | return none
    if adjectives.isEmpty then return none
    let some kind := kind? | return none
    let with_ (noun : Phrase) : Phrase := adjectives.foldr (fun (a out : Phrase) => a ++ (" " : Phrase) ++ out) noun
    let kind := { kind with singular := with_ kind.singular, plural := with_ kind.plural }
    let named := kind.named (objects.toList.map (·.2))
    let rest := mkAndN facts
    -- "satisfying 2a + 3b = 4c", but "such that a divides b"
    let with_ := if facts.length == 1 && !(← go true rest (.about (objects.map (·.1)))).hasWords then "satisfying" else "such that"
    let slots := [("xs", if objects.size == 1 then withArticle named else named), ("body", ← go true rest (.about (objects.map (·.1))))]
    return some <| say ((if objects.size == 1 then "there exists {xs} " else "there exist {xs} ") ++ with_ ++ " {body}") slots
  /-- `∃ x, P` as "there exists x such that P", and `∃ x y, P` as "there exist x and y such that P". -/
  sayExists (needsTypes : Bool) (x : Name) (type body : Expr) (index : Nat) (isNegated : Bool) : MetaM Phrase := do
    if distill.describesObjects.get (← getOptions) && !isNegated then
      if let some said ← described? (← mkAppM ``Exists #[.lam x type body .default]) index then return said
    -- If this does not fit all of the objects, it is not said of the last ones either.
    withOptions (distill.describesObjects.set · false) <| bind (needsTypes || saysNumber type body) x type body index fun x noun? v body => do
      let (shown, body) ← bounded needsTypes x noun? v body
      let object := match noun? with
        | some n => if isNegated then n.named [shown] else withArticle (n.named [shown])
        | none => shown
      let said := say (if isNegated then "there is no {x} such that {body}" else "there exists {x} such that {body}")
        [("x", object), ("body", ← go needsTypes body (.about #[v]))]
      if !body.consumeMData.isAppOfArity ``Exists 2 then return said
      let (more, inner) ← existing needsTypes body (index + 1) #[v]
      let all := { shown, noun?, isBounded := shown.source != x.source } :: more
      let groups := groupObjects needsTypes all
      -- "no integers a and b" is clear, and "no integer a and set B" is not.
      if isNegated && groups.length > 1 then return said
      let objects := groups.map fun (xs, x) => match x.noun? with
        | some n => if xs.length == 1 && !isNegated then withArticle (n.named xs) else n.named xs
        | none => listPhrases xs
      let listed := say (if isNegated then "there are no {xs} such that {body}" else "there exist {xs} such that {body}")
        [("xs", listPhrases objects), ("body", inner)]
      -- "integers a, b, and c" is one list, and "D : α and a set z" is hard to read as one.
      return if groups.length == 1 && all.all (·.noun?.isSome) then listed else said.shownAs listed
  /-- `P`, `Q` and `R` for `P → Q → R`, if the words for `P` and `Q` can be joined. -/
  premises (e : Expr) : MetaM (List Expr × Expr) := do
    let .forallE _ p q _ := e.consumeMData | return ([], e)
    if q.hasLooseBVars || !(← isProp p) || !(← (parts ``And p).allM isSimple) then return ([], e)
    let (more, claim) ← premises q
    return (parts ``And p ++ more, claim)
  /-- "P x for every x, and Q y for every y": here the commas show what every object is about. -/
  universals? (ps : List Expr) : MetaM (Option Phrase) := do
    let isClear (p : Expr) : MetaM Bool := do
      if (← shapeOf? p).isNone then return true
      forallTelescope p fun xs claim => do
        if !(← isSimple claim) || claim.consumeMData.isAppOfArity ``Not 1 then return false
        -- Every assumption is a bound on the object before it.
        (Array.range xs.size).allM fun i => do
          let type ← inferType xs[i]!
          if !(← isProp type) then return true
          return i > 0 && isBoundOn xs[i - 1]! type
    if !(← ps.allM isClear) then return none
    let said ← ps.mapM fun p => sayProp p (objectsLast := true)
    return some (said.tail.foldl (init := said.head!) fun (out p : Phrase) => out ++ ", and " ++ p)
  /-- "(a is odd and b is even) or (a is even and b is odd)", with parentheses that say what belongs together. A statement without words is a formula. -/
  mixed? (shape : Shape) (ps : List Expr) : MetaM (Option Phrase) := do
    let other := if shape == .and then ``Or else ``And
    unless ps.any (·.consumeMData.isAppOfArity other 2) do return none
    unless ← ps.allM fun p => (parts other p).allM isSimple do return none
    let words := if shape == .and then (" and ", " or ") else (" or ", " and ")
    let join (word : String) : List Phrase → Phrase
      | [] => ""
      | p :: ps => ps.foldl (init := p) fun out p => out ++ word ++ p
    let said ← ps.mapM fun p => do
      (parts other p).mapM fun q => simple q (isPart := true)
    let hasWords (p : Phrase) := p.text.any fun | .text s => s.toList.any Char.isAlpha | .atom .. => true | _ => false
    unless said.any (·.any hasWords) do return none
    return some <| join words.1 <| said.map fun inner => if inner.length > 1 then "(" ++ join words.2 inner ++ ")" else join words.2 inner
  /-- Words for a part of "if …, then …" that is put together itself, where the commas say where it ends. -/
  inside? (needsTypes : Bool) (e : Expr) : MetaM (Option Phrase) := do
    match ← shapeOf? e, e.consumeMData with
    | some .and, _ => if ← (parts ``And e).dropLast.allM isSimple then return none else universals? (parts ``And e)
    | some .or, _ => if ← (parts ``Or e).dropLast.allM isSimple then return none else return some (← go needsTypes e)
    | some .implies, .forallE _ p q _ =>
      if q.hasLooseBVars || p.isAppOf ``Not || q.isAppOf ``Not || q.isConstOf ``False || !(← isSimple p) || !(← isSimple q) then return none
      return some ((← simple p) ++ " implies " ++ (← simple q))
    | _, _ => return none
  /-- "There is no x such that P if and only if Q" would say `Q` of the whole, if it is not about `x`. -/
  goesOutside (e : Expr) : Bool := Id.run do
    let mut body := e.consumeMData
    let mut count := 0
    while true do
      let (``Exists, #[_, .lam _ _ rest _]) := body.getAppFnArgs | break
      count := count + 1
      body := rest.consumeMData
    let some (p, q) := body.iff? | return false
    return count > 0 && !(List.range count).any q.hasLooseBVar && (List.range count).any p.hasLooseBVar
  /-- Whether it is clear that the objects of `p` are only what `p` is about, and `q` is outside: `p` mentions them, and nothing in `q` has their names. -/
  isClearlyInside (p q : Expr) : MetaM Bool := do
    let mut body := p.consumeMData
    let mut names : Array Name := #[]
    while true do
      let (``Exists, #[_, .lam x _ rest _]) := body.getAppFnArgs | break
      names := names.push x.eraseMacroScopes
      body := rest.consumeMData
    unless (List.range names.size).all body.hasLooseBVar do return false
    let others ← (collectFVars {} q).fvarIds.mapM fun x => return (← x.getUserName).eraseMacroScopes
    let rec bound : Expr → Array Name
      | .lam x t b _ | .forallE x t b _ => #[x.eraseMacroScopes] ++ bound t ++ bound b
      | .app f a => bound f ++ bound a
      | .mdata _ e => bound e
      | _ => #[]
    if (others ++ bound q).any names.contains then return false
    (parts ``And body).allM isSimple
  go (needsTypes : Bool) (e : Expr) (scope : Scope := .nothing)
      (vars : List SaidObject := []) : MetaM Phrase := do
    let e ← asNegation e
    let forEvery (body : Phrase) : Phrase := if vars.isEmpty then body else sayObjects needsTypes vars ++ ", " ++ body
    match ← shapeOf? e, e with
    | some .forEvery, .forallE x type body _ =>
      bind needsTypes x type body vars.length fun x noun? v body => do
        let objects := (if vars.isEmpty then #[] else scope.objects).push v
        if let .forallE _ p q _ := body then
          -- After "every n > 0", nothing says yet what kind of object n is, and "every i" could not be read.
          let isVague : MetaM Bool := do
            return noun?.isNone && (← shapeOf? q) == some .forEvery && !(p.consumeMData.getAppArgs.any (·.hasAnyFVar (· != v.fvarId!)))
          if !q.hasLooseBVars && isBoundOn v p && (noun?.isSome || !needsTypes || (← saysType p)) then unless ← isVague do
            return ← go needsTypes q (.about objects) (vars ++ [{ shown := ← formula p, noun?, isBounded := true }])
        go needsTypes body (.about objects) (vars ++ [{ shown := x, noun? }])
    | some .implies, .forallE _ p q _ =>
      let isFlat ← (parts ``And p).allM isSimple
      -- "if there exists x such that P, then Q": the comma ends the first part.
      let goesOn := (← shapeOf? p) matches some .exists_ | some .forEvery | some .not
      let said? ← if isFlat || goesOn then pure none else
        if (← shapeOf? p) == some .or then some <$> go needsTypes p else inside? needsTypes p
      let q? ← if (← shapeOf? q) == some .implies then pure none else inside? needsTypes q
      let goesOn := goesOn || said?.isSome
      let p ← if let some said := said? then pure ((← formula p).shownAs said)
        else if isFlat then go needsTypes p else if goesOn then go needsTypes p (.if_ scope.objects) else formula p
      -- "if P, then if Q, then R" is easier to follow with commas.
      let isNested := distill.describesObjects.get (← getOptions) || goesOn || q?.isSome || (← shapeOf? q) == some .implies || q.isForall
      let said := say (if isNested then "if {p}, then {q}" else "if {p} then {q}")
        [("p", p), ("q", ← if let some said := q? then (·.shownAs said) <$> formula q else go needsTypes q (.if_ scope.objects))]
      if q.isForall then
        let (ps, claim) ← premises e
        -- "If P, then if Q then R" asks for Q too late.
        if ps.length > 1 && !claim.isForall then
          let slots := [("ps", listPhrases (← ps.mapM fun p => simple p)), ("claim", ← go needsTypes claim (.if_ scope.objects))]
          return forEvery <| said.shownAs <| say
            (if claim.consumeMData.isFalse then "if {ps}, then we have a contradiction" else "if {ps}, then {claim}") slots
      if !q.consumeMData.isFalse then return forEvery said
      return forEvery (said.shownAs (say "if {p}, then we have a contradiction" [("p", p)]))
    | some .iff, _ =>
      let sides := [e.appFn!.appArg!, e.appArg!]
      let areFlat ← sides.allM fun p => do
        match ← shapeOf? p with
        | none => return true
        | some .and => (parts ``And p).allM isSimple
        | some .or => (parts ``Or p).allM isSimple
        -- "There exist x and y such that P if and only if Q": what is about neither `x` nor `y` is no part of what they satisfy.
        | some .exists_ => if vars.isEmpty && scope matches .nothing then isClearlyInside p (if p == sides[0]! then sides[1]! else sides[0]!) else return false
        | _ => return false
      unless areFlat do
        let said := forEvery (← formula e)
        -- Alone, a comma can show where the first side ends. English that is read has no such comma.
        if !vars.isEmpty || !(scope matches .nothing) || (← sides.anyM fun p => return (← shapeOf? p) == some .implies) then return said
        let sides ← sides.mapM (go needsTypes ·)
        return said.shownAs (sides[0]! ++ ", if and only if " ++ sides[1]!)
      let sides ← sides.mapM (go needsTypes ·)
      return forEvery (sides[0]! ++ " if and only if " ++ sides[1]!)
    | some .exists_, _ =>
      let .lam x type body _ := e.appArg! | return forEvery (← formula e)
      if goesOutside e then return forEvery (← formula e)
      return forEvery (← sayExists needsTypes x type body vars.length (isNegated := false))
    | some .not, _ =>
      if goesOutside e.appArg! then return forEvery (← formula e)
      if let .lam x type body _ := if e.appArg!.consumeMData.isAppOfArity ``Exists 2 then e.appArg!.consumeMData.appArg! else e then
        return forEvery (← sayExists needsTypes x type body vars.length (isNegated := true))
      return forEvery ("it is not the case that " ++ (← go needsTypes e.appArg!))
    | some shape, _ =>
      let ps := parts (if shape == .and then ``And else ``Or) e
      if let some said ← mixed? shape ps then return forEvery said
      unless ← ps.dropLast.allM isSimple do
        let said ← formula e
        if shape == .and && vars.isEmpty && !(scope matches .if_ _) then
          if let some all ← universals? ps then return said.shownAs all
        let isClear ← ps.allM fun p => return (← shapeOf? p) matches none | some .exists_
        if shape != .or || !isClear || scope matches .if_ _ then return forEvery said
        -- "either … or" says where the first part starts, and the comma where it ends.
        let ps ← ps.mapM (go needsTypes ·)
        return forEvery (said.shownAs (ps.tail.foldl (init := ("either " : Phrase) ++ ps.head!) fun (out p : Phrase) => out ++ ", or " ++ p))
      let shape? ← shapeOf? ps.getLast!
      -- "P and Q ∨ R" would mix the two ways to write it.
      let goesOn := shape == .or || scope.goesOnWith shape? ps.getLast!
      if (shape? matches some .and | some .or | some .iff | some .not) || !goesOn then
        return forEvery (← formula e)
      let word := if shape == .and then " and " else " or "
      -- "P or P is false" could be read as "(P or P) is false".
      let mut first : List Phrase := []
      for p in ps.dropLast do first := first ++ [← simple p (isPart := first.any (·.text.size == 1))]
      let last ← if shape?.isNone then simple ps.getLast! (isPart := first.any (·.text.size == 1))
        else go needsTypes ps.getLast! scope
      let said : Phrase := first.foldr (init := last) fun (p out : Phrase) => p ++ word ++ out
      if shape?.isSome then return forEvery said
      if shape == .and then
        let together := joinSaid ((first ++ [last]).zip (← ps.mapM saidOfOne?))
        if together.length < ps.length then return forEvery (said.shownAs (listPhrases together))
      return forEvery (said.shownAs (listPhrases (first ++ [last]) word.trimAscii.toString))
    | none, _ =>
      -- `∃! x, P`, which Lean itself does not have.
      if let (`ExistsUnique, #[_, .lam x type body _]) := e.getAppFnArgs then
        let shown ← bind needsTypes x type body vars.length fun x noun? v body => do
          return say "there is exactly one {x} such that {body}" [("x", noun?.elim x (·.named [x])),
            ("body", ← go needsTypes body (.about #[v]))]
        return forEvery ((← formula e).shownAs shown)
      if objectsLast && !vars.isEmpty then return (← simple e) ++ " " ++ sayObjects needsTypes vars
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

/-- `A ∩ B` for `Set.Intersection A B`, if an instance says that this is what `∩` means. -/
private def asWritten (new : Expr) (xs : Array Expr) : MetaM Expr := do
  let given ← xs.filterM fun x => return (← x.fvarId!.getDecl).binderInfo.isExplicit
  let #[a, b] := given | return new
  for operation in [``Union.union, ``Inter.inter, ``SDiff.sdiff, ``HasSubset.Subset, ``HasSSubset.SSubset] do
    if let some e ← observing? (mkAppM operation #[a, b]) then
      if ← withReducibleAndInstances (isDefEq e new) then return e
  return new

/-- What `name` means: a definition, or a concept that a library gives words and a meaning. -/
private def sayMeaning? (name : Name) : MetaM (Option Phrase) := do
  let env ← getEnv
  if let some c := conceptById? env name then
    -- What Lean takes for a kind of object says less than its description.
    if c.sense == .type && c.doc?.isSome then return none
    return ← lambdaTelescope c.value fun _ body => do
      let some said ← c.saidOf? body | return none
      return some (← sayMeaning body body said)
  let some (.defnInfo info) := definedAs? env name | return none
  -- `x ∈ A` is a field of `A`, and not a definition.
  if env.isProjectionFn name then return none
  lambdaTelescope info.value fun xs body => do
    -- What Lean makes of a recursive definition is not what its author wrote.
    if body.getUsedConstants.any fun c => isAuxRecursor env c || isRecCore env c || isMatcherCore env c then
      return none
    let new := mkAppN (.const name (info.levelParams.map .param)) xs
    return some (← sayMeaning (← asWritten new xs) body none)

/-- Everything there is to say about `name`, called `title`. -/
def explain (kind : AtomKind) (title : String) (name : Name) : MetaM Explanation := do
  let info ← match conceptById? (← getEnv) name with
    | some c => c.hoverInfo title
    | none => constHoverInfo kind title name
  -- What somebody wrote says it better.
  let env ← getEnv
  let written? := writtenDefinition? env (((conceptById? env name).bind (·.decl?)).getD name)
  let meaning? ← if written?.isSome then pure written? else try (·.map (·.text)) <$> sayMeaning? name catch _ => pure none
  return { info with kind, meaning?, sourceLine? := sourceLineOf? (← getEnv) name }

/-- A claim in the words of the author's subject, for what Distill tells the author: "'n' is even", and not `Even n`. The
formulas are in quotes, as in every message of Lean, and the page shows them as mathematics. -/
partial def inWords (e : Expr) : MetaM String := do
  if e.consumeMData.isConstOf ``False then return "there is a contradiction"
  try return quoted (← sayProp (← instantiateMVars e)).text catch _ => return s!"'{← ppExprClean e}'"
where
  quoted (text : RichText) : String := String.join <| text.toList.map fun
    | .text s | .code s => s
    | .math s _ => s!"'{s}'"
    | .atom _ children => quoted children

end Distill.Core
