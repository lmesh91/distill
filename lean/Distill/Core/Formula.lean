import Distill.Core.Sentences

/-!
# Formulas and phrases

A `Formula` is a piece of mathematics together with what is in scope where it occurs. Distill keeps
formulas as Lean expressions for as long as it reasons about them, and prints them last.

A `Phrase` is some English: the text shown to the reader, and the same words as Distill source.
`say` fills a sentence's slots with phrases. The text says which parts are words and which are
mathematics, so that words are never typeset as a formula.
-/

namespace Distill.Core

open Lean Meta

/-! ## Formulas -/

/-- Where a fact comes from, if that says which one it is in fewer words. -/
inductive FactOrigin where
  /-- It was said when these objects were chosen: "by the choice of N". -/
  | choice (objects : Array Expr)
  /-- It was supposed at the start: "by assumption". -/
  | assumption
  /-- It is what an induction supposes: "by the inductive hypothesis". -/
  | inductiveHypothesis
  /-- The sentence before says it, as a claim or as something to suppose: "Therefore, …", "Then …". -/
  | justSaid (isClaim : Bool)
  deriving Inhabited

/-- A formula in a proof, with what is in scope there. -/
structure Formula where
  expr : Expr
  lctx : LocalContext := {}
  mctx : MetavarContext := {}
  /-- Say "for every x, if P then Q" instead of `∀ x, P → Q`. -/
  inWords : Bool := false
  origin? : Option FactOrigin := none
  deriving Inhabited

register_option distill.fieldsAsMembership : Bool := {
  defValue := false
  descr := "Say a field of a structure as membership, if that is what membership means there."
}

/-- `A.mem x` as `x ∈ A`: a field of a structure that says of each object whether it is in it. What a definition says shows the field, and no author has written it.
What an author has written about the field itself stays, so this is only for proofs that were found. The formula itself is another one then, and everything that is
made of it, its source and its LaTeX, says the same. -/
private def withMembership (e : Expr) : MetaM Expr := do
  unless distill.fieldsAsMembership.get (← getOptions) do return e
  let env ← getEnv
  Meta.transform e (post := fun e => do
    let some info := e.getAppFn.constName?.bind env.getProjectionFnInfo? | return .continue
    if info.fromClass || e.getAppNumArgs != info.numParams + 2 then return .continue
    try
      unless ← isProp e do return .continue
      let said ← mkAppM ``Membership.mem #[e.appFn!.appArg!, e.appArg!]
      return if ← withNewMCtxDepth <| withReducibleAndInstances <| isDefEq said e then .done said else .continue
    catch _ => return .continue)

/-- `(x, y).1 ∈ A` as `x ∈ A`. That is how it is read, and how everybody else writes it. -/
private partial def withoutProjections (env : Environment) (e : Expr) : Expr :=
  e.replace fun e => do
    let info ← e.getAppFn.constName?.bind env.getProjectionFnInfo?
    guard (!info.fromClass && e.getAppNumArgs ≥ info.numParams + 1)
    let made := (e.getArg! info.numParams).consumeMData
    guard (made.isAppOf info.ctorName && made.getAppNumArgs > info.numParams + info.i)
    return withoutProjections env (mkAppN (made.getArg! (info.numParams + info.i)) (e.getAppArgs.extract (info.numParams + 1) e.getAppNumArgs))

/-- The formula `e`, where we are now. -/
def Formula.of (e : Expr) (inWords : Bool := false) : MetaM Formula := do
  let e ← withMembership (← instantiateMVars e)
  return { expr := withoutDefaults (withoutProjections (← getEnv) e), lctx := ← getLCtx, mctx := ← getMCtx, inWords }

/-- Two formulas of one proof are the same if they are the same expression. -/
def Formula.same (a b : Formula) : Bool := a.expr == b.expr

/-- `P ∧ Q ∧ R` is `#[P, Q, R]`. -/
partial def Formula.conjuncts (f : Formula) : Array Expr := go f.expr
where
  go (e : Expr) : Array Expr :=
    let e := e.consumeMData
    if e.isAppOfArity ``And 2 then go e.appFn!.appArg! ++ go e.appArg! else #[e]

/-- `fs` without the formulas that occur earlier in it. -/
def withoutRepeats (fs : Array Formula) : Array Formula :=
  fs.foldl (init := #[]) fun out f => if out.any f.same then out else out.push f

/-- Print something about the formula in its own scope. `default` if Lean cannot. -/
def Formula.printing [Inhabited α] (f : Formula) (print : MetaM α) : MetaM α := do
  -- Printing goes under binders and makes up variables for them. The formula's own variables may
  -- come from another run that made up the same ones, so use names that nothing else uses.
  let names ← getNGen
  setNGen { namePrefix := `_distill_print }
  -- Lean needs to know that `G` is a group to read `x * y`, which has `[Group G]` inside.
  let instances := (collectFVars {} f.expr).fvarIds.toList.filterMap f.lctx.find?
  try withinLimit default <| withMCtx f.mctx <| withLCtx f.lctx #[] <| withLocalInstances instances print
  finally setNGen names

/-- The formula in words if it asks for them, and otherwise as mathematics. Empty if Lean cannot
print it. -/
def Formula.phrase (f : Formula) : MetaM Phrase := f.printing do
  if f.inWords then sayProp f.expr
  else if ← isProp f.expr then formulaPhrase f.expr (← ppClaim f.expr)
  else formulaPhrase f.expr

/-- The formula in words, for a sentence that claims it. -/
def Formula.asClaim (f : Formula) : MetaM Phrase := { f with inWords := true }.phrase

/-- The noun for the kind of object that this is: "natural number". -/
def Formula.kind? (f : Formula) : MetaM (Option SaidConcept) := f.printing do objectNoun? (← inferType f.expr)

/-- The variable that a comparison such as `4 ≤ n` bounds. -/
def Formula.comparedVariable? (f : Formula) : MetaM (Option Phrase) := f.printing do
  let e := f.expr.consumeMData
  if !e.isAppOfArity ``LE.le 4 && !e.isAppOfArity ``LT.lt 4 then return none
  if e.appArg!.isFVar then return some (← formulaPhrase e.appArg!) else return none

/-- How the formula reads as Distill source. Empty if Lean cannot print it. -/
def Formula.print (f : Formula) : MetaM String := do
  if f.inWords then return (← f.phrase).source
  -- A proof can be long, and typesetting it takes much longer than printing it.
  f.printing do if ← isProp f.expr then ppClaim f.expr else ppExprClean f.expr

/-- The symbol between the two sides of a formula such as `a = b` or `f =ᶠ[l] g`. -/
def Formula.symbol? (f : Formula) : MetaM (Option String) := f.printing do
  let .node _ _ parts := (← PrettyPrinter.delab f.expr).raw | return none
  if parts.size < 3 || !parts[1]!.isAtom || parts.back!.isAtom then return none
  let between ← (parts.extract 1 (parts.size - 1)).mapM fun
    | .atom _ symbol => pure symbol.trimAscii.toString
    | part => return toString (← PrettyPrinter.ppTerm ⟨part⟩)
  return some (String.join between.toList)

/-- Whether it is clear in a list of facts where this one ends, also in words. -/
def Formula.isListed (f : Formula) : Bool := (f.expr.find? fun e =>
  e.isForall || e.isAppOf ``Exists || e.isAppOf ``Or || e.isAppOf ``Iff).isNone

/-- The formula as a fact that the reader already knows, which can be hovered. -/
def Formula.asFact (f : Formula) (allInWords : Bool := false) (isAlone : Bool := true) : MetaM Phrase := do
  -- "Since P and Q, R" lists facts. Longer words would hide where a fact ends and the claim starts.
  -- In "since x ∈ A, and y ∈ B for every y ∈ A", the objects could belong to both facts.
  let said ← if allInWords then f.printing (sayProp f.expr (objectsLast := isAlone))
    else if f.isListed then f.asClaim else f.phrase
  withHover f said
where
  /-- The hover shows the fact as one formula, also when the sentence says it in words. -/
  withHover (f : Formula) (said : Phrase) : MetaM Phrase := do
    let formula ← { f with inWords := false }.print
    let info : AtomInfo := {
      kind := .hypothesis
      title := "hypothesis"
      summary? := some s!"Hypothesis: `${formula}$`"
      leanSignature? := some formula }
    return { said with text := #[.atom info said.text], sourceText? := said.sourceText?.map (#[.atom info ·]) }

/-- "Therefore," or "Then", if the sentence before says all of these facts. -/
def followsWord? (facts : Array Formula) : Option String := do
  let #[fact] := facts | none
  let some (.justSaid isClaim) := fact.origin? | none
  return if isClaim then "Therefore," else "Then"

/-- "the choice of N" or "assumption", which can be hovered to see the fact. Empty without an origin. -/
def Formula.sayOrigin (f : Formula) : MetaM Phrase := do
  match f.origin? with
  | none => return ""
  | some (.justSaid _) => return ""
  | some .assumption => Formula.asFact.withHover f "assumption"
  | some .inductiveHypothesis => Formula.asFact.withHover f "the inductive hypothesis"
  | some (.choice objects) =>
    let objects ← objects.toList.mapM fun x => { f with expr := x, inWords := false }.phrase
    Formula.asFact.withHover f ("the choice of " ++ listPhrases objects)

/-- Several formulas in words, without repeating any. -/
def formulaPhrases (fs : Array Formula) (phrase : Formula → MetaM Phrase := Formula.phrase) :
    MetaM (List Phrase) := do
  let ps ← fs.toList.mapM phrase
  return ps.foldl (init := []) fun out p =>
    if out.any (·.source == p.source) then out else out ++ [p]

/-- A list of formulas. Two that read the same are said once. -/
def listFormulas (fs : Array Formula) (phrase : Formula → MetaM Phrase := Formula.phrase) :
    MetaM Phrase := do
  return listPhrases (← formulaPhrases fs phrase)

/-- Whether saying this takes words that go on as far as they can, such as "for every x, …". -/
def Formula.isLong (f : Formula) : Bool := !f.isListed

def Formula.isFalse (f : Formula) : MetaM Bool :=
  return (← instantiateMVars f.expr).consumeMData.isConstOf ``False

/-- `said` are the words for `facts`. Those that share the adjective or the subject are joined. -/
private def joinFacts (facts : Array Formula) (said : List Phrase) : MetaM (List Phrase) := do
  -- One that was left out reads the same as another.
  if facts.size < 2 || facts.size != said.length then return said
  let env ← getEnv
  if (facts.filter (hasAdjective env ·.expr)).size < 2 then return said
  return joinSaid (said.zip (← facts.toList.mapM fun f => f.printing (saidOfOne? f.expr)))

/-- The facts in "Since …". One that needs words, such as "for every x, if P then Q", goes on as far as
it can, so such facts come last. `before` are statements of theorems, in words. -/
def sayFacts (fs : Array Formula) (before : List Phrase := []) : MetaM Phrase := do
  if fs.size == 1 && before.isEmpty then return ← fs[0]!.asFact (allInWords := true)
  let (long, short) := fs.partition (·.isLong)
  let said ← formulaPhrases short Formula.asFact
  let rest := before ++ said
  -- "f and g are injective"
  let together ← joinFacts short said
  let rest := if together.length < said.length then [listPhrases (before ++ together)] else rest
  let long ← formulaPhrases long (Formula.asFact · (allInWords := true) (isAlone := false))
  let first := if rest.isEmpty then [] else [listPhrases rest]
  match first ++ long with
  | [] => return ""
  | p :: ps => return ps.foldl (init := p) fun out p => out ++ ", and " ++ p

/-- What a sentence claims, in words. What goes on as far as it can is said at the end: "δ > 0 and for every x, …". -/
def sayClaims (fs : Array Formula) : MetaM Phrase := do
  if fs.size == 1 then return ← fs[0]!.asClaim
  let (long, short) := fs.partition (·.isLong)
  let shown ← joinFacts short (← formulaPhrases short Formula.asClaim)
  let first := if short.isEmpty then [] else [listPhrases shown]
  if long.isEmpty then return listPhrases shown
  let said ← listFormulas fs
  let p :: ps := first ++ (← formulaPhrases long Formula.asClaim) | return said
  return said.shownAs (ps.foldl (init := p) fun out p => out ++ (if short.size > 1 || long.size > 1 then ", and " else " and ") ++ p)

/-! ## Sentences that the author wrote -/

/-- The formulas in a sentence, from left to right: the parts that are Lean terms. The words of a
name, as in "the empty set", are not formulas. -/
partial def formulasIn (env : Environment) (stx : Syntax) : Array Syntax :=
  let categories := (Parser.parserExtension.getState env).categories
  let isOneOf (kind : SyntaxNodeKind) (category : Name) : Bool :=
    (categories.find? category).any (·.kinds.contains kind)
  -- "the square of n is even" can be read as an equation, which is not how it is meant if there are other ways.
  let saysIs (stx : Syntax) : Bool := (stx.find? fun s => s.isOfKind ``«term_=_» && s[1].isToken "is").isSome
  let isPhrase (stx : Syntax) : Bool :=
    (stx.find? fun s => s.getKind == `Distill.English.conceptTerm).isSome || saysIs stx
  let rec go (stx : Syntax) : Array Syntax :=
    match stx with
    | .ident .. => #[stx]
    | .node _ kind args =>
      if isOneOf kind `distill_phrase_word || isOneOf kind `distill_title_word then #[]
      else if isOneOf kind `term || (kind == choiceKind && args.any (isOneOf ·.getKind `term)) then
        if isPhrase stx then args.flatMap go else #[stx]
      else if kind == choiceKind then
        let likely := args.filter (!saysIs ·)
        ((likely[0]?).orElse fun _ => args[0]?).elim #[] fun a => match a with
          | .node _ _ inside => inside.flatMap go
          | a => #[a]
      else args.flatMap go
    | _ => #[]
  go stx

/-- What the author wrote for `stx`, with its formulas marked as mathematics. Formulas with only a
symbol between them are one, as in "Let x ∈ A". -/
def markFormulas (env : Environment) (file : String) (stx : Syntax) : RichText := Id.run do
  let some start := stx.getPos? | return #[]
  let some stop := stx.getTailPos? | return #[]
  let mut out : RichText := #[]
  let mut pos := start
  for formula in formulasIn env stx do
    let (some a, some b) := (formula.getPos?, formula.getTailPos?) | continue
    if a < pos then
      -- Each link of "a = b = c" is a formula, and starts with the end of the one before it.
      if let some (.math before ..) := out.back? then
        if pos < b then
          out := out.pop.push (.math (before ++ pos.extract file b))
          pos := b
      continue
    if b <= a then continue
    let between := pos.extract file a
    let symbol := between.trimAscii.toString
    let isSymbol := !symbol.isEmpty && symbol.toList.all fun c =>
      !c.isAlphanum && !",.;:()".contains c
    match out.back? with
    | some (.math before ..) =>
      if isSymbol then out := out.pop.push (.math (before ++ between ++ a.extract file b))
      else out := out ++ #[.text between, .math (a.extract file b)]
    | _ =>
      if pos < a then out := out.push (.text between)
      out := out.push (.math (a.extract file b))
    pos := b
  if pos < stop then out := out.push (.text (pos.extract file stop))
  return out

end Distill.Core
