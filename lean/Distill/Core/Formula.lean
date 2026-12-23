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

/-- A formula in a proof, with what is in scope there. -/
structure Formula where
  expr : Expr
  lctx : LocalContext := {}
  mctx : MetavarContext := {}
  /-- Say "for every x, if P then Q" instead of `∀ x, P → Q`. -/
  inWords : Bool := false
  deriving Inhabited

/-- `e` without the marks for arguments that Lean can fill in, which are not mathematics. -/
private def withoutDefaults (e : Expr) : Expr :=
  if (e.find? fun e => e.isAutoParam || e.isOptParam).isNone then e
  else e.replace fun e => if e.isAutoParam || e.isOptParam then some e.appFn!.appArg! else none

/-- The formula `e`, where we are now. -/
def Formula.of (e : Expr) (inWords : Bool := false) : MetaM Formula :=
  return { expr := withoutDefaults (← instantiateMVars e), lctx := ← getLCtx, mctx := ← getMCtx, inWords }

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
  try withinLimit default <| withMCtx f.mctx <| withLCtx f.lctx #[] print
  finally setNGen names

/-- The formula in words if it asks for them, and otherwise as mathematics. Empty if Lean cannot
print it. -/
def Formula.phrase (f : Formula) : MetaM Phrase := f.printing do
  let say : MetaM Phrase := do
    if f.inWords then sayProp f.expr
    else if ← isProp f.expr then formulaPhrase f.expr (← ppClaim f.expr)
    else formulaPhrase f.expr
  -- A bound variable gets a name that nothing in context has, so the key does not say enough then.
  if f.expr.hasExprMVar || (f.expr.find? (·.isBinding)).isSome then return ← say
  let lctx ← getLCtx
  if (collectFVars {} f.expr).fvarIds.any fun x => (lctx.find? x).any (needsName lctx) then return ← say
  let (text, source) ← cached (·.phrases) (formulaKey lctx f.expr, f.inWords) do
    let said ← say
    return (said.text, said.source)
  return { text, source }

/-- The formula in words, for a sentence that claims it. -/
def Formula.asClaim (f : Formula) : MetaM Phrase := { f with inWords := true }.phrase

/-- The noun for the kind of object that this is: "natural number". -/
def Formula.kind? (f : Formula) : MetaM (Option SaidConcept) := f.printing do typeNoun? (← inferType f.expr)

/-- How the formula reads as Distill source. Empty if Lean cannot print it. -/
def Formula.print (f : Formula) : MetaM String := return (← f.phrase).source

/-- The symbol between the two sides of a formula such as `a = b`. -/
def Formula.symbol? (f : Formula) : MetaM (Option String) := f.printing do
  let .node _ _ #[_, .atom _ symbol, _] := (← PrettyPrinter.delab f.expr).raw | return none
  return some symbol.trimAscii.toString

/-- Whether it is clear in a list of facts where this one ends, also in words. -/
def Formula.isListed (f : Formula) : Bool := (f.expr.find? fun e =>
  e.isForall || e.isAppOf ``Exists || e.isAppOf ``Or || e.isAppOf ``Iff).isNone

/-- The formula as a fact that the reader already knows, which can be hovered. -/
def Formula.asFact (f : Formula) (allInWords : Bool := false) : MetaM Phrase := do
  -- "Since P and Q, R" lists facts. Longer words would hide where a fact ends and the claim starts.
  let said ← if f.isListed || allInWords then f.asClaim else f.phrase
  -- The hover shows the fact as one formula, also when the sentence says it in words.
  let formula ← { f with inWords := false }.print
  let info : AtomInfo := {
    kind := .hypothesis
    title := "hypothesis"
    summary? := some s!"Hypothesis: `${formula}$`"
    leanSignature? := some formula }
  return { said with text := #[.atom info said.text] }

/-- Whether there are words for a part of this, and not only a formula. -/
def Phrase.hasWords (p : Phrase) : Bool := p.text.size > 1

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
def Formula.isLong (f : Formula) : Bool := (f.expr.find? fun e => e.isForall || e.isAppOf ``Exists).isSome

/-- The facts in "Since …". One that needs words, such as "for every x, if P then Q", goes on as far as
it can, so it is the last one, and there is only one. `before` are statements of theorems, in words. -/
def sayFacts (fs : Array Formula) (before : List Phrase := []) : MetaM Phrase := do
  if fs.size == 1 && before.isEmpty then return ← fs[0]!.asFact (allInWords := true)
  let some i := fs.findIdx? (·.isLong) | return listPhrases (before ++ (← formulaPhrases fs Formula.asFact))
  let long ← fs[i]!.asFact (allInWords := true)
  let rest := before ++ (← formulaPhrases (fs.eraseIdxIfInBounds i) Formula.asFact)
  if rest.isEmpty then return long
  return listPhrases rest ++ ", and " ++ long

/-- What a sentence claims. One claim is said in words, and a list is easier to read as formulas. -/
def sayClaims (fs : Array Formula) : MetaM Phrase :=
  if fs.size == 1 then fs[0]!.asClaim else listFormulas fs

/-! ## Sentences that the author wrote -/

/-- The formulas in a sentence, from left to right: the parts that are Lean terms. The words of a
name, as in "the empty set", are not formulas. -/
partial def formulasIn (env : Environment) (stx : Syntax) : Array Syntax :=
  let categories := (Parser.parserExtension.getState env).categories
  let isOneOf (kind : SyntaxNodeKind) (category : Name) : Bool :=
    (categories.find? category).any (·.kinds.contains kind)
  let rec go (stx : Syntax) : Array Syntax :=
    match stx with
    | .ident .. => #[stx]
    | .node _ kind args =>
      if isOneOf kind `distill_phrase_word || isOneOf kind `distill_title_word then #[]
      else if isOneOf kind `term || (kind == choiceKind && args.any (isOneOf ·.getKind `term)) then
        #[stx]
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
    if a < pos || b <= a then continue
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
