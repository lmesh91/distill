import Distill.Core.Context
import Distill.Core.RenderCache
import Distill.Core.Registry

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

/-! ## Printing -/

/-- Whether a variable has a name that Lean made up, which must not be shown. -/
def hasMadeUpName (d : LocalDecl) : Bool :=
  !d.isImplementationDetail && (d.userName.hasMacroScopes ||
    match d.userName with
    | .str .anonymous s => s.isEmpty || s.startsWith "_"
    | n => n.isAnonymous)

/-- Sanitize hygienic/anonymous binder names in a `LocalContext` before pretty-printing so
generated English never leaks `✝` or internal `_` names. -/
def sanitizeLCtx (lctx : LocalContext) : MetaM LocalContext := do
  let mut out := lctx
  let declList := lctx.decls.toList.filterMap id
  let mut used : Std.HashSet String := declList.foldl (init := {}) fun acc d =>
    if !d.isImplementationDetail && !d.userName.hasMacroScopes then
      let r := toString d.userName
      if !r.isEmpty && r != "_" && !r.startsWith "_" then acc.insert r else acc
    else acc
  let vars := #["x", "y", "z", "a", "b", "c", "p", "q", "r", "u", "v", "w"]
  let mut vIdx := 0
  let mut pIdx := 0
  for d in declList do
    if d.isImplementationDetail then continue
    let raw := toString d.userName.eraseMacroScopes
    if d.userName.hasMacroScopes || raw.isEmpty || raw == "_" || raw.startsWith "_" then
      let isP ← try isProp d.type catch _ => pure false
      let mut cand := ""
      repeat
        if isP then
          pIdx := pIdx + 1
          cand := s!"h{pIdx}"
        else
          cand := if vIdx < vars.size then vars[vIdx]! else s!"v{vIdx - vars.size + 1}"
          vIdx := vIdx + 1
        if !used.contains cand then break
      used := used.insert cand
      out := out.setUserName d.fvarId (Name.mkSimple cand)
  return out

/-- What decides how `e` is printed. Two formulas that differ only in the identity of their
variables, such as `x ∈ A` before and after `A` is introduced again, have the same key. -/
private def formulaKey (lctx : LocalContext) (e : Expr) : Expr × Array (Name × Expr) :=
  let decls := (relevantLCtx lctx e).decls.toArray.filterMap id
  let index : Std.HashMap FVarId Nat :=
    decls.zipIdx.foldl (init := {}) fun m (d, i) => m.insert d.fvarId i
  let anonymize (e : Expr) : Expr := if !e.hasFVar then e else e.replace fun
    | .fvar id => index[id]?.map fun i => .fvar ⟨.num `_distill_key i⟩
    | _ => none
  (anonymize e, decls.map fun d => (d.userName, anonymize d.type))

/-- Pretty-print an `Expr` without universe, explicit-arg, or hygienic `✝` noise. -/
def ppExprClean (e : Expr) : MetaM String := do
  let e ← instantiateMVars e
  let lctx ← getLCtx
  let vars := (collectFVars {} e).fvarIds
  -- Renaming looks at every hypothesis, so only do it for a formula that needs it.
  let rename := vars.any fun id => (lctx.find? id).any hasMadeUpName
  let print : MetaM String := do
    withLCtx (← if rename then sanitizeLCtx lctx else pure (relevantLCtx lctx e)) #[] do
      withOptions (fun o => o.setBool `pp.universes false |>.setBool `pp.explicit false) do
        let e ← Meta.transform e (pre := fun sub => do
          if sub.isApp && sub.getAppFn.isLambda then return .visit sub.headBeta
          if sub.isAppOfArity ``List.Mem 3 then
            try return .done (← mkAppM ``Membership.mem #[sub.appArg!, sub.appFn!.appArg!])
            catch _ => return .continue
          return .continue)
        return (← ppExpr e).pretty
  if rename || e.hasExprMVar then print
  else cached (·.formulas) (formulaKey lctx e) print

/-- Whether `source` means `e` when Lean reads it here. -/
private def readsAs (source : String) (e : Expr) : MetaM Bool := withoutModifyingState do
  let .ok stx := Parser.runParserCategory (← getEnv) `term source | return false
  try
    let read ← Elab.Term.TermElabM.run' <| Elab.Term.withoutErrToSorry do
      instantiateMVars (← Elab.Term.elabTermAndSynthesize stx (some (mkSort .zero)))
    return !read.hasExprMVar && (← isDefEq read e)
  catch _ => return false

/-- Print the claim of a statement so that it can be read back. A claim about an object `x : ℤ` says
enough about its types, but `1 + 1 = 2` alone is about natural numbers. So a claim that is not about
any object gets as many types as Lean needs to read it as the same claim. -/
def ppClaim (e : Expr) : MetaM String := do
  let plain ← ppExprClean e
  let isAboutObject ← (collectFVars {} e).fvarIds.anyM fun id => do
    let type ← id.getType
    return !type.isSort && (← isClass? type).isNone
  if isAboutObject then return plain
  let withTypes (left : Bool) : MetaM String :=
    withOptions (·.setBool `pp.funBinderTypes true) do
      let leftSide := SubExpr.Pos.root.pushAppFn.pushAppArg
      let options := if left then ({} : SubExpr.PosMap Options).insert leftSide
          (({} : Options).setBool `pp.analysis.needsType true) else {}
      return (← PrettyPrinter.ppExprWithInfos e (optsPerPos := options)).fmt.pretty
  if ← readsAs plain e then return plain
  for left in [false, true] do
    let source ← withTypes left
    if ← readsAs source e then return source
  return plain

/-- Normalize a binder `Name` into a clean display name, inventing `h1`/`x` for anonymous or
hygienic names. -/
def cleanBinderName (n : Name) (isPropTy : Bool) (idx : Nat := 0) : String :=
  let raw := toString n.eraseMacroScopes
  if raw.isEmpty || raw == "_" || raw.startsWith "_" || n.hasMacroScopes then
    if isPropTy then s!"h{idx + 1}" else if idx == 0 then "x" else s!"x{idx + 1}"
  else raw

/-! ## Phrases -/

/-- Some English. -/
structure Phrase where
  /-- What the reader sees, with hovers. -/
  text : RichText := #[]
  /-- The same as Distill source. -/
  source : String := ""
  deriving Inhabited

/-- Words that mean nothing by themselves. -/
instance : Coe String Phrase := ⟨fun s => { text := if s.isEmpty then #[] else #[.text s], source := s }⟩

instance : Append Phrase where
  append a b :=
    let text := match a.text.back?, b.text[0]? with
      | some (TextPart.text s), some (TextPart.text t) =>
        a.text.pop.push (TextPart.text (s ++ t)) ++ b.text.extract 1
      | _, _ => a.text ++ b.text
    { text, source := a.source ++ b.source }

/-- A formula or a variable, which is shown as mathematics. -/
def mathPhrase (s : String) : Phrase := { text := if s.isEmpty then #[] else #[.math s], source := s }

/-- Fill the slots of a sentence: `say "Since {facts}, {claim}." [("facts", …), ("claim", …)]`. -/
def say (sentence : String) (slots : List (String × Phrase) := []) : Phrase :=
  match sentence.splitOn "{" with
  | [] => ""
  | first :: parts => parts.foldl (init := first) fun out part =>
    match part.splitOn "}" with
    | slot :: rest => out ++ (slots.lookup slot).getD "" ++ ("}".intercalate rest : String)
    | [] => out

/-- "a", "a and b", or "a, b, and c". -/
def listPhrases (ps : List Phrase) : Phrase :=
  match ps with
  | [] => ""
  | [a] => a
  | [a, b] => a ++ " and " ++ b
  | a :: more =>
    more.dropLast.foldl (init := a) (fun (out p : Phrase) => out ++ ", " ++ p) ++ ", and " ++
      more.getLast!

/-- One sentence after another. -/
def joinSentences : List Phrase → Phrase
  | [] => {}
  | first :: more => more.foldl (init := first) fun (out p : Phrase) => out ++ " " ++ p

/-- The phrase on one line, for formulas that Lean prints on several. -/
def Phrase.oneLine (p : Phrase) : Phrase :=
  { text := p.text.map go, source := join p.source }
where
  join (s : String) : String := if !s.contains '\n' then s else
    " ".intercalate ((s.split Char.isWhitespace).toStringList.filter (!·.isEmpty))
  go : TextPart → TextPart
    | .text s => .text s
    | .math s => .math (join s)
    | .code s => .code s
    | .atom info children => .atom info (children.map fun
      | .math s => .math (join s)
      | part => part)

/-! ## Propositions in words -/

/-- What a proposition is made of at the top, if there are words for it. -/
private inductive Shape where
  | forEvery | implies | exists_ | and | or
  deriving BEq

private def shapeOf? (e : Expr) : MetaM (Option Shape) := do
  match e.consumeMData with
  | .forallE _ type body _ =>
    if body.hasLooseBVar 0 then return some .forEvery
    return if ← isProp type then some .implies else none
  | e =>
    if e.isAppOfArity ``And 2 then return some .and
    if e.isAppOfArity ``Or 2 then return some .or
    if e.isAppOfArity ``Exists 2 then return some .exists_
    return none

/-- Say a proposition in words: "for every x, if P then Q" instead of `∀ x, P → Q`. This is the only
place that does so. The words are text, and only what they are about is mathematics.

Words do not show how a proposition is put together as well as symbols do. So "and" and "or" only join
formulas, except that the last part can go on. Anything deeper is left as a formula. -/
partial def sayProp (e : Expr) : MetaM Phrase := do
  let e ← instantiateMVars e
  -- Words do not give the types of objects, so they must follow from the rest.
  let needsTypes ← match ← shapeOf? e with
    | none => return ← formula e
    | some _ => pure <| (e.find? fun e => e.isForall || e.isAppOf ``Exists).isSome
  if needsTypes then
    let plain ← withOptions (·.setBool `pp.piBinderTypes false) (ppExprClean e)
    unless ← readsAs plain e do return ← formula e
  go e []
where
  formula (e : Expr) : MetaM Phrase := do
    let e := e.consumeMData
    -- Lean prints this as `¬x ∈ A`.
    if e.isAppOfArity ``Not 1 && e.appArg!.isAppOfArity ``Membership.mem 5 then
      let member := e.appArg!
      return mathPhrase s!"{← ppExprClean member.appArg!} ∉ {← ppExprClean member.appFn!.appArg!}"
    return mathPhrase (← ppExprClean e)
  isFormula (e : Expr) : MetaM Bool := return (← shapeOf? e).isNone
  /-- `P ∧ Q ∧ R` is `[P, Q, R]`. -/
  parts (op : Name) (e : Expr) : List Expr :=
    if e.consumeMData.isAppOfArity op 2 then e.consumeMData.appFn!.appArg! :: parts op e.consumeMData.appArg! else [e]
  bind (x : Name) (type body : Expr) (index : Nat) (k : Phrase → Expr → MetaM Phrase) : MetaM Phrase := do
    -- "for every x" about another `x` than the one in context would confuse.
    let isTaken (name : String) : MetaM Bool := return (← getLCtx).usesUserName (.mkSimple name)
    let name := cleanBinderName x false index
    let name ← if ← isTaken name then
        pure ((← ["y", "z", "w", "u", "v", s!"{name}'"].findM? fun n => return !(← isTaken n)).getD name)
      else pure name
    withLocalDeclD (.mkSimple name) type fun v => k (mathPhrase name) (body.instantiate1 v).headBeta
  go (e : Expr) (vars : List Phrase) : MetaM Phrase := do
    let e := e.consumeMData
    let forEvery (body : Phrase) : Phrase :=
      if vars.isEmpty then body
      else say "for every {vars}, {body}" [("vars", listPhrases vars), ("body", body)]
    match ← shapeOf? e, e with
    | some .forEvery, .forallE x type body _ => bind x type body vars.length fun x body => go body (vars ++ [x])
    | some .implies, .forallE _ p q _ =>
      let isSimple ← (parts ``And p).allM isFormula
      let p ← if isSimple then go p [] else formula p
      -- "if P, then if Q, then R" is easier to follow with commas.
      let isNested := (← shapeOf? q) == some .implies || q.isForall
      return forEvery (say (if isNested then "if {p}, then {q}" else "if {p} then {q}") [("p", p), ("q", ← go q [])])
    | some .exists_, _ =>
      let .lam x type body _ := e.appArg! | return forEvery (← formula e)
      return forEvery (← bind x type body vars.length fun x body => do
        return say "there exists {x} such that {body}" [("x", x), ("body", ← go body [])])
    | some shape, _ =>
      let ps := parts (if shape == .and then ``And else ``Or) e
      unless ← ps.dropLast.allM isFormula do return forEvery (← formula e)
      let last ← match ← shapeOf? ps.getLast! with
        | some .and | some .or => formula ps.getLast!
        | _ => go ps.getLast! []
      let word := if shape == .and then " and " else " or "
      let first ← ps.dropLast.mapM formula
      return forEvery (first.foldr (init := last) fun p out => p ++ word ++ out)
    | none, _ => return forEvery (← formula e)

/-! ## Formulas -/

/-- A formula in a proof, with what is in scope there. -/
structure Formula where
  expr : Expr
  lctx : LocalContext := {}
  mctx : MetavarContext := {}
  /-- Say "for every x, if P then Q" instead of `∀ x, P → Q`. -/
  inWords : Bool := false
  deriving Inhabited

/-- The formula `e`, where we are now. -/
def Formula.of (e : Expr) (inWords : Bool := false) : MetaM Formula :=
  return { expr := ← instantiateMVars e, lctx := ← getLCtx, mctx := ← getMCtx, inWords }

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

/-- The formula in words if it asks for them, and otherwise as mathematics. Empty if Lean cannot
print it. -/
def Formula.phrase (f : Formula) : MetaM Phrase := do
  -- Printing goes under binders and makes up variables for them. The formula's own variables may
  -- come from another run that made up the same ones, so use names that nothing else uses.
  let names ← getNGen
  setNGen { namePrefix := `_distill_print }
  try
    withMCtx f.mctx <| withLCtx f.lctx #[] <|
      if f.inWords then sayProp f.expr else return mathPhrase (← ppExprClean f.expr)
  catch _ => return {}
  finally setNGen names

/-- The formula in words, for a sentence that claims it. -/
def Formula.asClaim (f : Formula) : MetaM Phrase := { f with inWords := true }.phrase

/-- How the formula reads as Distill source. Empty if Lean cannot print it. -/
def Formula.print (f : Formula) : MetaM String := return (← f.phrase).source

/-- The formula as a fact that the reader already knows, which can be hovered. -/
def Formula.asFact (f : Formula) (allInWords : Bool := false) : MetaM Phrase := do
  -- "Since P and Q, R" lists facts. Longer words would hide where a fact ends and the claim starts.
  let isList := f.expr.consumeMData.isAppOfArity ``And 2 &&
    (f.expr.find? fun e => e.isForall || e.isAppOf ``Exists || e.isAppOf ``Or).isNone
  let said ← if isList || allInWords then f.asClaim else f.phrase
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

/-- A list of formulas. Two that read the same are said once. -/
def listFormulas (fs : Array Formula) (phrase : Formula → MetaM Phrase := Formula.phrase) :
    MetaM Phrase := do
  let ps ← fs.toList.mapM phrase
  return listPhrases (ps.foldl (init := []) fun out p =>
    if out.any (·.source == p.source) then out else out ++ [p])

/-- The facts in "Since …". One that needs words, such as "for every x, if P then Q", goes on as far as
it can, so it is the last one, and there is only one. -/
def sayFacts (fs : Array Formula) : MetaM Phrase := do
  let isLong (f : Formula) := (f.expr.find? fun e => e.isForall || e.isAppOf ``Exists || e.isAppOf ``Or).isSome
  let some i := fs.findIdx? isLong | return ← listFormulas fs Formula.asFact
  let long ← fs[i]!.asFact (allInWords := true)
  let rest := fs.eraseIdxIfInBounds i
  if rest.isEmpty then return long
  return (← listFormulas rest Formula.asFact) ++ ", and " ++ long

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
    | some (.math before) =>
      if isSymbol then out := out.pop.push (.math (before ++ between ++ a.extract file b))
      else out := out ++ #[.text between, .math (a.extract file b)]
    | _ =>
      if pos < a then out := out.push (.text between)
      out := out.push (.math (a.extract file b))
    pos := b
  if pos < stop then out := out.push (.text (pos.extract file stop))
  return out

end Distill.Core
