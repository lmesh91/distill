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

/-- Limit how long `act` may take, to about a tenth of what Lean allows a declaration. Most formulas
need a thousandth of this. -/
def withPrintingLimit (act : MetaM α) : MetaM α :=
  withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 20000 * 1000 }) act

/-- Do `act`, or give `otherwise` if it fails or takes too long. -/
def withinLimit (otherwise : α) (act : MetaM α) : MetaM α :=
  tryCatchRuntimeEx (withPrintingLimit act) fun _ => return otherwise

/-- Whether a variable has a name that Lean made up, which must not be shown. -/
def hasMadeUpName (d : LocalDecl) : Bool :=
  !d.isImplementationDetail && (d.userName.hasMacroScopes ||
    match d.userName with
    | .str .anonymous s => s.isEmpty || s.startsWith "_"
    | n => n.isAnonymous)

/-- Give every variable a name that can be shown, and no two the same one. Lean hides a variable when
a later one has its name, and shows it as `x✝`. A name depends only on the variables before it, so a
variable has the same name in every step of a proof. -/
def withReadableNames (lctx : LocalContext) : MetaM LocalContext := do
  let letters := #["x", "y", "z", "a", "b", "c", "p", "q", "r", "u", "v", "w"]
  let mut out := lctx
  let mut used : Std.HashSet String := {}
  for d in lctx do
    if d.isImplementationDetail then continue
    let given := toString d.userName.eraseMacroScopes
    let hasNone := d.userName.isAnonymous || given.isEmpty || given.startsWith "_"
    let mut name := given
    if hasMadeUpName d && (← try isProp d.type catch _ => pure false) then
      let mut i := 1
      while used.contains s!"h{i}" do i := i + 1
      name := s!"h{i}"
    else
      if hasNone then name := (letters.find? (!used.contains ·)).getD "x"
      while used.contains name do name := name ++ "'"
    used := used.insert name
    if name != toString d.userName then out := out.setUserName d.fvarId (.mkSimple name)
  return out

/-- Whether `withReadableNames` gives a variable another name. This is quick to see for most. -/
private def needsName (lctx : LocalContext) (d : LocalDecl) : Bool :=
  hasMadeUpName d || lctx.any fun other => !other.isImplementationDetail && other.index < d.index &&
    (other.userName == d.userName ||
      hasMadeUpName other && other.userName.eraseMacroScopes == d.userName)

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

/-- Lean's printer chooses another name if this one is taken inside. -/
private def withReadableBinder : Expr → Expr
  | .lam x type body info => .lam x.eraseMacroScopes type body info
  | .forallE x type body info => .forallE x.eraseMacroScopes type body info
  | e => e

/-- Pretty-print an `Expr` without universe, explicit-arg, or hygienic `✝` noise. -/
def ppExprClean (e : Expr) : MetaM String := do
  let e ← instantiateMVars e
  let lctx ← getLCtx
  let vars := (collectFVars {} e).fvarIds
  -- Renaming looks at every hypothesis, so only do it for a formula that needs it.
  let rename := vars.any fun id => (lctx.find? id).any (needsName lctx)
  let print : MetaM String := do
    withLCtx (← if rename then withReadableNames lctx else pure (relevantLCtx lctx e)) #[] do
      withOptions (fun o => o.setBool `pp.universes false |>.setBool `pp.explicit false) do
        let e ← Meta.transform e (pre := fun sub => do
          if sub.isApp && sub.getAppFn.isLambda then return .visit sub.headBeta
          if sub.isBinding && sub.bindingName!.hasMacroScopes then
            return .continue (withReadableBinder sub)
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
  -- If it takes Lean too long to say, it has not said so.
  withinLimit false do
    let read ← Elab.Term.TermElabM.run' <| Elab.Term.withoutErrToSorry do
      instantiateMVars (← Elab.Term.elabTermAndSynthesize stx (some (mkSort .zero)))
    return !read.hasExprMVar && (← isDefEq read e)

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

/-- Say a proposition in words: "for every x, if P then Q" instead of `∀ x, P → Q`. This is the only
place that does so. The words are text, and only what they are about is mathematics. -/
partial def sayProp (e : Expr) : MetaM Phrase := do
  go (← instantiateMVars e) []
where
  go (e : Expr) (vars : List Phrase) : MetaM Phrase := do
    let formula (e : Expr) : MetaM Phrase := return mathPhrase (← ppExprClean e)
    let forEvery (body : Phrase) : Phrase :=
      if vars.isEmpty then body
      else say "for every {vars}, {body}" [("vars", listPhrases vars), ("body", body)]
    match e.consumeMData with
    | .forallE x type body _ =>
      if body.hasLooseBVar 0 then
        let name := cleanBinderName x false vars.length
        withLocalDeclD (.mkSimple name) type fun v =>
          go (body.instantiate1 v) (vars ++ [mathPhrase name])
      else if ← isProp type then
        return forEvery (say "if {p} then {q}" [("p", ← formula type), ("q", ← formula body)])
      else return forEvery (← formula e)
    | _ => return forEvery (← formula e)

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

/-- `fs` without the formulas that occur earlier in it. -/
def withoutRepeats (fs : Array Formula) : Array Formula :=
  fs.foldl (init := #[]) fun out f => if out.any f.same then out else out.push f

/-- Print something about the formula in its own scope. `default` if Lean cannot. -/
private def Formula.printing [Inhabited α] (f : Formula) (print : MetaM α) : MetaM α := do
  -- Printing goes under binders and makes up variables for them. The formula's own variables may
  -- come from another run that made up the same ones, so use names that nothing else uses.
  let names ← getNGen
  setNGen { namePrefix := `_distill_print }
  try withinLimit default <| withMCtx f.mctx <| withLCtx f.lctx #[] print
  finally setNGen names

/-- The formula in words if it asks for them, and otherwise as mathematics. Empty if Lean cannot
print it. -/
def Formula.phrase (f : Formula) : MetaM Phrase := f.printing do
  if f.inWords then sayProp f.expr
  else if ← isProp f.expr then return mathPhrase (← ppClaim f.expr)
  else return mathPhrase (← ppExprClean f.expr)

/-- How the formula reads as Distill source. Empty if Lean cannot print it. -/
def Formula.print (f : Formula) : MetaM String := return (← f.phrase).source

/-- The symbol between the two sides of a formula such as `a = b`. -/
def Formula.symbol? (f : Formula) : MetaM (Option String) := f.printing do
  let .node _ _ #[_, .atom _ symbol, _] := (← PrettyPrinter.delab f.expr).raw | return none
  return some symbol.trimAscii.toString

/-- The formula as a fact that the reader already knows, which can be hovered. -/
def Formula.asFact (f : Formula) : MetaM Phrase := do
  let said ← f.phrase
  let marked := String.join <| said.text.toList.map fun
    | .math s => s!"`${s}$`"
    | part => part.plain
  let info : AtomInfo := {
    kind := .hypothesis
    title := "hypothesis"
    summary? := some s!"Hypothesis: {marked}"
    leanSignature? := some (← { f with inWords := false }.print) }
  return { said with text := #[.atom info said.text] }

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
