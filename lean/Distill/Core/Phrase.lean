import Distill.Core.Letters
import Distill.Core.Context
import Distill.Core.RenderCache
import Distill.Core.Registry
import Distill.Core.WholeNumbers

/-!
# Printing formulas, and phrases with formulas in them

A `Phrase` keeps words and formulas apart, and has the same text as Distill source.
-/

namespace Distill.Core

open Lean Meta

/-! ## Printing -/

/-- Limit how long `act` may take, to about a tenth of what Lean allows a declaration. Most formulas
need a thousandth of this. -/
def withPrintingLimit (act : MetaM α) (heartbeats := 20000) : MetaM α :=
  withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := heartbeats * 1000 }) act

/-- Do `act`, or give `otherwise` if it fails or takes too long. -/
def withinLimit (otherwise : α) (act : MetaM α) (heartbeats := 20000) : MetaM α :=
  tryCatchRuntimeEx (withPrintingLimit act heartbeats) fun _ => return otherwise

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
  -- Only look at what comes before it. A proof can have hundreds of facts after its objects.
  hasMadeUpName d || (List.range d.index).any fun i => (lctx.decls[i]?.join).any fun other =>
    !other.isImplementationDetail && (other.userName == d.userName ||
      hasMadeUpName other && other.userName.eraseMacroScopes == d.userName)

/-- The names that `e` gives to objects inside it, and those that `sayProp` may give them. -/
private def innerNames (e : Expr) : List Name := Id.run do
  let binder? := e.find? fun e => e.isBinding
  if binder?.isNone then return []
  let mut names : NameSet := .ofList [`x, `y, `z, `w, `u, `v]
  let mut left := #[e]
  repeat
    let some e := left.back? | break
    left := left.pop
    match e with
    | .forallE x a b _ | .lam x a b _ => names := names.insert x.eraseMacroScopes; left := left ++ #[a, b]
    | .app f a => left := left ++ #[f, a]
    | .mdata _ e | .proj _ _ e => left := left.push e
    | .letE x a v b _ => names := names.insert x.eraseMacroScopes; left := left ++ #[a, v, b]
    | _ => pure ()
  return names.toList.flatMap fun x => [x, x.appendAfter "'"]

/-- Do `act` where the variables of `e` have names that can be shown. Renaming looks at every
hypothesis, so this is only done for a formula that needs it. -/
private def withNamesFor (e : Expr) (act : MetaM α) : MetaM α := do
  let lctx ← getLCtx
  let rename := (collectFVars {} e).fvarIds.any fun id => (lctx.find? id).any (needsName lctx)
  if rename then withReader ({ · with lctx := ← withReadableNames lctx }) act else act

/-- What decides how `e` is shown when `mode` is done with it, or `none` if too much does. Two formulas
that differ only in the identity of their variables, such as `x ∈ A` before and after `A` is introduced
again, have the same key. -/
private def formulaKey? (mode : String) (e : Expr) : MetaM (Option FormulaKey) := do
  if e.hasMVar || (renderCacheExt.getState (← getEnv)).isNone then return none
  let lctx ← getLCtx
  -- Such a name depends on everything in scope.
  if (collectFVars {} e).fvarIds.any fun id => (lctx.find? id).any (needsName lctx) then return none
  let decls := (relevantLCtx lctx e).decls.toArray.filterMap id
  let index : Std.HashMap FVarId Nat :=
    decls.zipIdx.foldl (init := {}) fun m (d, i) => m.insert d.fvarId i
  let anonymize (e : Expr) : Expr := if !e.hasFVar then e else e.replace fun
    | .fvar id => index[id]?.map fun i => .fvar ⟨.num `_distill_key i⟩
    | _ => none
  let options ← getOptions
  let types : Nat := [`pp.funBinderTypes, `pp.piBinderTypes, `pp.numericTypes, `pp.coercions.types, `pp.explicit].foldl (init := 0) fun n o =>
    3 * n + match (options.get? o : Option Bool) with | none => 0 | some false => 1 | some true => 2
  return some {
    mode := s!"{mode} {types}", formula := anonymize e
    variables := decls.map fun d => (d.userName, anonymize d.type)
    taken := (innerNames e).filter lctx.usesUserName }

/-- `compute` for the formula `e`, or what it was before. -/
def cachedString (mode : String) (e : Expr) (compute : MetaM String) : MetaM String := do
  let some key ← formulaKey? mode e | compute
  cached (·.formulas) key compute

/-- Lean's printer chooses another name if this one is taken inside. -/
private def withReadableBinder : Expr → Expr
  | .lam x type body info => .lam x.eraseMacroScopes type body info
  | .forallE x type body info => .forallE x.eraseMacroScopes type body info
  | e => e

/-- `(a, b).1` is `a`. Substituting leaves such terms behind. -/
private def partOfPair? (env : Environment) (e : Expr) : Option Expr := do
  let info ← env.getProjectionFnInfo? (← e.getAppFn.constName?)
  guard (!info.fromClass && e.getAppNumArgs == info.numParams + 1)
  let made := e.appArg!
  let .ctorInfo ctor ← definedAs? env (← made.getAppFn.constName?) | none
  guard (ctor.name == info.ctorName && made.getAppNumArgs == ctor.numParams + ctor.numFields)
  return made.getArg! (ctor.numParams + info.i)

/-- `lctx` and `e` with every universe known. What Lean has read on trial can have some that it has given up, and stops at one that it has
never heard of. Whoever has Lean read or compare something in a context from the past goes through here. The size of a type says nothing about what
is in it, so it is the usual one. -/
def withKnownUniverses (mctx : MetavarContext) (lctx : LocalContext) (e : Expr) : LocalContext × Expr :=
  let known (e : Expr) : Expr := if !e.hasLevelMVar then e else
    (instantiateMVarsCore mctx e).1.replaceLevel fun | .mvar _ => some (.succ .zero) | _ => none
  let isKnown (d : LocalDecl) := !d.type.hasLevelMVar && !(d.value?.any (·.hasLevelMVar))
  (lctx.decls.foldl (init := lctx) fun lctx d? => match d? with
    | some d => if isKnown d then lctx else lctx.modifyLocalDecl d.fvarId fun d =>
        let d := d.setType (known d.type)
        if let some v := d.value? then d.setValue (known v) else d
    | none => lctx, known e)

/-- Whether `source` means `e` when Lean reads it here, where it expects a `type?`. -/
def readsAs (source : String) (e : Expr) (type? : Option Expr := some (mkSort .zero)) : MetaM Bool := withoutModifyingState do
  let mctx ← getMCtx
  let (lctx, e) := withKnownUniverses mctx (← getLCtx) e
  let type? := type?.map fun type => (withKnownUniverses mctx {} type).2
  -- All of this was there before the text.
  withLCtx lctx (← getLocalInstances) <| around ({ · with knownBefore := lctx.numIndices + 1 }) do
  let .ok stx := Parser.runParserCategory (← getEnv) `term source | return false
  -- If it takes Lean too long to say, it has not said so.
  withinLimit false (heartbeats := 2000) do
    let read ← Elab.Term.TermElabM.run' <| Elab.Term.withoutErrToSorry do
      instantiateMVars (← Elab.Term.elabTermAndSynthesize stx type?)
    -- Two ways to the same instance are the same, but nobody reads a definition as what it unfolds to.
    return !read.hasMVar && (← withReducibleAndInstances (isDefEq read e))

/-- `⟨2, h⟩ : Fin 3` is the number 2. -/
private def finLiteral? (e : Expr) : MetaM (Option Expr) := do
  let (``Fin.mk, #[size, value, _]) := e.getAppFnArgs | return none
  let (some _, some n) := (size.nat?, value.nat? <|> value.rawNatLit?) | return none
  try some <$> mkNumeral (mkApp (mkConst ``Fin) size) n catch _ => return none

/-- `e` with what tactics leave in it written as a reader finds it: `(fun i => p i) ⟨0, h⟩` is `p 0`. -/
def asRead (e : Expr) (renames := false) : MetaM Expr :=
  Meta.transform e (pre := fun sub => do
    if sub.isApp && sub.getAppFn.isLambda then return .visit sub.headBeta
    if let some part := partOfPair? (← getEnv) sub then return .visit part
    if let some value ← finLiteral? sub then return .done value
    if renames && sub.isBinding && sub.bindingName!.hasMacroScopes then
      return .continue (withReadableBinder sub)
    if sub.isAppOfArity ``List.Mem 3 then
      try return .done (← mkAppM ``Membership.mem #[sub.appArg!, sub.appFn!.appArg!])
      catch _ => return .continue
    return .continue)

/-- The names that a definition by rules has given to what its rules make: `node` for `BinaryTree.node`. -/
private def shortNames (env : Environment) (e : Expr) : List (Name × Name) :=
  e.getUsedConstants.toList.filterMap fun c => do
    guard <| !isOfLibrary env c && (definedAs? env c) matches some (.ctorInfo _)
    let short ← (getRevAliases env c).find? (·.isAtomic)
    return (c, short)

/-- For the formulas of a sentence, and not for Lean: a library can write `gcd(a, b, c)` for `Int.gcd (↑(Int.gcd a b)) c`, if it can be read as that. -/
register_option distill.onPaper : Bool := { defValue := false, descr := "print a formula as it is written in a sentence" }

open PrettyPrinter.Delaborator SubExpr in
/-- `x ^ n` for an integer `n`, which is `x ^ n.toNat` in Lean -/
@[delab app.HPow.hPow] def delabIntegerExponent : Delab := do
  unless distill.onPaper.get (← getOptions) do failure
  let e ← getExpr
  unless e.isAppOfArity ``HPow.hPow 6 && e.appArg!.isAppOfArity ``Int.toNat 1 do failure
  let x ← withAppFn (withAppArg delab)
  let n ← withAppArg (withAppArg delab)
  `($x ^ $n)

/-- Pretty-print an `Expr` without universe, explicit-arg, or hygienic `✝` noise. -/
def ppExprClean (e : Expr) : MetaM String := do
  let e ← instantiateMVars e
  let lctx ← getLCtx
  let vars := (collectFVars {} e).fvarIds
  -- Renaming looks at every hypothesis, so only do it for a formula that needs it.
  let rename := vars.any fun id => (lctx.find? id).any (needsName lctx)
  let print : MetaM String := do
    withLCtx (← if rename then withReadableNames lctx else pure (relevantLCtx lctx e)) #[] do
      withOptions (fun o => o.setBool `pp.universes false |>.setBool `pp.explicit (o.getBool `pp.explicit false)) do
        let e ← asRead e (renames := true)
        let names := shortNames (← getEnv) e
        if hasRegrouping e || !names.isEmpty then
          try
            -- "node l r", as the rule has it, and not "l.node r"
            let stx ← withOptions (if names.isEmpty then id else (·.setBool `pp.fieldNotation.generalized false)) (PrettyPrinter.delab e)
            let stx ← showGrouping (← stx.raw.replaceM fun
              | .ident _ _ x _ => return (names.lookup x).map (mkIdent ·)
              | _ => return none)
            return (← PrettyPrinter.ppTerm ⟨stx⟩).pretty
          catch _ => pure ()
        return (← ppExpr e).pretty
  let printOnce : MetaM String := do
    let source ← print
    -- "n + b" is enough for `↑n + b` if Lean reads it as that.
    if !source.contains '↑' then return source
    let plain := source.replace "↑" ""
    return if ← readsAs plain e (some (← inferType e)) then plain else source
  let isOnPaper := distill.onPaper.get (← getOptions)
  if rename then printOnce else cachedString (if isOnPaper then "print on paper" else "print") e printOnce

/-- Whether `e` is only arithmetic with natural numbers, such as `1 + 1 = 2`. That is what Lean takes
numerals for if nobody says otherwise, so there is no need to try. -/
private def isAboutNat (e : Expr) : MetaM Bool := do
  let env ← getEnv
  let isArithmetic (c : Name) : Bool := [``Nat, ``Eq, ``Ne, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``Dvd.dvd, ``HAdd.hAdd,
    ``HMul.hMul, ``HSub.hSub, ``HDiv.hDiv, ``HMod.hMod, ``HPow.hPow, ``OfNat.ofNat, ``And, ``Not].contains c || Meta.isInstanceCore env c
  return e.getUsedConstants.all isArithmetic && e.getUsedConstants.contains ``Nat &&
    (← (collectFVars {} e).fvarIds.allM fun x => return (← x.getType).isConstOf ``Nat)

/-- Ways to print more than usual, from the least to the most: types that Lean needs to read the same formula. -/
def moreTypes : List (Options → Options) := [
  (·.setBool `pp.funBinderTypes true),
  (·.setBool `pp.numericTypes true),
  (·.setBool `pp.funBinderTypes true |>.setBool `pp.numericTypes true |>.setBool `pp.coercions.types true)]

/-- Everything that Lean fills in. Lean reads this in only one way, and nobody else wants to. -/
def allArguments (o : Options) : Options :=
  o.setBool `pp.explicit true |>.setBool `pp.numericTypes true |>.setBool `pp.funBinderTypes true

/-- Whether a claim is about numbers that round, which has to say what they are: see `Core/WholeNumbers.lean`. -/
private def needsTypesForReader (e : Expr) : Bool := (rounded? e).isSome

/-- Print the claim of a statement so that it can be read back. In "n = n and 0 = 0", what is said about `n : ℤ`
does not say which 0 is meant, and `1 ^ n = 1` says only what `n` is. So a claim gets as many types as Lean needs to
read it as the same claim. -/
def ppClaim (e : Expr) : MetaM String := cachedString "claim" e <| withOptions (distill.onPaper.set · true) do
  let plain ← ppExprClean e
  if e.isFVar then return plain
  let isMisleading := needsTypesForReader e
  -- Lean asks what is after `||` in `(← p) || (← q)` even if `p` is true. Here only as much as needed is asked.
  unless isMisleading do if ← isAboutNat e <||> readsAs plain e then return plain
  let leftSide := ({} : SubExpr.PosMap Options).insert SubExpr.Pos.root.pushAppFn.pushAppArg
    (({} : Options).setBool `pp.analysis.needsType true)
  let ways := ((·.setBool `pp.funBinderTypes true), leftSide) :: moreTypes.map (·, {})
  for (options, places) in if isMisleading then ways.drop 2 else ways do
    let source ← withOptions options do return (← PrettyPrinter.ppExprWithInfos e (optsPerPos := places)).fmt.pretty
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
  /-- The words of `source`, if the reader sees something shorter in `text`. -/
  sourceText? : Option RichText := none
  deriving Inhabited

/-- Words that mean nothing by themselves. -/
instance : Coe String Phrase := ⟨fun s => { text := if s.isEmpty then #[] else #[.text s], source := s }⟩

/-- The words and formulas of `source`. -/
def Phrase.written (p : Phrase) : RichText := p.sourceText?.getD p.text

instance : Append Phrase where
  append a b :=
    let join (a b : RichText) : RichText := match a.back?, b[0]? with
      | some (TextPart.text s), some (TextPart.text t) => a.pop.push (TextPart.text (s ++ t)) ++ b.extract 1
      | _, _ => a ++ b
    { text := join a.text b.text, source := a.source ++ b.source
      sourceText? := if a.sourceText?.isSome || b.sourceText?.isSome then some (join a.written b.written) else none }

/-- A formula or a variable, which is shown as mathematics. -/
def mathPhrase (s : String) : Phrase :=
  let isName := s.toList.all fun c => isIdRest c || c == '.'
  { text := if s.isEmpty then #[] else #[.math s (if isName then some (escapeLatexIdent s) else none)], source := s }

/-- `compute` for the formula `e`, or what it was before. -/
def cachedPhrase (mode : String) (e : Expr) (compute : MetaM Phrase) : MetaM Phrase := do
  let some key ← formulaKey? mode e | compute
  let (text, source, sourceText?) ← cached (·.phrases) key do
    let p ← compute
    return (p.text, p.source, p.sourceText?)
  return { text, source, sourceText? }

/-- The formula `e`, typeset from the expression and not from what Lean prints. -/
def formulaPhrase (e : Expr) (source? : Option String := none) : MetaM Phrase :=
  cachedPhrase s!"formula {source?}" e do
  let source ← source?.getDM (withOptions (distill.onPaper.set · true) (ppExprClean e))
  if source.isEmpty then return {}
  -- Lean cannot say how some things are written. Then the source is what there is.
  let e ← Core.betaReduce (← instantiateMVars e)
  let latex? ← try some <$> withNamesFor e (exprToLatex e) catch _ => pure none
  return { text := #[.math source latex?], source }

/-- Fill the slots of a sentence: `say "Since {facts}, {claim}." [("facts", …), ("claim", …)]`. -/
def say (sentence : String) (slots : List (String × Phrase) := []) : Phrase :=
  match sentence.splitOn "{" with
  | [] => ""
  | first :: parts => parts.foldl (init := first) fun out part =>
    match part.splitOn "}" with
    | slot :: rest => out ++ (slots.lookup slot).getD "" ++ ("}".intercalate rest : String)
    | [] => out

/-- "a", "a and b", or "a, b, and c". -/
def listPhrases (ps : List Phrase) (word : String := "and") : Phrase :=
  match ps with
  | [] => ""
  | [a] => a
  | [a, b] => a ++ s!" {word} " ++ b
  | a :: more =>
    more.dropLast.foldl (init := a) (fun (out p : Phrase) => out ++ ", " ++ p) ++ s!", {word} " ++
      more.getLast!

/-- The same source, but shown to the reader in better words than Distill can read. -/
def Phrase.shownAs (p shown : Phrase) : Phrase := { p with text := shown.text, sourceText? := some p.written }

/-- One sentence after another. -/
def joinSentences (ps : List Phrase) (between : String := " ") : Phrase :=
  match ps with
  | [] => {}
  | first :: more => more.foldl (init := first) fun (out p : Phrase) =>
    -- A sentence can be there only for Lean.
    let both := out ++ between ++ p
    if p.text.isEmpty then both.shownAs out else if out.text.isEmpty then both.shownAs p else both

/-- The phrase as the start of a sentence. -/
def Phrase.capitalize (p : Phrase) : Phrase :=
  let first (text : RichText) : RichText := match text[0]? with
    | some (TextPart.text s) => text.set! 0 (.text s.capitalize)
    | _ => text
  -- A formula stays as it is.
  let source := if p.written[0]? matches some (TextPart.text _) then p.source.capitalize else p.source
  { p with text := first p.text, source, sourceText? := p.sourceText?.map first }

/-- `text` for the reader, and `source` for what is written. -/
def Phrase.writtenAs (text source : Phrase) : Phrase :=
  { text := text.text, source := source.source, sourceText? := some source.written }

/-- The phrase on one line, for formulas that Lean prints on several. -/
def Phrase.oneLine (p : Phrase) : Phrase :=
  { text := p.text.map go, source := join p.source, sourceText? := p.sourceText?.map (·.map go) }
where
  join (s : String) : String := if !s.contains '\n' then s else
    " ".intercalate ((s.split Char.isWhitespace).toStringList.filter (!·.isEmpty))
  go : TextPart → TextPart
    | .text s => .text s
    | .math s latex? => .math (join s) latex?
    | .code s => .code s
    | .atom info children => .atom info (children.map fun
      | .math s latex? => .math (join s) latex?
      | part => part)

/-- What a sentence says, without its spaces, signs and small words -/
def onlyWordsOf (sentence : String) : List String :=
  let words := (sentence.toLower.split fun (c : Char) => c.isWhitespace || [',', '.', ';', ':', '*'].contains c).toStringList.filter (!·.isEmpty)
  words.filter (!["because", "since", "we", "have", "that", "then", "so", "hence", "therefore", "thus", "the", "a", "an", "of", "and"].contains ·)

@[inherit_doc onlyWordsOf] def onlyWords (sentence : String) : String := String.join (onlyWordsOf sentence)

end Distill.Core
