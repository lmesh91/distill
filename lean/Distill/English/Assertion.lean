import Distill.English.Nodes
import Distill.English.Unread
import Distill.Core.WholeNumbers
import Distill.Core.Around
import Distill.Core.Operations
import Distill.Core.SomeNumber
import Distill.Core.Document

/-!
# What a sentence claims has to be a claim

Everything that a sentence says goes through here once, before it is an expression that later checks compare with something. A mistake here
is a mistake that they cannot see. So this does not let Lean decide what only the author knows:

- **It is a proposition.** `K` is a type, and as an assumption or as a law it would be another object that nobody has mentioned.
- **Its numerals are among numbers that somebody has named.** Lean takes `2 + 2 ≠ 2` for natural numbers if nothing says otherwise. After
  "Let R be a ring", a reader takes it for elements of `R`. If `R` has these elements, then they are meant. If not, the author has to say
  what is.
-/

namespace Distill.English

open Lean Meta Elab Distill.Core

/-- `[P]`: `P`, which a sentence claims -/
syntax (name := assertionTerm) "distill_assertionTerm% " term : term

/-- `P`, as what the sentence `place` claims -/
def asserted (place : Syntax) (P : Term) : Term :=
  ⟨Syntax.node (match place.getRange? (canonicalOnly := true) with
    | some r => .synthetic r.start r.stop
    | none => .none) ``assertionTerm #[P]⟩

/-- Left where a claim has been read, with what was known there. Its parts can be read before the sentence around them, and then they do not
know that they are in "if n ≥ 1, then …". -/
structure ClaimRead where
  claim : Expr
  lctx : LocalContext
  deriving TypeName

private def has (cls : Name) (K : Expr) : MetaM Bool := do
  try return (← trySynthInstance (← mkAppM cls #[K])) matches .some _ catch _ => return false

/-- The sets in context that a numeral could be about: `R` after "Let R be a ring", or inside "for every ring R". -/
private def carriers : MetaM (Array Expr) := do
  let mut found := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let type ← instantiateMVars d.type
    unless type.isSort && !type.isProp do continue
    -- Only what somebody has said something about
    unless (← getLocalInstances).any fun i => i.fvar.fvarId! != d.fvarId do continue
    if ← symbolClasses.anyM (has ·.1 d.toExpr) then found := found.push d.toExpr
  return found

/-- Kinds of objects that the author has defined and that have numerals, such as the natural numbers of a first chapter. It does not matter
how they have them: by an instance for 0, for every `n`, or because they are a ring. -/
private def ownNumbers : MetaM (Array Expr) := do
  let env ← getEnv
  let isKind (info : ConstantVal) : Bool := info.type.isSort && !info.type.isProp && !info.name.isInternalDetail
  let mut kinds := (declaredHere env).filterMap (saidBy? env) |>.filter isKind
  for name in env.header.moduleNames, data in env.header.moduleData do
    if name.getRoot == env.mainModule.getRoot && !(data.constNames[0]?.any (isOfLibrary env)) then
      kinds := kinds ++ (data.constants.map (·.toConstantVal)).filter isKind
  kinds.filterMapM fun info => do
    let K := mkConst info.name (← info.levelParams.mapM fun _ => mkFreshLevelMVar)
    -- Another name for the natural numbers is no kind of its own.
    unless (← whnfR K) == K do return none
    let hasNumeral ← [0, 1, 2].anyM fun n => do
      try return (← trySynthInstance (← mkAppM ``OfNat #[K, mkRawNatLit n])) matches .some _ catch _ => return false
    return if hasNumeral then some K else none

/-- Something that a numeral could be about, where the numeral is. -/
private structure Candidate where
  /-- How the author writes it. -/
  name : String
  /-- A set that is known outside of the claim, or a kind of objects. Otherwise it is found by its name, if it has one. -/
  outside? : Option Expr
  name? : Option Name
  /-- Whether the numeral is an element of it. -/
  hasIt : Bool
  deriving Inhabited

/-- A numeral for which Lean would choose a kind of number by itself -/
private structure Undecided where
  place : Syntax
  candidates : Array Candidate
  deriving Inhabited

private partial def literalsIn (stx : Syntax) : Array Syntax :=
  if stx.isOfKind numLitKind || stx.isOfKind scientificLitKind then #[stx] else stx.getArgs.flatMap literalsIn

/-- In `a ^ 2`, it is no question what the exponent is. -/
private partial def exponentsIn (stx : Syntax) : Array Syntax :=
  (if stx.isOfKind `«term_^_» then literalsIn stx[2] else #[]) ++ stx.getArgs.flatMap exponentsIn

/-- The numerals in `stx` for which Lean would choose a kind of number by itself. Nothing if it cannot be told.

This does not look at what has been elaborated, since then it has been chosen: "if P, then Q" and "either P or Q" have to be finished before
the sentence around them. So the claim is read once with `SomeNumber` in the place of every such choice. Whatever has that type then was
not determined by anything that the author wrote.

What a numeral could be about is decided where it is. In "for every ring R, 1 + 1 ≠ 0", there is no `R` around the sentence. -/
private def undecidedIn (stx : Syntax) (type? : Option Expr) (own : Array Expr) : TermElabM (Option (Array Undecided)) := do
  let exponents := (exponentsIn stx).filterMap (·.getRange?)
  let literals := (literalsIn stx).filter fun s => s.getRange?.any (!exponents.contains ·)
  if literals.isEmpty then return some #[]
  let outside ← getLCtx
  let saved ← saveState
  try withSomeNumber do
    Core.resetMessageLog
    discard getResetInfoTrees
    withEnableInfoTree true <| Elab.withSaveInfoContext <| Term.withoutErrToSorry do
      discard <| Term.elabTermEnsuringType stx type?
      Term.synthesizeSyntheticMVarsNoPostponing
    if (← Core.getMessageLog).hasErrors then return none
    let state := (← getInfoState).substituteLazy.get
    let mut found : Array Undecided := #[]
    for tree in state.trees do
      let infos ← tree.foldInfoM (init := #[]) fun _ info found => pure (found.push info)
      for info in infos do
        let .ofTermInfo info := info | continue
        let some place := literals.find? (·.getRange? == info.stx.getRange?) | continue
        let candidatesHere : TermElabM (Option (Array Candidate)) := withLCtx info.lctx #[] do
            unless (← instantiateMVars (← inferType info.expr)).isConstOf ``SomeNumber do return none
            let given ← info.lctx.decls.toArray.filterMap id |>.filterMapM fun d => do
              return (← isClass? (← instantiateMVars d.type)).map fun cls => ({ className := cls, fvar := d.toExpr } : LocalInstance)
            withTheReader Meta.Context ({ · with localInstances := given }) do
              some <$> ((← carriers) ++ own).mapM fun K => do
                let hasIt ← match place.isNatLit? with
                  | some n => pure ((← trySynthInstance (← mkAppM ``OfNat #[K, mkRawNatLit n])) matches .some _)
                  | none => pure false
                let name? ← K.fvarId?.mapM (·.getUserName)
                return { name := toString (← ppExpr K), hasIt, name? := name?.filter (!·.hasMacroScopes)
                         outside? := if K.fvarId?.all outside.contains then some K else none : Candidate }
        let candidates? ← candidatesHere
        let some candidates := candidates? | continue
        -- The same place can be read several times.
        found := match found.findIdx? (·.place.getRange? == place.getRange?) with
          | some i => found.modify i fun u => { u with candidates := u.candidates ++ candidates.filter fun c => !u.candidates.any (·.name == c.name) }
          | none => found.push { place, candidates }
    return some found
  catch _ => return none
  finally saved.restore

private def ask (place : Syntax) (names : Array String) (reason : String := "") : TermElabM α := do
  let number := (place.reprint.getD "").trimAscii.toString
  let about := if names.isEmpty then "" else s!" It could be about {" or ".intercalate (names.toList.map fun K => s!"'{K}'")}{reason}."
  let how := if place.isNatLit?.isSome then s!"If it is a natural number, write '({number} : Nat)'" else "Say what kind of number it is"
  throwErrorAt place "this does not say which number '{number}' is.{about} {how}"

/-- For definitions: nobody reads "2 + 2 ≠ 2" as a law about natural numbers, if the definition is about something else. -/
register_option distill.sayNumbers : Bool := { defValue := false, descr := "every numeral in a claim has to be among numbers that somebody has named" }

/-- What `claim` uses of a set in context that has no such thing: `K`, "-" and "a unary operation" for "a + (-a) = 0", if nothing says what
`-a` is. The claim is read once more as if every set had everything. What is needed then is what is missing. -/
private def lacking (claim : Syntax) : TermElabM (Array (Expr × String × String)) := do
  let sets ← (← getLCtx).decls.toArray.filterMap id |>.filterMapM fun d => do
    let type ← instantiateMVars d.type
    return if !d.isImplementationDetail && type.isSort && !type.isProp then some d.toExpr else none
  let sets := sets ++ (← ownNumbers)
  let numbers := ((literalsIn claim).filterMap (·.isNatLit?)).toList.eraseDups.filter (· > 1)
  let mut absent : Array (Expr × Expr × String × String) := #[]
  for K in sets do
    for (cls, symbol, kind) in symbolClasses do
      -- What can also be a proposition, such as the `A` of `f : A → B`, has no such thing.
      let some type ← (try some <$> mkAppM cls #[K] catch _ => pure none) | continue
      unless ← has cls K do absent := absent.push (K, type, symbol, kind)
    for n in numbers do
      let some cls ← (try some <$> mkAppM ``OfNat #[K, mkRawNatLit n] catch _ => pure none) | continue
      unless (← trySynthInstance cls) matches .some _ do absent := absent.push (K, cls, toString n, "an element")
  let missing := absent
  let rec go (left : List (Expr × Expr × String × String)) (given : Array Expr) : TermElabM (Array (Expr × String × String)) := match left with
    | [] => do
      let e ← Term.withoutErrToSorry <| Term.elabTermEnsuringType claim (mkSort .zero)
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      return (missing.zip given).filterMap fun ((K, _, said), x) => if e.containsFVar x.fvarId! then some (K, said) else none
    | (_, cls, _) :: left => withLocalDecl `inst .instImplicit cls fun x => go left (given.push x)
  if missing.isEmpty then return #[]
  let saved ← saveState
  try withEnableInfoTree false (go missing.toList #[]) catch _ => return #[] finally saved.restore

/-- `stx` with the kind of number that a reader takes each numeral for, where Lean would choose, and these numerals. With `always`, there has
to be one that a reader takes it for. Without, Lean's choice is as good as any if there is nothing else that the numeral could be about.
`type?` is the type of `stx`, if it is known. -/
private def withNumbers (stx : Syntax) (type? : Option Expr) (always : Bool) : TermElabM (Syntax × Array Undecided) := do
  let literals := literalsIn stx
  if literals.isEmpty then return (stx, #[])
  let sets ← carriers
  let own ← ownNumbers
  -- A set can be introduced in the sentence itself.
  let introduces := stx.find? (·.isOfKind ``Parser.Term.instBinder)
  if sets.isEmpty && own.isEmpty && introduces.isNone && !always then return (stx, #[])
  let some undecided ← undecidedIn stx type? own
    -- If Lean cannot read it at all, it says why. Otherwise Lean may choose well, but nobody can tell.
    | if ← isReadable then ask literals[0]! (← (sets ++ own).mapM fun K => return toString (← ppExpr K)) else return (stx, #[])
  let mut types : Array (Syntax.Range × Term) := #[]
  let isAround (n : Name) : TermElabM Bool := do
    (← getLCtx).decls.toArray.filterMap id |>.anyM fun d => return !d.isImplementationDetail && ((← instantiateMVars d.type).find? (·.isConstOf n)).isSome
  for { place, candidates } in undecided do
    -- A kind of numbers that the author has defined somewhere is meant if this is about it. "1 + 1 = 0" by itself can be, too.
    if let #[K] := candidates.filter (·.hasIt) then if let some kind := K.outside?.bind (·.constName?) then
      let others ← [``Nat, ``Int, ``Rat].anyM isAround
      if !(← isAround kind) then
        if others then continue
        -- It can be about these numbers, and the author has to know that it is.
        pushInfoLeaf (.ofCustomInfo { stx := place, value := Dynamic.mk CitationWarning.mk })
        logWarningAt place m!"Nothing says which numbers these are, so this is about {K.name}. For natural numbers, write '({(place.reprint.getD "").trimAscii} : ℕ)'"
      else if others then ask place #[K.name, "ℕ"]
    match candidates.filter (·.hasIt) with
    | #[K] =>
      let some r := place.getRange? | ask place #[K.name]
      -- What was made while the claim was read on trial is gone.
      match K.outside?, K.name? with
      | some K, _ => types := types.push (r, ← Term.exprToSyntax K)
      | none, some name => types := types.push (r, mkIdent name)
      | none, none => ask place #[K.name]
    | #[] =>
      -- In "if 1 + 1 ≠ 0, then P for every ring R", a reader takes the numerals for elements of `R`, and `R` is not there yet.
      if candidates.isEmpty && !always && !introduces.isSome then continue
      ask place (candidates.map (·.name)) <| match candidates, place.isNatLit? with
        | #[_], some n => s!", which has no element that is called {n}" | _, _ => ""
    | several => ask place (several.map (·.name))
  let chosen := types
  let claim ← stx.replaceM fun s => do
    unless s.isOfKind numLitKind do return none
    let some r := s.getRange? | return none
    let some (_, type) := chosen.find? (·.1 == r) | return none
    return some (← `(($(⟨s⟩) : $type))).raw
  return (claim, undecided.filter fun u => chosen.any fun (r, _) => u.place.getRange? == some r)
where isReadable : TermElabM Bool := do
  let saved ← saveState
  try withEnableInfoTree false do
    Core.resetMessageLog
    discard <| Term.withoutErrToSorry <| Term.elabTermEnsuringType stx type?
    Term.synthesizeSyntheticMVarsNoPostponing
    return !(← Core.getMessageLog).hasErrors
  catch _ => return false
  finally saved.restore

/-! ## Numbers that nobody has named -/

/-- Objects of a statement that are natural numbers only because Lean had to take something. -/
structure Unsaid where
  /-- They are used without being introduced. -/
  free : Array Name := #[]
  /-- "for every n, …" and "there is an n …" -/
  bound : Array (Name × Bool) := #[]
  /-- Sets and functions of such numbers. -/
  about : Array Name := #[]
  /-- These are numbers of a kind that is said. -/
  said : Array Name := #[]
  deriving Inhabited

def kindsOfNumbers : List Name := [``Nat, ``Int, ``Rat]

def Unsaid.isEmpty (u : Unsaid) : Bool := u.free.isEmpty && u.bound.isEmpty && u.about.isEmpty

/-- Whether something in `type` is a number of a kind that Lean could have chosen, or is about them. -/
def hasGuessable (type : Expr) : Bool :=
  (type.find? fun | .forallE _ t _ _ | .lam _ t _ _ => mentionsGuessed t | _ => false).isSome

def hasSomeNumber (e : Expr) : Bool := (e.find? (·.isConstOf ``SomeNumber)).isSome

/-- With the objects that `e` introduces, where `SomeNumber` stands for each choice that Lean made -/
def Unsaid.inside (found : Unsaid) (e : Expr) (isExists := false) : Unsaid := match e with
  | .forallE x t b _ | .lam x t b _ =>
    let isNew := !x.hasMacroScopes && !found.bound.any (·.1 == x)
    let found := if isNew && t.isConstOf ``SomeNumber then { found with bound := found.bound.push (x, isExists) }
      else if isNew && !t.isSort && hasSomeNumber t && !(t.find? (·.isAppOf ``OfNat.ofNat)).isSome then
        { found with about := found.about.push x } else found
    let found := if kindsOfNumbers.any t.isConstOf then { found with said := found.said.push x.eraseMacroScopes } else found
    (found.inside t).inside b
  | .app f a => (found.inside f).inside a (f.isAppOf ``Exists)
  | .mdata _ e | .proj _ _ e => found.inside e
  | _ => found

def kindsOfNumbersIn (e : Expr) : List Name :=
  (guessedNumbers.map (·.1) ++ [``Rat]).filter fun n => (e.find? (·.isConstOf n)).isSome

/-- "If n < 1, then if n is an integer, then n = 0": Lean has chosen natural numbers for `n` before it comes to what `n` is, and natural numbers are
integers, too. Then the author has said what it is, and Lean has read something else. -/
partial def checkKindSaidLater (stx : Syntax) (guessed : Array Name) : TermElabM Bool := do
  let isGuessed (x : Syntax) := x.isIdent && guessed.contains x.getId.eraseMacroScopes
  let rec found? (s : Syntax) : Option Syntax :=
    let objects := if s.isOfKind `Distill.English.ofKindTerm then s.getArgs.extract 2 s.getNumArgs
      else if s.isOfKind `Distill.English.ifNewTerm then s[0].getArgs else #[]
    objects.find? isGuessed <|> s.getArgs.findSome? found?
  let some x := found? stx | return false
  logErrorAt x m!"something is said about '{x.getId.eraseMacroScopes}' before it is said what it is. Say that first, as in \"Let {x.getId.eraseMacroScopes} be an integer.\""
  return true

/-- "Then for all k, k ≥ 0" is true for natural numbers, and the author may mean integers. A statement asks about all of its lines
(`askForNumbers`), and a proof about each of its sentences, whatever they are for: everything that a sentence claims goes through here. `e` is
what Lean made of `claim`. -/
def askInProof (claim : Syntax) (type? : Option Expr) (e : Expr) : TermElabM Unit := do
  unless (← getAround).isInProof do return
  -- Where Lean has not chosen yet, it may still do so.
  let e ← instantiateMVars e
  unless type?.isNone || hasGuessable e || (e.find? fun | .forallE _ (.mvar _) _ _ | .lam _ (.mvar _) _ _ => true | _ => false).isSome do return
  let saved ← saveState
  let (unsaid, isGuessed) : Unsaid × Bool ← try withEnableInfoTree false <| withSomeNumber <| Term.withoutErrToSorry do
      let e ← Term.elabTermEnsuringType claim type?
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      return (({} : Unsaid).inside e, type?.isNone && hasSomeNumber (← instantiateMVars (← inferType e)))
    catch _ => pure ({}, false)
    finally saved.restore
  if ← checkKindSaidLater claim (unsaid.free ++ unsaid.bound.map (·.1)) then return
  let taken (e : Expr) := (guessedNumbers.find? fun (n, _) => (e.find? (·.isConstOf n)).isSome).elim "natural numbers" (·.2)
  let some (x, isExists) := unsaid.bound[0]? | do
    -- "Let m = 3": what comes after it is about this kind of number, too.
    -- Among natural numbers, a 3 is one of them.
    let type ← instantiateMVars (← inferType e)
    let own := (← ownNumbers).toList.filterMap (·.constName?)
    let kindsIn (e : Expr) : List Name := kindsOfNumbersIn e ++ own.filter fun n => (e.find? (·.isConstOf n)).isSome
    let around ← (← getLCtx).decls.toList.filterMapM fun d? => d?.filter (!·.isImplementationDetail) |>.mapM fun d => return kindsIn (← instantiateMVars d.type)
    -- What is to be shown is around, too.
    let around := (around.flatten ++ (← getAround).kindsInGoal.toList).eraseDups
    let kinds := if type.isMVar then [``Nat] else kindsIn type
    if isGuessed && (around.isEmpty || around != kinds) then
      pushInfoLeaf (.ofCustomInfo { stx := claim, value := Dynamic.mk CitationWarning.mk })
      logWarningAt claim m!"Nothing says what kind of number this is, so Distill takes {taken type}. Say it, as in '(3 : ℕ)' or '(3 : ℤ)'"
    return
  let taken := (guessedNumbers.find? fun (n, _) => (e.find? fun e =>
    e.isBinding && e.bindingName!.eraseMacroScopes == x && (e.bindingDomain!.find? (·.isConstOf n)).isSome).isSome).elim "natural numbers" (·.2)
  let place := (claim.find? fun | .ident _ _ y _ => y.eraseMacroScopes == x | _ => false).getD claim
  pushInfoLeaf (.ofCustomInfo { stx := place, value := Dynamic.mk CitationWarning.mk })
  logWarningAt place m!"Nothing says what kind of number {x} is, so Distill takes {taken}. Say it, as in \"{if isExists then "there is an integer" else "for every integer"} {x}\""

/-- Whether Lean is still looking for an operation on a set that has none. -/
private def looksForOperation : TermElabM Bool := do
  (← getThe Term.State).pendingMVars.anyM fun m => do
    let type ← instantiateMVars (← m.getType)
    let some K := type.getAppArgs[0]? | return false
    let env ← getEnv
    return type.isApp && (← inferType K).isSort && (K.isFVar || K.constName?.any fun c => !isOfLibrary env c)

private def placeOf (m : Message) : TermElabM Syntax := do
  let map ← getFileMap
  let start := map.ofPosition m.pos
  return .atom (.synthetic start (m.endPos.elim start map.ofPosition) (canonical := true)) ""

/-- Set to read a formula again that turned out to be about fractions: `2 ^ n` in `x = 2 ^ n`, where the 2 does not say it. -/
register_option distill.numeralsAreFractions : Bool := { defValue := false, descr := "a power of a numeral is a fraction" }

private partial def subtermsWhere (e : Expr) (p : Expr → Bool) (found : Array Expr := #[]) : Array Expr :=
  let found := if p e then found.push e else found
  match e with
  | .app f a => subtermsWhere a p (subtermsWhere f p found)
  | .mdata _ e | .proj _ _ e => subtermsWhere e p found
  | .lam _ t b _ | .forallE _ t b _ => subtermsWhere b p (subtermsWhere t p found)
  | _ => found

/-- The 2 in `x = 2 ^ n` is a fraction if `x` is, and only all of the formula says so. If it is, `2 ^ n` is the power that fractions have, also for a negative
`n`. So the formula is read again. -/
private def knowingFractions (read : TermElabM Expr) : TermElabM Expr := do
  let start ← saveState
  let e ← read
  if distill.numeralsAreFractions.get (← getOptions) || ((← instantiateMVars e).find? (·.isAppOf ``Int.toNat)).isNone then return e
  let isAboutFractions ← Term.withoutModifyingElabMetaStateWithInfo do
    try Term.synthesizeSyntheticMVarsNoPostponing catch _ => return false
    let powers := subtermsWhere (← instantiateMVars e) fun e =>
      e.isAppOfArity ``HPow.hPow 6 && e.appArg!.isAppOfArity ``Int.toNat 1 && !(e.getArg! 0).hasExprMVar && !e.hasLooseBVars
    powers.anyM fun e => return (← wholeExponent? e).isNone
  if !isAboutFractions then return e
  start.restore
  withOptions (distill.numeralsAreFractions.set · true) read

/-- Whether nobody reads `word` as a product of letters: it is a word of mathematics, or starts or ends with one that this file has defined. -/
def isWordInMathematics (word : String) (letters : Array String) (isApplied : Bool := false) : TermElabM Bool := do
  if isApplied && functionsOfTwoLetters.any (word.endsWith ·) then return true
  if wordsOfMathematics.any fun w => (word.splitOn w).length > 1 then return true
  let env ← getEnv
  for i in [0:letters.size] do
    for j in [i + 2:letters.size + 1] do
      let part := letters.extract i j
      let found ← resolveGlobalName (.mkSimple (String.join part.toList))
      if found.any fun (c, _) => !isOfLibrary env c then return true
  return false

/-- A factor in a product that is only written side by side: a base with its exponents, `#[y, n, 2]` for "y^n^2". -/
private abbrev Factor := Array Term

private def Factor.write (f : Factor) : TermElabM Term := do
  let some last := f.back? | throwError "there is nothing to multiply"
  return f.pop.foldr (init := last) fun base power => ⟨powerOnPaper (.fromRef base) base (mkAtom "^") power⟩

/-- "2 x^2", "x^2 y^2 n", "2^(n+1) x^n" and "a b", where the letters are numbers: products, and no function `n` of `y`. On paper, an exponent belongs to the base
right before it. Lean's parser takes what stands side by side first, so it has `(2 x)^2` and `x^(2 y)^(2 n)`. The text is the same, so the factors are in both in the
same order, and only what belongs together is another thing. -/
partial def withProducts (stx : Syntax) : TermElabM Syntax := do
  let .node info kind args := stx | return stx
  if let some factors ← factors? stx then
    if factors.size > 1 then return (← times factors)
  -- On paper, "1/2 x" is both.
  if [`«term_/_», `«term_%_»].contains kind then if let some factors ← factors? stx[2] then if factors.size > 1 then
    throwErrorAt stx[2] "it is not clear how far this goes after '{stx[1].getAtomVal}'. Put parentheses around it, or write '*'"
  return .node info kind (← args.mapM withProducts)
where
  times (factors : Array Factor) : TermElabM Term := do
    let written ← factors.mapM Factor.write
    let some first := written[0]? | throwError "there is nothing to multiply"
    (written.extract 1).foldlM (init := first) fun p f => `($p * $f)
  /-- The factors of a power or of numbers side by side, in their order, each with its own exponents -/
  factors? (s : Syntax) : TermElabM (Option (Array Factor)) := do
    if s.isOfKind `«term_^_» || s.isOfKind `Distill.English.paperPower then
      let base ← factorsOf s[0]
      let (isNegative, power) := if s[2].isOfKind `«term-_» then (true, s[2][1]) else (false, s[2])
      let power ← factorsOf power
      let (some b, some p) := (base.back?, power[0]?) | return none
      let p ← if isNegative then pure #[← `(-$(← Factor.write p))] else pure p
      return some (base.pop.push (b ++ p) ++ power.extract 1)
    -- `n(k + 1)` and `(n + 1)(k + 1)`: in `2^n(k + 1)`, Lean sees all of it as the exponent.
    let apart (first second : Syntax) : TermElabM (Option (Array Factor)) := do
      unless ← isNumber first do return none
      let inParens (t : Syntax) : TermElabM Factor := return #[← `(($(⟨← withProducts t⟩)))]
      return some #[← if first.isIdent then pure #[⟨first⟩] else inParens first, ← inParens second]
    if s.isOfKind `Distill.English.fnAppNoSpace then if let #[arg] := s[2].getSepArgs then
      -- `f_2(3)` can be meant as the function `f_2`, and who reads the application asks.
      let lctx ← getLCtx
      let last? := (lettersOf s[0].getId.eraseMacroScopes.toString).bind (·.back?)
      if (last?.bind indexOf?).any (·.2.isNat) && (last?.bind fun x => lctx.findFromUserName? (.mkSimple x)).isNone then return none
      return ← apart s[0] arg
    if s.isOfKind `Distill.English.juxtaposed then if let #[arg] := s[4].getSepArgs then return ← apart s[1] arg
    let `($f:term $args:term*) := s | return none
    unless args.size > 0 && (← isNumber f) do return none
    -- In "a R b", `R` is a relation, and nobody multiplies by one.
    if ← args.anyM (isFunction ·) then return none
    return some (← (#[f] ++ args).flatMapM fun a => factorsOf a)
  factorsOf (s : Syntax) : TermElabM (Array Factor) := do
    if let some factors ← factors? s then return factors
    return #[#[⟨← withProducts s⟩]]
  isFunction (a : Syntax) : TermElabM Bool := do
    unless a.isIdent do return false
    let some d := (← getLCtx).findFromUserName? a.getId | return false
    return (← whnfR (← instantiateMVars d.type)).isForall
  isNumber (s : Syntax) : TermElabM Bool := do
    if s.isNatLit?.isSome then return true
    -- `(n + 1)`
    if s.isOfKind ``Lean.Parser.Term.paren then return ← isNumber s[1]
    if [`«term_+_», `«term_-_», `«term_*_», `«term_/_»].any s.isOfKind then return (← isNumber s[0]) && (← isNumber s[2])
    if [`«term_^_», `Distill.English.paperPower].any s.isOfKind then return ← isNumber s[0]
    if [`«term-_», `Distill.English.numeralTimes].any s.isOfKind then return ← isNumber s[1]
    if s.isOfKind ``Lean.Parser.Term.app then return (← isNumber s[0]) && (← s[1].getArgs.allM (isNumber ·))
    if s.isOfKind `Distill.English.fnAppNoSpace then return s[2].getSepArgs.size == 1 && (← isNumber s[0]) && (← isNumber s[2][0])
    if s.isOfKind `Distill.English.juxtaposed then return s[4].getSepArgs.size == 1 && (← isNumber s[1]) && (← isNumber s[4][0])
    unless s.isIdent do return false
    let some d := (← getLCtx).findFromUserName? s.getId | do
      -- `nk` in "2^nk(m + 1)", if nothing has that name
      let .str .anonymous word := s.getId.eraseMacroScopes | return false
      let some letters := lettersOf word | return false
      -- `s_n` is a value of the sequence `s`.
      let isValue (x : String) : TermElabM Bool := do
        let some (base, _) := indexOf? x | return false
        let some d := (← getLCtx).findFromUserName? (.mkSimple base) | return false
        let .forallE _ _ value info ← whnfR (← instantiateMVars d.type) | return false
        return info.isExplicit && !value.hasLooseBVars && [``Nat, ``Int, ``Rat].any (← whnfR value).isConstOf
      if let #[x] := letters then return ← isValue x
      if (← Term.resolveId? s (withInfo := false)).isSome || (← isWordInMathematics word letters (isApplied := true)) then return false
      for x in letters, next in letters.toList.tail.map some ++ [none] do
        unless ← isNumber (mkIdentFrom s (.mkSimple x)) do return false
        -- In `a_2n`, it is not clear how far the index goes: see `factorsOf?`.
        if let (some (_, index), some next) := (indexOf? x, next) then
          if index.isNat && ((← getLCtx).findFromUserName? (.mkSimple x)).isNone && !(← isValue next) then return false
      return true
    let type ← whnfR (← instantiateMVars d.type)
    return [``Nat, ``Int, ``Rat].any type.isConstOf

@[term_elab assertionTerm] def elabAssertion : Term.TermElab := fun stx _ => do
  let (claim, chosen) ← withNumbers (← withProducts stx[0]) (mkSort .zero) (distill.sayNumbers.get (← getOptions))
  let checkOperations : TermElabM Unit := do
    let missing ← lacking claim
    let some (K, _) := missing[0]? | return
    let symbols := (missing.filter (·.1 == K)).map (·.2)
    -- Then it may be that the numerals are not about this set after all.
    if let some u := chosen[0]? then if !distill.sayNumbers.get (← getOptions) then
      ask u.place #[toString (← ppExpr K)] s!", which has no {" and no ".intercalate (symbols.toList.map fun (s, _) => s!"'{s}'")}"
    let hint := if distill.sayNumbers.get (← getOptions) then
      s!". Say in the first sentence of the definition that it is a set with {" and ".intercalate (symbols.toList.map fun (s, kind) => s!"{kind} {s}")}" else ""
    throwErrorAt stx "'{K}' has no {" and no ".intercalate (symbols.toList.map fun (s, _) => s!"'{s}'")} here{hint}"
  let read : TermElabM Expr := do
    let messages ← Core.getMessageLog
    Core.resetMessageLog
    let e ← Term.elabTermEnsuringType claim (mkSort .zero)
    Term.synthesizeSyntheticMVars (postpone := .yes)
    -- Lean says some things without stopping, such as a missing instance.
    let new ← Core.getMessageLog
    Core.setMessageLog (messages ++ new)
    if let some m := new.toList.find? (·.severity == .error) then throw (.error (← placeOf m) m.data)
    if ← looksForOperation then checkOperations
    return e
  let saved ← saveState
  let e ← try knowingFractions read catch error =>
    if (isAutoBoundImplicitLocalException? error).isSome then throw error
    saved.restore
    checkOperations
    if let some x := ((← error.toMessageData.toString).dropPrefix? "Unknown identifier `").bind (·.dropSuffix? "`") then
      throwErrorAt error.getRef (← saysNothingOf x.toName error.getRef)
    -- Lean takes a letter that nobody has introduced for something that comes before everything else. So it cannot be in a set from above.
    -- That is what is wrong only if Lean does not know what something is: an unknown word is a mistake of its own.
    let isAboutUnknown := ((← error.toMessageData.toString).splitOn "?m").length > 1
    for d in ← getLCtx do
      if isAboutUnknown && !d.isImplementationDetail && (← instantiateMVars d.type).getAppFn.isMVar then
        if let some place := claim.find? fun | .ident _ _ x _ => x.eraseMacroScopes == d.userName.eraseMacroScopes | _ => false then
          throwErrorAt place (← saysNothingOf d.userName.eraseMacroScopes place)
    -- Something that is no claim makes sense by itself.
    let what? ← observing? <| Term.withoutErrToSorry <| Term.withoutModifyingElabMetaStateWithInfo do
      let e ← Term.elabTerm stx[0] none
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      let type ← whnf (← inferType e)
      if type.isProp || e.hasSorry then throwError "it is something else"
      return if type.isSort then "a set or a kind of object" else "an object"
    let some what := what? | throw error
    throwErrorAt stx "this is {what}, and a sentence has to say something about it here"
  askInProof claim (some (mkSort .zero)) e
  if let some r := stx.getRange? then
    let place := Syntax.atom (.synthetic r.start r.stop (canonical := true)) ""
    pushInfoLeaf (.ofCustomInfo { stx := place, value := Dynamic.mk ({ claim := e, lctx := ← getLCtx } : ClaimRead) })
  return e

/-- `[v]`: `v`, which a sentence gives a name to -/
syntax (name := valueTerm) "distill_valueTerm% " term : term

/-- In "Let x = 1 + 1", there is no claim, and the question which numbers these are is the same. -/
@[term_elab valueTerm] def elabValue : Term.TermElab := fun stx type? => do
  let (value, _) ← withNumbers (← withProducts stx[0]) type? false
  let e ← knowingFractions (Term.elabTerm value type?)
  askInProof value type? e
  return e

/-- `v`, as a value that a sentence gives -/
def valued (v : Term) : Term := ⟨mkNode ``valueTerm #[v]⟩

end Distill.English
