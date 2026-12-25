import Distill.Core.SomeNumber
import Distill.Core.UsualInstances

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

/-- The classes behind symbols, with the symbol and what a definition calls it -/
def symbolClasses : List (Name × String × String) := [(``Zero, "0", "an element"), (``One, "1", "an element"), (``Add, "+", "a binary operation"),
  (``Mul, "*", "a binary operation"), (``Neg, "-", "a unary operation"), (``Sub, "-", "a binary operation"), (``Div, "/", "a binary operation"),
  (``Inv, "⁻¹", "a unary operation"), (``LE, "≤", "a relation"), (``LT, "<", "a relation"), (``Dvd, "∣", "a relation")]

private def has (cls : Name) (K : Expr) : MetaM Bool := do
  try return (← trySynthInstance (← mkAppM cls #[K])) matches .some _ catch _ => return false

/-- The sets in context that a numeral could be about: `R` after "Let R be a ring". -/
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

/-- Kinds of objects that the author has defined and that have all of these `numbers`, such as the natural numbers of a first chapter -/
private def ownNumbers (numbers : Array Nat) : MetaM (Array Expr) := do
  let env ← getEnv
  let mut found : Array Expr := #[]
  for n in numbers, i in [0:numbers.size] do
    let u ← mkFreshLevelMVar
    let α ← mkFreshExprMVar (mkSort (.succ u))
    let mut these := #[]
    for inst in (← SynthInstance.getInstances (mkApp2 (mkConst ``OfNat [u]) α (mkRawNatLit n))).map (·.val) do
      let some name := inst.getAppFn.constName? | continue
      if isOfLibrary env name then continue
      let .app (.app (.const ``OfNat _) type) _ ← inferType inst | continue
      if type.isConst && !these.contains type then these := these.push type
    found := if i == 0 then these else found.filter these.contains
  return found

private partial def literalsIn (stx : Syntax) : Array Syntax :=
  if stx.isOfKind numLitKind || stx.isOfKind scientificLitKind then #[stx] else stx.getArgs.flatMap literalsIn

/-- In `a ^ 2`, it is no question what the exponent is. -/
private partial def exponentsIn (stx : Syntax) : Array Syntax :=
  (if stx.isOfKind `«term_^_» then literalsIn stx[2] else #[]) ++ stx.getArgs.flatMap exponentsIn

/-- The numerals in `stx` for which Lean would choose a kind of number by itself, and whether it can be told at all.

This does not look at what has been elaborated, since then it has been chosen: "if P, then Q" and "either P or Q" have to be finished before
the sentence around them. So the claim is read once with `SomeNumber` in the place of every such choice. Whatever has that type then was
not determined by anything that the author wrote. -/
private def undecidedIn (stx : Syntax) : TermElabM (Option (Array Syntax)) := do
  let exponents := (exponentsIn stx).filterMap (·.getRange?)
  let literals := (literalsIn stx).filter fun s => s.getRange?.any (!exponents.contains ·)
  if literals.isEmpty then return some #[]
  let saved ← saveState
  try withSomeNumber do
    Core.resetMessageLog
    discard getResetInfoTrees
    withEnableInfoTree true <| Elab.withSaveInfoContext <| Term.withoutErrToSorry do
      discard <| Term.elabTermEnsuringType stx (mkSort .zero)
      Term.synthesizeSyntheticMVarsNoPostponing
    if (← Core.getMessageLog).hasErrors then return none
    let state := (← getInfoState).substituteLazy.get
    let mut chosen : Std.HashSet String.Pos.Raw := {}
    for tree in state.trees do
      let found ← tree.foldInfoM (init := #[]) fun ctx info found => pure (found.push (ctx, info))
      for (_, info) in found do
        let .ofTermInfo info := info | continue
        unless literals.any (·.getRange? == info.stx.getRange?) do continue
        let isSome ← try withLCtx info.lctx #[] do return (← instantiateMVars (← inferType info.expr)).isConstOf ``SomeNumber
          catch _ => pure false
        if isSome then if let some r := info.stx.getRange? then chosen := chosen.insert r.start
    return some (literals.filter fun s => s.getRange?.any (chosen.contains ·.start))
  catch _ => return none
  finally saved.restore

private def ask (place : Syntax) (sets : Array Expr) (reason : String := "") : TermElabM α := do
  let number := (place.reprint.getD "").trimAscii.toString
  let names := " or ".intercalate (← sets.toList.mapM fun K => return s!"'{← ppExpr K}'")
  let about := if sets.isEmpty then "" else s!" It could be about {names}{reason}."
  throwErrorAt place "this does not say which number '{number}' is.{about} If it is a natural number, write '({number} : Nat)'"

/-- For definitions: nobody reads "2 + 2 ≠ 2" as a law about natural numbers, if the definition is about something else. -/
register_option distill.sayNumbers : Bool := { defValue := false, descr := "every numeral in a claim has to be among numbers that somebody has named" }

/-- What `claim` uses of a set in context that has no such thing: `K`, "-" and "a unary operation" for "a + (-a) = 0", if nothing says what
`-a` is. The claim is read once more as if every set had everything. What is needed then is what is missing. -/
private def lacking (claim : Syntax) : TermElabM (Array (Expr × String × String)) := do
  let sets ← (← getLCtx).decls.toArray.filterMap id |>.filterMapM fun d => do
    let type ← instantiateMVars d.type
    return if !d.isImplementationDetail && type.isSort && !type.isProp then some d.toExpr else none
  let numbers := ((literalsIn claim).filterMap (·.isNatLit?)).toList.eraseDups.filter (· > 1)
  let mut absent : Array (Expr × Expr × String × String) := #[]
  for K in sets do
    for (cls, symbol, kind) in symbolClasses do
      unless ← has cls K do absent := absent.push (K, ← mkAppM cls #[K], symbol, kind)
    for n in numbers do
      let cls ← mkAppM ``OfNat #[K, mkRawNatLit n]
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

/-- `stx` with the kind of number that a reader takes each numeral for, where Lean would choose. With `always`, there has to be one that a
reader takes it for. Without, Lean's choice is as good as any if the sentence is about numbers only. -/
private def withNumbers (stx : Syntax) (always : Bool) : TermElabM Syntax := do
  let literals := literalsIn stx
  if literals.isEmpty then return stx
  let numbers := (literals.filterMap (·.isNatLit?)).toList.eraseDups.toArray
  let sets ← carriers
  let own ← ownNumbers numbers
  if sets.isEmpty && own.isEmpty && !always then return stx
  let some undecided ← undecidedIn stx
    -- Lean may choose well, but nobody can tell.
    | if always || literals.any (·.isNatLit?.isNone) || !(← lacking stx).isEmpty then return stx else ask literals[0]! (sets ++ own)
  if undecided.isEmpty then return stx
  let K ← match sets ++ own with
    | #[K] => pure K
    | several => ask undecided[0]! several
  for l in undecided do
    let some n := l.isNatLit? | ask l #[K]
    unless (← trySynthInstance (← mkAppM ``OfNat #[K, mkRawNatLit n])) matches .some _ do ask l #[K] s!", which has no element that is called {n}"
  let type ← Term.exprToSyntax K
  let places := undecided.filterMap (·.getRange?)
  stx.replaceM fun s => do
    unless s.isOfKind numLitKind && s.getRange?.any places.contains do return none
    return some (← `(($(⟨s⟩) : $type))).raw

/-- Whether Lean is still looking for an operation on a set that has none. -/
private def looksForOperation : TermElabM Bool := do
  (← getThe Term.State).pendingMVars.anyM fun m => do
    let type ← instantiateMVars (← m.getType)
    let some K := type.getAppArgs[0]? | return false
    return type.isApp && K.isFVar && (← inferType K).isSort

private def placeOf (m : Message) : TermElabM Syntax := do
  let map ← getFileMap
  let start := map.ofPosition m.pos
  return .atom (.synthetic start (m.endPos.elim start map.ofPosition) (canonical := true)) ""

@[term_elab assertionTerm] def elabAssertion : Term.TermElab := fun stx _ => do
  let claim ← withNumbers stx[0] (distill.sayNumbers.get (← getOptions))
  let checkOperations : TermElabM Unit := do
    let missing ← lacking claim
    let some (K, _) := missing[0]? | return
    let symbols := (missing.filter (·.1 == K)).map (·.2)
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
  let e ← try read catch error =>
    if (isAutoBoundImplicitLocalException? error).isSome then throw error
    saved.restore
    checkOperations
    if let some x := ((← error.toMessageData.toString).dropPrefix? "Unknown identifier `").bind (·.dropSuffix? "`") then
      throwErrorAt error.getRef "nothing above says what '{x}' is"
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
  return e

end Distill.English
