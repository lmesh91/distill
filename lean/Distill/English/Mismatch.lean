import Distill.Core.Sentences

/-!
# What does not fit together

Lean says of `x ⊆ B`, where `x` is an element, that the application of a function has an argument of another type. Someone who
writes English has written no application, and does not know the types. So this looks for the smallest part of the formula that does
not make sense although both of its sides do, and says what these are.
-/

namespace Distill.English

open Lean Meta Elab Term Distill.Core

/-- What kind of object `e` is, in words. -/
def kindOf (e : Expr) : MetaM (Option Phrase) := do
  let type ← instantiateMVars (← inferType e)
  if type.isProp then return some (say "a statement" [])
  if type.isForall then return some (say "a function" [])
  -- Nobody has said what the elements are, so `α` is a name that only Lean has.
  let isUnsaid (e : Expr) : MetaM Bool := do
    let some x := e.fvarId? | return false
    return (← x.getUserName).eraseMacroScopes == `α
  if ← isUnsaid type then return some (say "an element" [])
  if ← type.getAppArgs.anyM isUnsaid then
    if let some said ← conceptOf? type [.type] then return some (withArticle said.one)
  return (← objectNoun? type).map (withArticle ·.one)

/-- Whether `stx` makes sense by itself. -/
private def meaning? (stx : Syntax) : TermElabM (Option Expr) := do
  let saved ← saveState
  try
    let e ← withoutErrToSorry <| withSynthesize <| elabTerm stx none
    let e ← instantiateMVars e
    return if e.hasExprMVar || e.hasSorry || (← inferType e).hasSorry then none else some e
  catch _ => return none
  finally saved.restore

/-- `A ∪ {x}` for `A ∪ x`, and what somebody means who writes `x ⊆ B` for an element, `A ∈ B` for a subset, or `A - B` for sets. Another sign says
something else, so only signs that are mistaken for each other are here. -/
private def otherWays (l : Term) (sign : String) (r : Term) : TermElabM (Array Term) :=
  match sign with
  | "⊆" => return #[← `($l ∈ $r), ← `({$l:term} ⊆ $r)]
  | "∈" => return #[← `($l ⊆ $r)]
  | "∪" => return #[← `($l ∪ {$r:term}), ← `({$l:term} ∪ $r)]
  | "∩" => return #[← `($l ∩ {$r:term}), ← `({$l:term} ∩ $r)]
  | "\\" => return #[← `($l \ {$r:term})]
  | "-" => return #[← `($l \ $r), ← `($l \ {$r:term})]
  | _ => return #[]

/-- `f` and what it is applied to, in `f x` and `f(x, y)`. -/
private def application? (stx : Syntax) : Option (Syntax × Array Syntax) := do
  if stx.isOfKind ``Lean.Parser.Term.app then return (stx[0], stx[1].getArgs)
  guard (stx.getKind == `Distill.English.fnAppNoSpace)
  return (stx[0], (← stx.getArgs.find? (·.isOfKind nullKind)).getSepArgs)

def shown (s : Syntax) : String := ((s.reprint.getD "").trimAscii).toString

private partial def namesIn : Syntax → Array Name
  | .ident _ _ x _ => #[x.eraseMacroScopes]
  | s => s.getArgs.flatMap namesIn

/-- What is wrong with an application, if its parts make sense: `x(y, z)` for a number `x`, `f(x, y)` for a function of one argument,
and `f(A)` for a function of numbers. -/
private def applicationMismatch? (stx f : Syntax) (args : Array Syntax) : TermElabM (Option MessageData) := do
  let some function ← meaning? f | return none
  -- In "a divides b", `divides` is no object that `a` is given.
  if ← args.anyM fun x => return x.isIdent && (← meaning? x).isNone then return none
  let mut type ← whnf (← instantiateMVars (← inferType function))
  let nonsense := m!"so '{shown stx}' does not make sense"
  unless type.isForall do
    -- "b x" with two numbers is a product, and something else is wrong: see `withProducts`.
    let isNumber (type : Expr) := [``Nat, ``Int, ``Rat].any type.isConstOf
    if isNumber type && stx.isOfKind ``Lean.Parser.Term.app then
      if ← args.allM fun x => do return (← (← meaning? x).mapM fun e => do whnfR (← instantiateMVars (← inferType e))).any isNumber then return none
    let some kind ← kindOf function | return none
    return some m!"'{shown f}' is {kind.source} and not a function, {nonsense}"
  let mut taken := 0
  for arg in args do
    let .forallE _ domain rest i := type | do
      let count := if taken == 1 then "one argument" else s!"{taken} arguments"
      return some m!"'{shown f}' takes {count} and is given {args.size} here, {nonsense}"
    -- What Lean finds out by itself is not counted.
    if !i.isExplicit || rest.hasLooseBVars then return none
    let some given ← meaning? arg | return none
    let fits ← observing? <| withoutErrToSorry <| elabTermEnsuringType arg domain
    if fits.isNone then
      -- "Let f : A → B and let X be a set. Then f(X) ⊆ B": what the elements of `X` are is not said, and the author has meant `A`.
      let givenType ← instantiateMVars (← inferType given)
      let isOpen (t : Expr) : MetaM Bool := do
        let some x := t.fvarId? | return false
        return [`α, `β, `γ, `ι, `τ].contains (← x.getUserName).eraseMacroScopes
      if givenType.isAppOfArity `Distill.Set 1 && domain.isFVar && domain != givenType.appArg! then if ← isOpen givenType.appArg! then
        let sets := (namesIn arg).toList.map (·.toString) |>.eraseDups
        let what := if let [X] := sets then s!"Write 'Let {X} be a subset of {← ppExpr domain}.'" else s!"Write 'subsets of {← ppExpr domain}' where they are introduced"
        return some m!"nothing says that '{shown arg}' is a part of '{← ppExpr domain}', so '{shown stx}' does not make sense. {what}"
      let some kind ← kindOf given | return none
      let some wanted ← withLocalDeclD `x domain fun x => (kindOf x : MetaM _) | return none
      return some m!"'{shown f}' takes {wanted.source} and '{shown arg}' is {kind.source}, {nonsense}"
    taken := taken + 1
    type ← whnf rest
  return none

/-- Which two things in `stx` do not fit together, and where that is. -/
partial def mismatch? (stx : Syntax) : TermElabM (Option (Syntax × MessageData)) := do
  -- In "there are integers a and b such that a^n = b", the formula makes sense only with `a` and `b`.
  let bound? : Option (Ident × Term × Term) := match stx with
    | `(∃ $x:ident : $type, $body) | `(∀ ($x:ident : $type), $body) => some (x, type, body)
    | _ => none
  if let some (x, type, body) := bound? then
    if let some found ← mismatch? type then return some found
    let some kind ← meaning? type | return none
    return ← withLocalDeclD x.getId kind fun _ => mismatch? body
  for part in stx.getArgs do
    if let some found ← mismatch? part then return some found
  if let some (f, args) := application? stx then
    if (← meaning? stx).isSome then return none
    return (← applicationMismatch? stx f args).map (stx, ·)
  -- `¬ x` for a number `x`
  if let #[sign, p] := stx.getArgs then
    if sign.isAtom && sign.getAtomVal.trimAscii == "¬" && (← meaning? stx).isNone then
      if let some e ← meaning? p then
        if let some kind ← kindOf e then
          return some (stx, m!"'{shown p}' is {kind.source} and not a statement, so '{shown stx}' does not make sense")
  let #[l, sign, r] := stx.getArgs | return none
  unless sign.isAtom && !stx.isOfKind choiceKind && !stx.isOfKind nullKind do return none
  if (← meaning? stx).isSome then return none
  let (some a, some b) := (← meaning? l, ← meaning? r) | return none
  let (some kindA, some kindB) := (← kindOf a, ← kindOf b) | return none
  if sign.getAtomVal.trimAscii == "×" then
    let types ← #[a, b].mapM fun e => do instantiateMVars (← inferType e)
    if types.all fun t => t.isConstOf ``Nat || t.isConstOf ``Int then
      return some (stx, m!"'×' is for sets here. Write '{shown l} * {shown r}' for the product of two numbers")
  let mut message := m!"'{shown l}' is {kindA.source} and '{shown r}' is {kindB.source}, so '{shown stx}' does not make sense"
  -- Two elements of one set are the same kind of thing. Then it is the set that has no such operation.
  let (K, K') := (← instantiateMVars (← inferType a), ← instantiateMVars (← inferType b))
  if K.isFVar && K == K' then
    return some (stx, m!"'{← ppExpr K}' has no '{sign.getAtomVal.trimAscii}' here")
  let sign := sign.getAtomVal.trimAscii.toString
  let ways ← otherWays ⟨l⟩ sign ⟨r⟩
  if sign == "⊂" then if (← meaning? (← `($(⟨l⟩) ⊆ $(⟨r⟩)))).isSome then
    let (l, r) := (shown l, shown r)
    return some (stx, m!"'⊂' does not say whether '{l}' and '{r}' can be equal, and books differ. Write '{l} ⊊ {r}' for a proper subset, and '{l} ⊆ {r}' for any subset")
  if let some way ← ways.findM? fun t => return (← meaning? t).isSome then
    message := message ++ m!". Did you mean '{(← PrettyPrinter.ppTerm ⟨way⟩).pretty 1000}'?"
  return some (stx, message)

end Distill.English
