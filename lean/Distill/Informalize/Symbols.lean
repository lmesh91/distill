import Lean
import Distill.Core.Document
import Distill.Core.Registry
import Distill.Core.Hover
import Distill.Core.Sentences

/-!
# Distill.Informalize.Symbols

Finds what each symbol and variable displayed in a formula refers to, so the editor can explain
it on hover. Overloaded notation is resolved through its instance: `⊆` between sets means
`Distill.Set.Subset`, not the `HasSubset` typeclass.
-/

namespace Distill.Informalize

open Lean Meta Distill.Core

/-- Meanings collected so far for one document, shared by every formula that uses them. -/
structure SymbolTable where
  atoms : Array AtomInfo := #[]
  index : Std.HashMap String Nat := {}
  /-- Printed types of variables, which appear in one formula after another. Only for one command,
  since another command can reuse an `FVarId`. -/
  types : Std.HashMap FVarId String := {}

/-- The number of the explanation called `key`, which is made if the table does not have it. -/
def SymbolTable.intern (table : SymbolTable) (key : String) (atom : MetaM AtomInfo) :
    MetaM (Nat × SymbolTable) := do
  if let some i := table.index[key]? then return (i, table)
  let atoms := table.atoms.push (← atom)
  return (atoms.size - 1, { table with atoms, index := table.index.insert key (atoms.size - 1) })

/-- The definition that overloaded notation stands for in `e`, or `head` if it has no name. -/
private def meaningOf (e : Expr) (head : Name) : MetaM Name :=
  return ((← resolveOverload? e).map (·.declName)).getD head

private def constAtom (declName : Name) : MetaM AtomInfo := do
  if let some entry := findByDecl? (← getEnv) declName then
    return ← constHoverInfo .definition entry.phrase declName
  let title? := plainTitle? declName
  let atom ← constHoverInfo .definition (title?.getD (toString declName)) declName
    (withSignature := title?.isNone)
  -- Core signatures are typeclass plumbing, and core docstrings go on to naming conventions and
  -- proof advice; the first paragraph is the part that explains the symbol.
  return { atom with
    leanSignature? := none
    summary? := atom.summary?.bind fun s => (s.splitOn "\n\n").head? }

private def variableAtom (decl : LocalDecl) (name type : String) (isProof : Bool) : AtomInfo :=
  { kind := if isProof then .hypothesis else .variable
    title := name
    leanSignature? := some s!"{name} : {type}"
    summary? := if decl.isLet then some "Local definition" else none }

/-- Explain `∀` and `→`, which are part of Lean's logic rather than named definitions. -/
private def arrowAtom (dom body : Expr) : MetaM (String × AtomInfo) := do
  let (symbol, title, summary) ←
    if body.hasLooseBVars then
      pure ("∀", "for every", "`∀ x, P x` says that `P x` holds for every `x`.")
    else if ← isProp dom then
      pure ("→", "implies", "`P → Q` says that if `P` holds then `Q` holds.")
    else pure ("→", "function type", "`A → B` is the type of functions from `A` to `B`.")
  return (symbol, { kind := .definition, title, summary? := some summary })

/-- What a difference or a quotient of whole numbers is, by its key in the formula. -/
private def operationAtom (key : String) (e : Expr) : MetaM (Option AtomInfo) := do
  let some (title, summary, name) := (match key with
    | "minusNat" => some ("subtraction of natural numbers",
        "Natural numbers are never negative, so `a - b` is 0 if `b` is larger than `a`: `2 - 5 = 0`.", ``Nat.sub)
    | "minusInt" => some ("subtraction of integers", "The result can be negative: `2 - 5 = -3`.", ``Int.sub)
    | "overNat" => some ("quotient of natural numbers",
        "The result is a natural number, so it is rounded down: `7 / 2 = 3`. Dividing by 0 gives 0.", ``Nat.div)
    | "overInt" => some ("quotient of integers",
        "The result is an integer. It is rounded so that the remainder is never negative: `-7 / 2 = -4` and `7 / -2 = -3`. \
          Dividing by 0 gives 0.", ``Int.ediv)
    | _ => none) | return none
  let type ← ppExprClean (← inferType e)
  -- Without a name that can be looked up: what Lean's library says about it is for whoever changes that library.
  return some { kind := .definition, title, summary? := some summary, leanSignature? := s!"{name} : {type} → {type} → {type}" }

/-- Whether `type` is one of the kinds of numbers that everybody knows. -/
private def isOfNumbers (type : Expr) : Bool := [``Nat, ``Int, ``Rat, `Real].any type.consumeMData.isConstOf

/-- What `<` and `∣` mean in `e`. -/
private def orderAtom? (head : Name) (e : Expr) : MetaM (Option AtomInfo) := do
  let some symbol := [(``LT.lt, "<"), (``GT.gt, ">"), (``LE.le, "≤"), (``GE.ge, "≥"), (``Dvd.dvd, "∣")].lookup head | return none
  let some type := e.getAppArgs[0]? | return none
  if isOfNumbers type || (← resolveOverload? e).isSome then return none
  return some (signOf symbol (← ppExprClean type))

/-- What `+` means in `e`: a sum of integers, or what an author has defined, such as the sum of two points. -/
private def arithmeticAtom? (e : Expr) : MetaM (Option (String × String × MetaM AtomInfo)) := do
  let .const head _ := e.getAppFn | return none
  let some (symbol, title, says) := (match head with
    | ``HAdd.hAdd => some ("+", "sum", "`a + b` is the sum of `a` and `b`.")
    | ``HSub.hSub => some ("-", "difference", "`a - b` is what is left of `a` if `b` is taken away.")
    | ``HMul.hMul => some ("*", "product", "`a * b` is the product of `a` and `b`. It is also written without a sign, as in `2 k`.")
    | ``HDiv.hDiv => some ("/", "quotient", "`a / b` is `a` divided by `b`.")
    | ``HMod.hMod => some ("%", "remainder", "`a % b` is the remainder of `a` on division by `b`.")
    | ``HPow.hPow => some ("^", "power", "`a ^ n` is the product of `n` factors `a`, and `a ^ 0 = 1`.")
    | _ => none) | return ← negative?
  let #[A, B, C, _, _, _] := e.getAppArgs | return none
  if let some named ← resolveOverload? e then
    return some (symbol, toString named.declName, constHoverInfo .definition named.phrase named.declName)
  let types := " → ".intercalate (← [A, B, C].mapM (ppExprClean ·))
  let known := [A, B, C].all isOfNumbers
  if !known then
    return some (symbol, s!"{symbol} : {types}", return { signOf symbol (← ppExprClean A) with leanSignature? := s!"{symbol} : {types}" })
  let says := if head == ``HPow.hPow && !B.consumeMData.isConstOf ``Nat then
      says ++ " For a negative exponent, `a ^ (-n)` is `1 / a ^ n`." else says
  -- Differences and quotients of whole numbers are not what a reader expects.
  if let some atom ← (operationKey? e).bindM (operationAtom · e) then
    return some (symbol, s!"{symbol} : {types}", pure { atom with leanSignature? := s!"{symbol} : {types}" })
  let elements ← match ← conceptOf? C [.type] with
    | some kind => pure s!" of {kind.many.source}"
    | none => pure ""
  return some (symbol, s!"{symbol} : {types}", pure
    { kind := .definition, title := title ++ elements, summary? := some says, leanSignature? := s!"{symbol} : {types}" })

where
  /-- The sign in `-c` looks like the one in `a - c`. -/
  negative? : MetaM (Option (String × String × MetaM AtomInfo)) := do
    let (``Neg.neg, #[A, _, _]) := e.getAppFnArgs | return none
    let type ← ppExprClean A
    let signature := s!"- : {type} → {type}"
    if !isOfNumbers A then return some ("-", signature, pure { signOf "-" type with leanSignature? := signature })
    return some ("-", signature, pure { kind := .definition, title := "negative of a number", summary? := some "`-a` is the number with `a + -a = 0`."
                                        leanSignature? := signature })

/-- What a conversion does, by its key in the formula. -/
private def conversionAtom (e : Expr) : MetaM (Option AtomInfo) := do
  let some (_, a) ← conversion? e | return none
  let some name := e.consumeMData.getAppFn.constName? | return none
  let (source, target) := (← ppExprClean (← inferType a), ← ppExprClean (← inferType e))
  return some { kind := .definition, title := s!"from {source} to {target}", leanSignature? := s!"{name} : {source} → {target}"
                summary? := some s!"This is computed in `{source}`, and the result is then taken as an element of `{target}`." }

/-- The displayed symbols and variables of `e`, each with an index into the returned table. -/
def collectSymbols (e : Expr) (table : SymbolTable) : MetaM (Array SymbolRef × SymbolTable) := do
  let state ← IO.mkRef (#[], table)
  let add (symbol key : String) (atom : MetaM AtomInfo) : MetaM Unit := do
    let (refs, table) ← state.get
    let (i, table) ← table.intern key atom
    if let some known := refs.findIdx? (·.symbol == symbol) then
      -- One formula with sums of integers and of natural numbers: the page cannot tell which one is under the pointer.
      -- What `⊆` is between two things that Lean has not told apart yet is no second meaning.
      if refs[known]!.atom == i || !["+", "-", "*", "/", "%", "^", "<", ">", "≤", "≥", "∣"].contains symbol then return
      let (one, other) := (table.atoms[refs[known]!.atom]!, table.atoms[i]!)
      let lines (s? : Option String) := (s?.elim [] (·.splitOn "\n")).filter (!·.isEmpty)
      -- What has been joined already stays so.
      if ((one.title.splitOn ", or ").contains other.title) then return
      let both (f : AtomInfo → String) (link : String) := if f one == f other then f one else f one ++ link ++ f other
      let signature := "\n".intercalate (lines one.leanSignature? ++ lines other.leanSignature?)
      let title := both (·.title) ", or "
      let (i, table) ← table.intern s!"{symbol} {title} {signature}" (pure { one with
        leanName? := none, title, summary? := some (both (·.summary?.getD "") " "), leanSignature? := if signature.isEmpty then none else some signature })
      state.set (refs.modify known fun r => { r with atom := i }, table)
      return
    state.set (refs.push { symbol, atom := i }, table)
  Meta.forEachExpr (← instantiateMVars e) fun sub => do
    match sub with
    | .fvar id =>
      let decl ← id.getDecl
      let name := decl.userName
      if name.hasMacroScopes || decl.binderInfo.isInstImplicit then return
      let type ← match (← state.get).2.types[id]? with
        | some type => pure type
        | none => do
          let type ← ppExprClean decl.type
          state.modify fun (refs, table) => (refs, { table with types := table.types.insert id type })
          pure type
      add (toString name) s!"var {name} : {type}" do
        return variableAtom decl (toString name) type (← isProp decl.type)
    | .forallE _ dom body _ =>
      let (symbol, atom) ← arrowAtom dom body
      add symbol atom.title (pure atom)
    | _ =>
      let .const head _ := sub.getAppFn | return
      -- These are at a place in the formula, and not everywhere where the symbol is.
      if let some key := operationKey? sub then
        if let some atom ← operationAtom key sub then add s!"says:{key}" s!"says:{key}" (pure atom)
      if let some key ← conversionKey? sub then
        if let some atom ← conversionAtom sub then add s!"says:{key}" s!"says:{key}" (pure atom)
      if sub.isAppOfArity ``Not 1 && sub.appArg!.isAppOfArity ``Membership.mem 5 then
        add "∉" "∉" (constAtom `NotMem)
      if let some (symbol, key, atom) ← arithmeticAtom? sub then
        return ← add symbol key atom
      if let some atom ← orderAtom? head sub then
        return ← add (atom.title.splitOn " ").head! atom.title (pure atom)
      if let some symbol := [(``Eq, "="), (``LT.lt, "<"), (``GT.gt, ">"), (``Dvd.dvd, "∣")].lookup head then
        let target ← meaningOf sub head
        return ← add symbol (toString target) (constAtom target)
      let some entry ← findNotation? sub | return
      if entry.symbol.isEmpty then return
      let target ← meaningOf sub head
      add entry.symbol (toString target) (constAtom target)
  state.get

end Distill.Informalize
