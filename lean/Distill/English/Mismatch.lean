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
private def kindOf (e : Expr) : MetaM (Option Phrase) := do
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
    return if e.hasExprMVar || (← inferType e).hasSorry then none else some e
  catch _ => return none
  finally saved.restore

/-- `x ∈ B` for `x ⊆ B`, `A ⊆ B` for `A ∈ B`, and `A ∪ {x}` for `A ∪ x`. -/
private def otherWays (l r : Term) : TermElabM (Array Term) :=
  return #[← `($l ∈ $r), ← `($l ⊆ $r), ← `($l ∪ {$r:term}), ← `($l ∩ {$r:term}), ← `($l \ {$r:term}), ← `({$l:term} ∪ $r), ← `({$l:term} ⊆ $r)]

/-- Which two things in `stx` do not fit together, and where that is. -/
partial def mismatch? (stx : Syntax) : TermElabM (Option (Syntax × MessageData)) := do
  for part in stx.getArgs do
    if let some found ← mismatch? part then return some found
  let #[l, sign, r] := stx.getArgs | return none
  unless sign.isAtom && !stx.isOfKind choiceKind do return none
  if (← meaning? stx).isSome then return none
  let (some a, some b) := (← meaning? l, ← meaning? r) | return none
  let (some kindA, some kindB) := (← kindOf a, ← kindOf b) | return none
  let show_ (s : Syntax) : String := ((s.reprint.getD "").trimAscii).toString
  let mut message := m!"'{show_ l}' is {kindA.source} and '{show_ r}' is {kindB.source}, so '{show_ stx}' does not make sense"
  let sameSign (t : Term) : Bool := (t.raw.getArg 1).getAtomVal.trimAscii == sign.getAtomVal.trimAscii
  let ways ← otherWays ⟨l⟩ ⟨r⟩
  -- With braces around one side, the sign is right. Otherwise, it is the sign that is wrong.
  let ways := ways.filter fun t => (t.raw.getArg 0 == l && t.raw.getArg 2 == r) != sameSign t
  if let some way ← ways.findM? fun t => return (← meaning? t).isSome then
    message := message ++ m!". Did you mean '{(← PrettyPrinter.ppTerm ⟨way⟩).pretty 1000}'?"
  return some (stx, message)

end Distill.English
