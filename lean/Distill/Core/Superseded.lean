import Distill.Core.Connectives

/-!
# Facts that later ones make trivial

A long proof collects facts, and most of them have done their work: "P or Q" once it is known that P, "P" and "Q" once "P and Q" was said, and a² + b² = c² once a, b and
c form a Pythagorean triple. Nothing is lost if a list of what is known leaves them out, since whoever reads the later fact knows the earlier one, too. This says when
that is so. There is no search in it, only what the words say: parts of "and", one side of "or", an example for "there is", and what a later fact says by definition.

A word stays, though, if only its definition was spelled out: "n is odd" is not left out for n = 2k + 1. Theorems are about the word, and in the proofs of students that this was tried
on, a sentence went on to use it. Nothing else that is left out here was used again by any of them, except where the later fact would have done as well.
-/

namespace Distill.Core

open Lean Meta

/-- What a proposition says by definition, or `none` if it is no word of its own. Lean's logic and its relations between numbers are words that everybody reads as they are. -/
private def saidByDefinition? (prop : Expr) : MetaM (Option Expr) := do
  let some c := prop.getAppFn.constName? | return none
  if [``And, ``Or, ``Not, ``Exists, ``Iff, ``Eq, ``Ne, ``True, ``False, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``Dvd.dvd].contains c then return none
  let some (.defnInfo info) := (← getEnv).find? c | return none
  unless ← isProp prop do return none
  if info.safety != .safe then return none
  return (← delta? prop).map (·.headBeta)

/-- What `fact` says: itself, its parts, and what these say by definition. -/
partial def saidIn (fact : Expr) (depth : Nat := 4) : MetaM (Array Expr) := do
  let fact := (← instantiateMVars fact).consumeMData
  if let some (p, q) := fact.and? then return (← saidIn p depth) ++ (← saidIn q depth)
  if depth == 0 then return #[fact]
  let some meaning ← saidByDefinition? fact | return #[fact]
  return #[fact] ++ (← saidIn meaning (depth - 1))

/-- Whether whoever knows `known` knows `prop` without thinking. -/
partial def isSaidBy (known : Array Expr) (prop : Expr) (depth : Nat := 6) : MetaM Bool := do
  let prop := (← instantiateMVars prop).consumeMData
  if ← withReducible <| known.anyM (isDefEq prop ·) then return true
  if depth == 0 then return false
  if let some (p, q) := prop.and? then return (← isSaidBy known p (depth - 1)) && (← isSaidBy known q (depth - 1))
  if prop.isAppOfArity ``Or 2 then return (← isSaidBy known prop.appFn!.appArg! (depth - 1)) || (← isSaidBy known prop.appArg! (depth - 1))
  isKnownExample prop known

/-- Which of these facts, in the order in which they became known, the later ones make trivial. -/
def superseded (facts : Array Expr) : MetaM (Array Bool) := withNewMCtxDepth do
  let said ← facts.mapM (saidIn ·)
  facts.mapIdxM fun i fact => do
    let later := (said.extract (i + 1) said.size).flatten
    try isSaidBy later fact catch _ => return false

end Distill.Core
