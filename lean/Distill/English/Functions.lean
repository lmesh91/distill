import Distill.English.Obligations

/-!
# Functions that a proof defines

"Define f : ℤ → ℤ by f(n) = n + 1." gives a name to a function. What its values are is a fact, as in a statement.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

/-- What a definition such as "f : ℤ → ℤ be the function given by f(n) = 2 * n" says. -/
structure FunctionPhrase where
  name : Ident
  type : Syntax
  /-- `f(n) = 2 * n` -/
  equation : Term
  /-- `n` -/
  arguments : Array Ident

/-- Read a `distill_function`. -/
def readFunctionPhrase [Monad m] [MonadError m] (phrase : Syntax) : m FunctionPhrase := do
  let parts := phrase.getArgs.flatMap fun s => if s.isOfKind groupKind then s.getArgs else #[s]
  let some i := parts.findIdx? fun s => (s matches .atom ..) && s.getAtomVal.trimAscii.toString == ":"
    | throwErrorAt phrase "say what kind of function this is"
  let name := parts[i - 1]!
  let equation : Term := ⟨phrase[phrase.getNumArgs - 2]!⟩
  let `($left = $_) := equation | throwErrorAt equation "say what the values of the function are with an equation"
  let mut arguments : Array Ident := #[]
  for x in left.raw.topDown do
    if x.isIdent && x.getId != name.getId then arguments := arguments.push ⟨x⟩
  if arguments.isEmpty then throwErrorAt left "say what the function is for any argument"
  return { name := ⟨name⟩, type := parts[i + 1]!, equation, arguments }

/-- "Define f : ℤ → ℤ by f(n) = n + 1" -/
scoped syntax (name := dcFunction) distill_function : distill_clause

@[distill_clause dcFunction] def elabFunction : ClauseElab := fun ref _ => do
  if (← getGoals).isEmpty then throwErrorAt ref "no goals to be solved"
  let f ← readFunctionPhrase ref[0]
  withMainContext do
    let name := f.name.getId.eraseMacroScopes
    if (← getLCtx).usesUserName name then throwErrorAt f.name "'{name}' is the name of something else already"
    let values ← f.arguments.foldrM (init := f.equation) fun x body => `(∀ $x:ident, $body)
    let type : Term := ⟨f.type⟩
    let statement ← Term.withoutErrToSorry <| Tactic.elabTermEnsuringType (← `(∃ $(f.name):ident : $type, $values)) (mkSort .zero)
    let statement ← instantiateMVars statement
    let h ← mkFreshHypName s!"h{name}"
    let value ← lambdaTelescope statement.appArg! fun fs body => forallTelescope body fun xs equation => do
      let some (_, _, value) := equation.eq? | throwErrorAt f.equation "say what the values of the function are with an equation"
      if fs.any fun f => value.containsFVar f.fvarId! then throwErrorAt f.equation "this uses {f.name} to define it"
      mkLambdaFVars xs value
    let blanks := " ".intercalate (List.replicate f.arguments.size "_")
    let lean := s!"obtain ⟨{name}, {h}⟩ : {← ppExprOneLine statement} := ⟨{← ppExprOneLine value}, fun {blanks} => rfl⟩"
    try runWritten ref lean catch _ => throwErrorAt ref "this does not define a function"
    recordLeanTactic lean
    withMainContext do discard <| Term.elabTerm f.name none

end Distill.English
