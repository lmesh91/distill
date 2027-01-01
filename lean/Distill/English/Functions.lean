import Distill.English.FunctionPhrase
import Distill.English.Obligations

/-!
# Functions that a proof defines

"Define f : ℤ → ℤ by f(n) = n + 1." gives a name to a function. What its values are is a fact, as in a statement.

Such a sentence can only define something if it says the value at every argument, once. So `f` is applied to new
variables, and to nothing else: with a `k` that is known, "f(n + k) = n" is a claim about `f`, which can be supposed.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

/-- "Define f : ℤ → ℤ by f(n) = n + 1" -/
scoped syntax (name := dcFunction) distill_function : distill_clause

@[distill_clause dcFunction] def elabFunction : ClauseElab := fun ref _ => do
  if (← getGoals).isEmpty then throwErrorAt ref "no goals to be solved"
  withMainContext do
    let context ← getLCtx
    let f ← readFunctionPhrase ref[0] (context.usesUserName ·.eraseMacroScopes)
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
