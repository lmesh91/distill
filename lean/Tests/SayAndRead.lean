import Tests.SayAndRead.Random0
import Tests.SayAndRead.Random1
import Tests.SayAndRead.Theorems0
import Tests.SayAndRead.Theorems1

/-! What Distill says, it reads back as the same: see `Tests/SayAndReadLib.lean`. -/

namespace Distill.Tests.SayAndRead

open Lean Elab Command Distill Distill.Core Distill.English

/-! Every part is checked. -/

example : [random0, random1] = List.finRange randomParts := rfl
example : [theorems0, theorems1] = List.finRange theoremParts := rfl

/-! ## What kind of number -/

/-- What Distill says for a proposition, and whether a reader would have to guess. -/
private def guessed (words : String) : TermElabM Bool := do
  let .ok stx := Parser.runParserCategory (← getEnv) `distill_prop words | throwError "cannot read {words}"
  withSomeNumber do
    let read ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabType (← distillPropToTerm stx)
    return introducesSomeNumber (← instantiateMVars read)

run_cmd liftTermElabM do
  for (claim, words) in [
      ("∀ n : Nat, n + 0 = n", "for every natural number n, n + 0 = n"),
      ("∃ n : Nat, n = 5", "there exists a natural number n such that n = 5"),
      ("∀ f : Nat → Nat, ∃ n, f n = f 0 ∧ ∃ m : Nat, m > 3",
        "for every function f from Nat to Nat, there exists a natural number n such that f n = f 0 ∧ ∃ (m : Nat), m > 3"),
      -- `f n` says what `n` is.
      ("∃ f : Nat → Nat, ∀ n, f n = n", "there exists a function f from Nat to Nat such that for every natural number n, f n = n")] do
    let .ok stx := Parser.runParserCategory (← getEnv) `term claim | throwError "cannot parse {claim}"
    let said := (← sayProp (← instantiateMVars (← Term.elabType stx))).source
    unless said == words do throwError "{claim} is said as\n{said}"
    if ← guessed said then throwError "a reader has to guess: {said}"
  -- The check itself finds something.
  unless ← guessed "for every n, n + 0 = n" do throwError "'for every n, n + 0 = n' does not say what n is"

end Distill.Tests.SayAndRead
