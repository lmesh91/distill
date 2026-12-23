import Distill.Core.LeanForms

/-!
# The Lean for each move

What Code view shows for a sentence, using only tactics that come with Lean. A library can write
something else with `prefer_lean`. See `Distill.Core.LeanForms`.
-/

namespace Distill.English

lean_form intro "intro {names}"
lean_form exact "exact {proof}"
lean_form claim "have {name} : {type} := {proof}"
lean_form reduce "suffices {name} : {type} by {tactic}"
/-- Prove both parts of `P ∧ Q` or `P ↔ Q`. -/
lean_form split "constructor"
/-- Take apart a fact such as `∃ x, P x`. -/
lean_form obtain "have ⟨{names}⟩ := {proof}"
lean_form cases "rcases {fact} with {pattern}"
lean_form extensionality "apply {lemma}"

end Distill.English
