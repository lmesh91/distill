import Tests.Reasons

/-!
# Names that readers can follow

A variable has one name in a whole proof, two variables never share one, and nothing is shown with
Lean's `✝`.
-/

open Lean Elab Command Distill.Core

namespace Distill.Tests.Names

set_option Elab.async false in
#eval show CommandElabM Unit from do
  let steps ← Reasons.stepsOf "
theorem shadowed (x : Nat) (h : 0 < x) : ∀ x, 0 < x → 0 < x + 1 := by
  intro x k
  have l : 0 < x + 1 := Nat.succ_pos x
  exact l
theorem unnamed : ∀ x y : Nat, x = y → y = x := by
  intros
  exact Eq.symm ‹_›"
  -- The second x is another number.
  Reasons.expect steps "shadowed" ["Let x' be a natural number.\nSuppose that 0 < x'.",
    "We have that 0 < x' + 1 by positivity of successors.", "Therefore, 0 < x' + 1."]
  Reasons.expect steps "unnamed" ["Let x be a natural number.\nLet y be a natural number.\nSuppose that x = y.", "Since x = y, y = x."]

/-- The first line of the source, and what the reader sees. -/
def statementOf (src name : String) : CommandElabM (String × String) := do
  let doc ← Reasons.inspect src
  let some d := doc.declarations.find? (·.declName == name) | throwError "no {name}"
  let text := (d.statement?.getD #[]).toList.map fun part => part.plain
  return (((d.fullEnglish?.getD "").splitOn "\n").headD "", String.join text)

set_option Elab.async false in
#eval show CommandElabM Unit from do
  let src := "
class Good (α : Type) where one : α
theorem Good.is_self {α : Type} [Good α] (a : α) : a = a := rfl
namespace Here
theorem is_self (n : Nat) : n = n := rfl"
  let (title, text) ← statementOf src "Good.is_self"
  -- The namespace says which theorem it is, and an instance needs no name.
  unless title == "distill theorem Good.is_self" && (text.splitOn "inst").length == 1 do
    throwError "{title}\n{text}"
  let (_, text) ← statementOf "theorem one {α β : Type} [Inhabited α] (h : α = β) : β = α := h.symm" "one"
  unless text.startsWith "Let α and β be types. " do throwError "{text}"
  -- What comes before the colon is not part of the conclusion, and stays in its order.
  let (_, text) ← statementOf "theorem late {a : Nat} (h : 0 < a) {b : Nat} (k : 0 < b) : 0 < a + b :=
  Nat.add_pos_left h b" "late"
  unless text == "Let a be a natural number. Suppose that 0 < a. Let b be a natural number. Suppose that 0 < b. Then 0 < a + b." do
    throwError "{text}"
  let (title, _) ← statementOf src "Here.is_self"
  unless title == "distill theorem is self" do throwError "{title}"

end Distill.Tests.Names
