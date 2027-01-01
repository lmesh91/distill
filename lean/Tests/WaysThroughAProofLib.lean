import Tests.CodeViewLib

/-!
# More ways to go through a proof

What the suites in `Tests/WaysThroughAProof` share.

Strong induction, "otherwise", the parts that a definition has, functions that a proof defines, statements about objects
without names, and "their", "both", "it" and "the same". Each of the first proofs has to check without a warning, and
its Lean has to check by itself. Each of the others has a mistake that has to be reported on a line of the proof.
-/

namespace Distill.Tests.WaysThroughAProof

open Lean Elab Command Distill

def header := "open Distill Distill.Set Distill.English
notation \"ℤ\" => Int
notation \"ℕ\" => Nat
set_option linter.unusedVariables false
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p
def Congruent (n a b : Int) : Prop := n ∣ a - b
notation:50 a \" ≡ \" b \" (mod \" n \")\" => Congruent n a b
def Even (n : Int) : Prop := ∃ k, n = 2 * k
def Odd (n : Int) : Prop := ∃ k, n = 2 * k + 1
def Reflexive (R : α → α → Prop) : Prop := ∀ x, R x x
def Symmetric (R : α → α → Prop) : Prop := ∀ x y, R x y → R y x
def Transitive (R : α → α → Prop) : Prop := ∀ x y z, R x y → R y z → R x z
def Bijective (f : α → β) : Prop := Function.Injective f ∧ Function.Surjective f
distill adjective Even \"even\"
distill adjective Odd \"odd\"
attribute [distill_name congruent] Congruent
distill adjective Prime \"prime\"
distill noun Prime \"prime[ number]\"
distill noun Function.Injective \"injection\"
distill noun Bijective \"bijection\"
distill adjective Reflexive \"reflexive\"
distill adjective Symmetric \"symmetric\"
distill adjective Transitive \"transitive\"
distill adjective Bijective \"bijective\"
"

def rejects (name proof why : String) : Proofs Unit := do
  let found ← (← read).messagesOf proof
  unless found.any fun m => (m.splitOn why).length > 1 do throwError "[{name}] should say '{why}': {found}"

def accepts (name proof : String) : Proofs Unit := do
  let found ← (← read).messagesOf proof
  unless found.isEmpty do throwError "[{name}] {found}"
  if let some problem ← codeViewProblem? (← read) (proof.replace "distill example" "distill theorem example of this") then
    throwError "[{name}] its Lean does not check: {problem}"

end Distill.Tests.WaysThroughAProof
