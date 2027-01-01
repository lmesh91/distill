import Distill.Course
import Tests.CodeViewLib

/-!
The words of `Distill.Course`, and the message for who uses one of them without it.
-/

namespace Distill.Tests.Course

open Distill Distill.Core Distill.English
open Lean Elab Command

-- The list of words fits what is there.
run_cmd do
  let env ← getEnv
  -- "{m} and {n} have the same parity" is recognized by "parity".
  let isCommon (w : String) := ["and", "have", "the", "same"].contains w
  let first (c : Concept) := c.singular.findSome? fun | .word w => if isCommon w then none else some w | _ => none
  let concepts := (getConcepts env).byId.toList.map (·.2)
  let known := concepts.filterMap first
  for word in courseWords do unless known.contains word do throwError "'{word}' is no word of the course"
  let isOurs (c : Name) := (env.getModuleIdxFor? c).any fun i => env.header.moduleNames[i.toNat]! == `Distill.Course
  for c in concepts do
    if c.value.getUsedConstants.any isOurs then if let some word := first c then
      unless courseWords.contains word do throwError "'{word}' is missing in `courseWords`"

distill theorem relation modulo five
  Let R be the relation on ℤ defined by a R b if and only if a ≡ b (mod 5). Then R is an equivalence relation.
proof
  We show that R is reflexive.
    Let a ∈ ℤ. Then a - a = 0 = 5 * 0. So a R a.
  We show that R is symmetric.
    Let a, b ∈ ℤ. Suppose that a R b. Then a - b = 5k for some integer k. So b - a = 5(-k). Hence b R a.
  We show that R is transitive.
    Let a, b, c ∈ ℤ. Suppose that a R b and b R c.
    So a - b = 5k and b - c = 5m for some integers k and m.
    Then a - c = 5(k + m). So a R c.

-- The same without lines for each part
distill theorem equality is an equivalence relation
  Let R be the relation on ℤ defined by a R b if and only if a = b. Then R is an equivalence relation.
proof
  First, we show that R is reflexive. Let a ∈ ℤ. Then a = a. So a R a.
  Next, we show that R is symmetric. Let a, b ∈ ℤ. Suppose that a R b. Then a = b. So b = a. So b R a.
  Finally, we show that R is transitive. Let a, b, c ∈ ℤ. Suppose that a R b and b R c. Then a = b and b = c. So a = c. So a R c.

distill theorem laws of an equivalence relation
  Suppose that R is reflexive, symmetric and transitive. Then R is an equivalence relation.
proof
  Since R is reflexive, symmetric and transitive, R is an equivalence relation.

-- Two laws are not three.
/-- error: Distill cannot see that this follows from what is known so far. Say which facts it follows from with 'since', or add a step before it -/
#guard_msgs in
distill theorem two laws
  Suppose that R is reflexive and symmetric. Then R is an equivalence relation.
proof
  Since R is reflexive and symmetric, R is an equivalence relation.

distill theorem composition of injections
  If f : A → B and g : B → C are injective, then g ∘ f is injective.
proof
  Suppose that f : A → B and g : B → C are injective.
  Let x, y ∈ A. Suppose that g(f(x)) = g(f(y)).
  Since g is injective, f(x) = f(y). Since f is injective, x = y.

distill theorem power sets
  Let A and B be sets. Then A ⊆ B if and only if the power set of A is a subset of the power set of B.
proof
  Suppose that A ⊆ B. Let X be an element of the power set of A. Then X ⊆ A. Since A ⊆ B, X ⊆ B.
  Conversely, suppose that the power set of A is a subset of the power set of B.
  Since A ⊆ A, A is an element of the power set of A. So A is an element of the power set of B. Hence A ⊆ B.

-- The Lean of these checks by itself, also for a law that Lean writes with other brackets.
run_cmd Distill.Tests.below "open Distill Distill.Set Distill.English" do
  let given := "distill theorem t\n  Suppose that R is reflexive, symmetric and transitive. Then R is an equivalence relation.\nproof\n"
  for steps in ["Since R is reflexive, symmetric and transitive, R is an equivalence relation.", "Then R is symmetric. Hence R is an equivalence relation."] do
    if let some problem ← codeViewProblem? (← read) s!"{given}  {steps}\n" then throwError problem

end Distill.Tests.Course
