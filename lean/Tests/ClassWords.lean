import Distill

/-!
# Words for classes of a library

"A ring" is a noun for a class that is about one type. A class such as `IsTrans α r` says something of a relation, and its name is there for citing it. Mathlib's
names in `DistillMathlib` need both, and CI is late to find out.
-/

namespace Distill.Tests.ClassWords

open Lean Distill Distill.Core

class IsLoop (L : Type u) [Mul L] : Prop where
  law : ∀ a b : L, a * b = b * a
class IsWide (α : Type u) (r : α → α → Prop) : Prop where
  law : ∀ a b, r a b ∨ r b a
class IsSmooth (M : Type u) (α : Type v) [HSMul M α α] : Prop where
  law : ∀ (m : M) (a : α), m • a = a

def Whole : Type := Int
def Twice (n : Int) : Prop := ∃ k, n = k + k
structure Pair where
  (first second : Nat)

attribute [distill_name whole thing] Whole
attribute [distill_name twice] Twice
attribute [distill_name number pair] Pair
attribute [distill_name loop] IsLoop
attribute [distill_name wide relation] IsWide
attribute [distill_name smooth action] IsSmooth

run_cmd do
  let env ← getEnv
  let nouns (c : Name) := (conceptsFor env c).filter (·.wordClass == .noun) |>.length
  for (c, expected) in [(``IsLoop, 1), (``Whole, 1), (``Pair, 1), (``IsWide, 0), (``IsSmooth, 0), (``Twice, 0)] do
    unless nouns c == expected do throwError "{c} has {nouns c} nouns"
  unless (findByPhrase env "wide relation").any (·.declName == ``IsWide) do throwError "'wide relation' cannot be cited"

end Distill.Tests.ClassWords
