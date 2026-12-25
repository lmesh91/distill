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

attribute [distill_name loop] IsLoop
attribute [distill_name wide relation] IsWide
attribute [distill_name smooth action] IsSmooth

run_cmd do
  let env ← getEnv
  let nouns (c : Name) := (conceptsFor env c).filter (·.wordClass == .noun) |>.length
  unless nouns ``IsLoop == 1 && nouns ``IsWide == 0 && nouns ``IsSmooth == 0 do
    throwError "{nouns ``IsLoop} {nouns ``IsWide} {nouns ``IsSmooth}"
  unless (findByPhrase env "wide relation").any (·.declName == ``IsWide) do throwError "'wide relation' cannot be cited"

end Distill.Tests.ClassWords
