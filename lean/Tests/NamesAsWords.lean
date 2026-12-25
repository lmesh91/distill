import Tests.Reasons

/-!
# The name of a structure is a word for it

`class Field` and `structure Point` have no words from anybody. "Let K be a field" and "Let p be a point" can be read and written all the
same, unless the word means something else already.
-/

namespace Distill.Tests.NamesAsWords

open Lean Elab Command Distill Distill.Core

private def declarations := "class Field (K : Type u) extends Add K, Zero K where
  add_comm : ∀ a b : K, a + b = b + a
class IsLinear (R : Type u) [LE R] : Prop where
  total : ∀ a b : R, a ≤ b ∨ b ≤ a
structure Point where
  x : Int
structure Vertex where
  n : Nat
inductive BinaryTree where
  | leaf
  | node (l r : BinaryTree)
namespace Geometry
structure line_segment where
  p : Point
end Geometry
open Geometry
structure Integer where
  z : Int
structure Box (α : Type) where
  inside : α
"

/-- The statement in English of a theorem in Lean, and whether it is the same. -/
private def said (statement : String) : CommandElabM (String × Bool) := do
  let doc ← Reasons.inspect s!"open Distill\n{declarations}\ntheorem t {statement} := by sorry"
  let some d := doc.declarations.find? (·.declName == "t") | throwError "no theorem"
  return (d.englishText, d.englishHeader?.any (· matches .exact ..))

run_cmd do
  let mut wrong := #[]
  for (lean, expected) in [
      ("[Field K] (a : K) : a = a", "Let K be a field."),
      ("(p q : Point) : p = q", "Let p and q be points."),
      ("(v w : Vertex) : v = w", "Let v and w be vertices."),
      ("(t : BinaryTree) : t = t", "Let t be a binary tree."),
      ("(s : line_segment) : s = s", "Let s be a line segment.")] do
    let (english, isSame) ← said lean
    unless isSame && (english.splitOn expected).length == 2 do wrong := wrong.push s!"{lean}: {english} ({isSame})"
  -- "Integer" is taken, and "box" does not say of what.
  for (lean, unexpected) in [("(n : Integer) : n = n", "an integer"), ("(b : Box Nat) : b = b", "a box.")] do
    let (english, _) ← said lean
    if (english.splitOn unexpected).length > 1 then wrong := wrong.push s!"{lean}: {english}"
  let refused (statement : String) : CommandElabM Bool := do
    let source := s!"open Distill Distill.English\n{declarations}\ndistill theorem t\n  {statement}\nproof\n  Proof omitted.\n"
    let s ← IO.processCommands (Parser.mkInputContext source "t.lean") {} (Command.mkState (← getEnv) {} {})
    return s.commandState.messages.hasErrors
  for right in ["Let p be a point.\n  Then p = p.", "Let s be a line segment.\n  Then s = s.", "Let n be an integer.\n  Then n + 0 = n."] do
    if ← refused right then wrong := wrong.push s!"refused: {right}"
  -- Names of Lean's own library are no words, and neither are parts of names.
  for unread in ["Let f be a functor.\n  Then f = f.", "Let t be a tree.\n  Then t = t.", "Let b be a box.\n  Then b = b."] do
    unless ← refused unread do wrong := wrong.push s!"read: {unread}"
  unless wrong.isEmpty do throwError "{"\n\n".intercalate wrong.toList}"

end Distill.Tests.NamesAsWords
