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

/-! ## One word, wherever it is used

A review found that "Let K be a field" was read, and that "by the definition of field" was not. Another one is that a word with two
meanings was taken for one of them, and nobody was asked. -/

private def errorsOf (source : String) : CommandElabM (List String) := do
  let s ← IO.processCommands (Parser.mkInputContext ("open Distill Distill.English\n" ++ source) "t.lean") {} (Command.mkState (← getEnv) {} (Elab.async.set {} true))
  (s.commandState.messages.toList.filter (·.severity != .information)).mapM (·.toString)

private def commutes (kind : String) (reason : String) : String := s!"distill theorem t
  Let K be {kind}.
  Let a and b be elements of K.
  Then a + b = b + a.
proof
  By {reason}, a + b = b + a.
"

run_cmd do
  let mut wrong := #[]
  let accepted (what source : String) (wrong : Array String) : CommandElabM (Array String) := do
    let errors ← errorsOf source
    return if errors.isEmpty then wrong else wrong.push s!"{what}: {errors}"
  let asked (what source : String) (words : List String) (wrong : Array String) : CommandElabM (Array String) := do
    let text := "\n".intercalate (← errorsOf source)
    return if !text.isEmpty && words.all fun w => (text.splitOn w).length > 1 then wrong else wrong.push s!"{what}: {text}"
  for reason in ["the definition of field", "the definition of a field", "the definition of Field"] do
    wrong ← accepted reason (declarations ++ commutes "a field" reason) wrong
  -- Two meanings
  let two := "namespace A\nstructure Point where\n  x : Int\nend A\nnamespace B\nstructure Point where\n  y : Nat\nend B\n"
  let use := "distill theorem t\n  Let p be a point.\n  Then p = p.\nproof\n  Then p = p.\n"
  wrong ← asked "two points" (two ++ "open A B\n" ++ use) ["A.Point", "B.Point"] wrong
  wrong ← accepted "one point is open" (two ++ "open A\n" ++ use) wrong
  -- As for Lean, what is in the namespace hides what is outside of it.
  wrong ← accepted "an inner point" ("structure Point where\n  z : Nat\n" ++ two ++ "namespace B\n" ++ use ++ "end B\n") wrong
  wrong ← asked "`Ring` and `IsRing`" ("class Ring (R : Type) extends Add R where
  c : ∀ a b : R, a + b = b + a
class IsRing (R : Type) extends Add R where
  c : ∀ a b : R, a + b = b + a\n" ++ commutes "a ring" "the definition of ring") ["IsRing"] wrong
  -- The longest name counts.
  wrong ← accepted "an integer pair" "structure IntegerPair where\n  a : Int\ndistill theorem t\n  Let p be an integer pair.\n  Then p.a = p.a.\nproof\n  Then p.a = p.a.\n" wrong
  wrong ← accepted "an integer called pair" "structure IntegerPair where\n  a : Int\ndistill theorem t\n  Let p be an integer.\n  Then p = p.\nproof\n  Then p = p.\n" wrong
  -- Laws about operations that are given: a reader sees "A ring is a set R with a binary operation *".
  let lawsOnly := "class IsRing (R : Type u) [Mul R] : Prop where\n  c : ∀ a b : R, a * b = b * a\n"
  wrong ← accepted "laws about given operations" (lawsOnly ++ (commutes "a ring" "the definition of ring").replace "+" "*") wrong
  wrong ← accepted "for every ring" (lawsOnly ++ "distill theorem t\n  Then for every ring R, R = R.\nproof\n  Then for every ring R, R = R.\nexample (R : Type) [Mul R] [IsRing R] : R = R := t R\n") wrong
  unless wrong.isEmpty do throwError ("\n\n".intercalate wrong.toList)

run_cmd do
  let mut wrong := #[]
  for (lean, expected) in [("HTTPServer", "HTTP server"), ("XYPlane", "XY plane"), ("BinaryTree", "binary tree"), ("IsGroup", "group"), ("line_segment", "line segment"),
      ("Is", "is"), ("Vector3", "vector3"), ("PartiallyOrderedSet", "partially ordered set")] do
    unless wordsOfName (.mkSimple lean) == expected do wrong := wrong.push s!"{lean}: {wordsOfName (.mkSimple lean)}"
  for (word, expected) in [("series", "series"), ("tree", "trees"), ("bus", "buses"), ("body", "bodies")] do
    unless pluralize word == expected do wrong := wrong.push s!"{word}: {pluralize word}"
  for (word, expected) in [("honest", "an"), ("universal", "a"), ("unital", "a"), ("ideal", "an"), ("ring", "a"), ("hour", "an")] do
    unless indefiniteArticle word == expected do wrong := wrong.push s!"{word}: {indefiniteArticle word}"
  -- What Lean has for itself is no word.
  for name in [``String.Slice, ``StdGen, ``Std.HashMap.Raw] do
    if (conceptOfName? (← getEnv) name).isSome then wrong := wrong.push s!"{name} is a word"
  unless wrong.isEmpty do throwError ("\n".intercalate wrong.toList)

end Distill.Tests.NamesAsWords
