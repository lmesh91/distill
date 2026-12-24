import Tests.Reasons

/-!
# Structures and inductive types in sentences

Each of these is written without Lean, and has to be the declaration that is written next to it.
-/

namespace Distill.Tests.DeclarationsInEnglish

open Distill Distill.Set Distill.English

distill structure Interval
  It has an integer lo.
  It has an integer hi.
  It satisfies (ordered) lo ≤ hi.
example : Interval := { lo := 1, hi := 2, ordered := by decide }
example (I : Interval) : I.lo ≤ I.hi := I.ordered

distill structure Counter
  It has a natural number count.
  By default, count is 5.
example : ({} : Counter).count = 5 := rfl

distill inductive Tree
  It has the element leaf.
  It has the element node l n r for every element l of Tree, every natural number n, and every element r of Tree.
example : Tree := .node .leaf 3 (.node .leaf 4 .leaf)

distill inductive Steps : Nat → Prop
  It holds (start) that Steps 0.
  It holds (next) that if Steps n, then Steps (n + 2).
example : Steps 4 := .next _ (.next _ .start)

distill structure Pair (α β : Type)
  It has an element fst of α.
  It has an element snd of β.
example : Pair Nat Int := { fst := 1, snd := -1 }

distill inductive Chain (α : Type)
  It has the element empty.
  It has the element link x c for every element x of α and every element c of Chain α.
example : Chain Nat := .link 1 .empty

/-- error: nothing says what 'n' is. Add 'for every …', as in 'for every natural number n' -/
#guard_msgs in
distill inductive Wrong
  It has the element some n.

/-- error: nothing says what 'y' is -/
#guard_msgs in
distill structure WrongDefault
  It has an integer x.
  By default, y is 0.

/-! ## Operations -/

distill structure Vector2
  It has an integer x.
  It has an integer y.

distill instance
  Let p and q be elements of Vector2.
  We define p + q to be ⟨p.x + q.x, p.y + q.y⟩.
example (p q : Vector2) : (p + q).y = p.y + q.y := rfl

distill instance
  Let p and q be elements of Vector2.
  We define p ≤ q to mean that p.x ≤ q.x and p.y ≤ q.y.
example (p q : Vector2) (h : p ≤ q) : p.x ≤ q.x := h.1

distill instance zeroVector
  We define the element 0 of Vector2 to be ⟨0, 0⟩.
example : zeroVector.zero = (0 : Vector2) := rfl

/-- error: say what this is for any objects, each of them once and in the order of the lines above -/
#guard_msgs in
distill instance
  Let p and q be elements of Vector2.
  We define q * p to be p.

/-- error: this is no operation that a type can still be given, such as 'p + q'. To define something else, write 'distill def' -/
#guard_msgs in
distill instance
  Let m and n be integers.
  We define m + n to be 0.

/-! ## Said for Lean, and read again -/

open Lean Elab Command Distill.Core

/-- Each is Lean, with the sentences that take its place. They make the same declaration, or they would not be shown. -/
private def samples : List (String × String) := [
  ("structure Point where\n  x : Int\n  y : Int", "distill structure Point\n  It has an integer x.\n  It has an integer y."),
  ("structure Range where\n  lo : Nat\n  hi : Nat := 10\n  ordered : lo ≤ hi",
    "distill structure Range\n  It has a natural number lo.\n  It has a natural number hi.\n  It satisfies (ordered) lo ≤ hi.\n  By default, hi is 10."),
  ("inductive Colour where\n  | red\n  | green", "distill def colours\n  The colours are defined inductively by the following rules:\n  - Red is a colour.\n  - Green is a colour.\n  These are the only colours."),
  ("inductive Bush where\n  | leaf\n  | node (l : Bush) (n : Nat) (r : Bush)",
    "distill def bushes\n  The bushes are defined inductively by the following rules:\n  - Leaf is a bush.\n  \
      - If l is a bush, n is a natural number, and r is a bush, then node(l, n, r) is a bush.\n  These are the only bushes."),
  ("structure Couple (α β : Type) where\n  fst : α\n  snd : β",
    "distill structure Couple (α β : Type)\n  It has an element fst of α.\n  It has an element snd of β.")]

/-- Instances for `S`, which is above them. The last one needs something, and stays as it is. -/
private def instances : List (String × Option String) := [
  ("instance : Add S := ⟨fun p q => ⟨p.x + q.x⟩⟩",
    some "distill instance\n  Let p and q be elements of S.\n  We define p + q to be { x := p.x + q.x }."),
  ("instance orderOfS : LE S where\n  le p q := p.x ≤ q.x",
    some "distill instance orderOfS\n  Let p and q be elements of S.\n  We define p ≤ q to mean that p.x ≤ q.x."),
  ("instance : Zero S := ⟨⟨0⟩⟩", some "distill instance\n  We define the element 0 of S to be { x := 0 }."),
  ("instance [Add α] : Add (Option α) := ⟨fun p _ => p⟩", none)]

run_cmd do
  let mut wrong := #[]
  for (lean, expected?) in instances do
    let doc ← Reasons.inspect s!"open Distill\nstructure S where\n  x : Int\n{lean}"
    let said? := doc.declarations[1]?.bind (·.fullEnglish?)
    if said? != expected? then wrong := wrong.push s!"{lean}\n\nis said as\n\n{said?}"
  unless wrong.isEmpty do throwError "{"\n\n".intercalate wrong.toList}"

run_cmd do
  let mut wrong := #[]
  for (lean, expected) in samples do
    let doc ← Reasons.inspect s!"open Distill\n{lean}"
    let some d := doc.declarations[0]? | throwError "nothing to say about {lean}"
    let english := d.fullEnglish?.getD ""
    let isExact := d.englishHeader?.any (· matches .exact ..)
    if english != expected || !isExact then wrong := wrong.push s!"{lean}\n\nis said as\n\n{english}\n({if isExact then "the same" else "not the same"})"
  unless wrong.isEmpty do throwError "{"\n\n".intercalate wrong.toList}"

end Distill.Tests.DeclarationsInEnglish
