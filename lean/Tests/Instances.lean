import Tests.Reasons

/-!
# Operations of a type

"We define p + q to be …" gives a type an operation. An instance in Lean is shown like this if the text makes the same one.
-/

namespace Distill.Tests.Instances

open Distill Distill.Set Distill.English

/-! ## Read -/

distill def vector2
  A vector2 consists of integers x and y.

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

/-! ## Written from Lean, and read again -/

open Lean Elab Command Distill.Core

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

end Distill.Tests.Instances
