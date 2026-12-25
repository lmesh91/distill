import Tests.CodeViewLib

/-!
# "By the definition of group"

The first exercises of a course. A law is used for certain elements, one half of it at a time, and from either side, and the Lean that Code
view shows for the step checks by itself. What the laws do not say is not "by the definition".
-/

namespace Distill.Tests.ByDefinition

open Lean Elab Command Distill

private def header := "open Distill Distill.Set Distill.English
distill def group
  A group is a set G with a binary operation * and an element 1 such that for all a, b, c ∈ G:
  - (a * b) * c = a * (b * c).
  - a * 1 = a and 1 * a = a.
  - There exists x ∈ G such that x * a = 1 and a * x = 1.
"

/-- The step is accepted, and its Lean checks. -/
private def follows (name proof : String) : Proofs Unit := do
  let found ← (← read).messagesOf proof
  unless found.isEmpty do throwError "[{name}] {found}"
  if let some problem ← codeViewProblem? (← read) proof then throwError "[{name}] {problem}"

private def doesNotFollow (name proof : String) : Proofs Unit := do
  if (← (← read).messagesOf proof).isEmpty then throwError "[{name}] this was accepted"

private def step (setting claim : String) : String :=
  s!"distill theorem t\n  Let G be a group.\n  {setting}\n  Then {claim}.\nproof\n  By the definition of group, {claim}."

run_cmd below header do
  follows "a law" (step "Let a, b, c ∈ G." "(a * b) * c = a * (b * c)")
  follows "from the other side" (step "Let a, b, c ∈ G." "a * (b * c) = (a * b) * c")
  follows "the first half" (step "Let a ∈ G." "a * 1 = a")
  follows "the second half" (step "Let a ∈ G." "1 * a = a")
  follows "a half from the other side" (step "Let a ∈ G." "a = 1 * a")
  follows "both halves" (step "Let a ∈ G." "a * 1 = a and 1 * a = a")
  follows "for a product" (step "Let a, b ∈ G." "(a * b) * 1 = a * b")
  follows "there exists, whole" (step "Let a ∈ G." "there exists x ∈ G such that x * a = 1 and a * x = 1")
  follows "there exists, the first half" (step "Let a ∈ G." "there exists x ∈ G such that x * a = 1")
  follows "there exists, the second half" (step "Let a ∈ G." "there exists x ∈ G such that a * x = 1")
  follows "there exists, from the other side" (step "Let a ∈ G." "there exists x ∈ G such that 1 = x * a")
  follows "one side of what is known" "distill theorem t
  Let G be a group.
  Let b, c ∈ G.
  Suppose that b = 1 * c.
  Then b = c.
proof
  By the definition of group, b = c."
  follows "left cancellation" "distill theorem t
  Let G be a group.
  Let a, b, c ∈ G.
  Suppose that a * b = a * c.
  Then b = c.
proof
  By the definition of group, there exists x ∈ G such that x * a = 1.
  We have b = 1 * b by the definition of group.
  Then b = (x * a) * b.
  Then b = x * (a * b) by the definition of group.
  Then b = x * (a * c).
  Then b = (x * a) * c by the definition of group.
  Then b = 1 * c.
  Hence b = c by the definition of group."
  doesNotFollow "commutativity" (step "Let a, b ∈ G." "a * b = b * a")
  doesNotFollow "an inverse of the wrong element" (step "Let a, b ∈ G." "there exists x ∈ G such that x * a = b")
  doesNotFollow "two laws at once" (step "Let a, b, c ∈ G." "((a * 1) * b) * c = a * (b * c)")
  doesNotFollow "everything is 1" (step "Let a ∈ G." "a = 1")

/-! ## A ring, where a step can have nothing but numerals in it, and an order, where laws have assumptions -/

private def ringAndOrder := "open Distill Distill.Set Distill.English
distill def ring
  A ring is a set R with binary operations + and *, elements 0 and 1 and a unary operation - such that for all a, b, c ∈ R:
  - (a + b) + c = a + (b + c).
  - a + b = b + a.
  - a + 0 = a and 0 + a = a.
  - a + -a = 0.
  - a * 1 = a and 1 * a = a.
  - a * (b + c) = a * b + a * c.
distill def poset
  A poset is a set P with a relation ≤ such that for all a, b, c ∈ P:
  - a ≤ a.
  - If a ≤ b and b ≤ a, then a = b.
  - If a ≤ b and b ≤ c, then a ≤ c.
distill def pointed
  A pointed is a set P with a relation ≤ and an element 0 such that for all a ∈ P:
  - a ≤ 0 if and only if a = 0.
theorem mo {R : Type u} [Ring R] (a : R) : a * 1 = a := (Ring.ringLaw5 a).1
"

run_cmd below ringAndOrder do
  let ring (claim proof : String) := s!"distill theorem t\n  Let R be a ring.\n  Let a, b ∈ R.\n  Then {claim}.\nproof\n  {proof}"
  let poset (above claim : String) := s!"distill theorem t\n  Let P be a poset.\n  Let a, b, c ∈ P.\n{above}  Then {claim}.\nproof\n  By the definition of poset, {claim}."
  for claim in ["0 + 0 = 0", "1 * 1 = 1", "0 + -0 = 0", "1 = 1 * 1"] do
    follows claim (ring claim s!"By the definition of ring, {claim}.")
    follows (claim ++ ", and on") (ring s!"{claim} and a = a" s!"By the definition of ring, {claim}.\n  Hence {claim} and a = a.")
  follows "two facts" (ring "b * 1 = b and a * 1 = a" "By the definition of ring, b * 1 = b.\n  By the definition of ring, a * 1 = a.\n  Hence b * 1 = b and a * 1 = a.")
  follows "two facts by a theorem" (ring "b * 1 = b and a * 1 = a" "By mo, b * 1 = b.\n  By mo, a * 1 = a.\n  Hence b * 1 = b and a * 1 = a.")
  follows "half of a fact" (ring "a * 1 = a" "By the definition of ring, a * 1 = a and 1 * a = a.\n  Hence a * 1 = a.")
  follows "numerals as a reason" ("distill theorem t\n  Let R be a ring.\n  Let a ∈ R.\n  Suppose that 1 = 0.\n  Then a * 1 = a * 0.\nproof\n  We have 1 = 0.\n  Then a * 1 = a * 0.")
  follows "for all" "distill theorem t\n  Let P be a poset.\n  Then for all a ∈ P, a ≤ a.\nproof\n  By the definition of poset, for all a ∈ P, a ≤ a."
  follows "with facts" (poset "  Suppose that a ≤ b and b ≤ c.\n" "a ≤ c")
  follows "with facts, one after the other" (poset "  Suppose that a ≤ b.\n  Suppose that b ≤ c.\n" "a ≤ c")
  follows "both ways" (poset "  Suppose that b ≤ a and a ≤ b.\n" "a = b")
  doesNotFollow "without the facts" (poset "" "a ≤ c")
  let known (fact claim : String) := s!"distill theorem t\n  Let R be a ring.\n  Let a, b ∈ R.\n  Suppose that {fact}.\n  Then {claim}.\nproof\n  By the definition of ring, {claim}."
  follows "what is known, on the right" (known "a = 1 * b" "a = b")
  follows "what is known, turned round" (known "1 * b = a" "a = b")
  follows "what is known, on the left" (known "a = b" "1 * a = b")
  follows "what is known, on the left and turned round" (known "b = a" "1 * a = b")
  doesNotFollow "what is not known" (known "a = b + b" "a = b")
  doesNotFollow "the wrong way round" (poset "  Suppose that a ≤ b.\n" "b ≤ a")
  let distinct := "distill def pair\n  A pair is a set K with a binary operation * and distinct elements 0 and 1 such that for all a ∈ K:\n  - a * 1 = a.\n"
  let pair (claim : String) := s!"distill theorem t\n  Let K be a pair.\n  Then {claim}.\nproof\n  By the definition of pair, {claim}."
  let pairs ← liftM (above (ringAndOrder ++ distinct))
  for claim in ["0 ≠ 1", "1 ≠ 0"] do
    let found ← pairs.messagesOf (pair claim)
    unless found.isEmpty do throwError "{claim}: {found}"
  let pointed (given claim : String) := s!"distill theorem t\n  Let P be a pointed.\n  Let a ∈ P.\n  Suppose that {given}.\n  Then {claim}.\nproof\n  By the definition of pointed, {claim}."
  follows "one side" (pointed "a ≤ 0" "a = 0")
  follows "the other side" (pointed "a = 0" "a ≤ 0")
  follows "the other side, turned round" (pointed "0 = a" "a ≤ 0")
  follows "the whole law, turned round" (pointed "a = a" "a = 0 if and only if a ≤ 0")
  follows "with an assumption that is not needed" (pointed "a = a" "a ≤ 0 if and only if a = 0")
  doesNotFollow "without a side" (pointed "a = a" "a ≤ 0")

/-! ## A statement that is not understood

Lean has no such theorem then. For the author it is still the same theorem, with the same proof below it, and not an example that somebody
else wrote. -/

run_cmd below header do
 for lines in ["Let G be a group. Let e be an identity element of G.\n  Then e = 1.", "Let G be a group.\n  Let e ∈ G.\n  Then 2 ≠ 1.",
     "Let G be a group.\n  Let e ∈ G.\n  Then e + e = e.", "Let G be a group.\n  Let e ∈ G.\n  Suppose that 2 = 1.\n  Then e = 1.",
     "Let G be a group.\n  Let e ∈ G.\n  Then e * f = 1.", "Let G be a group.\n  Let e ∈ G.\n  Then e is nilpotent.", "Let G be a group.\n  Let e ∈ G.\n  Then G."] do
  let source := s!"distill theorem uniqueness\n  {lines}\nproof\n  By the definition of group, e = e * 1.\n  Hence e = 1."
  let (trees, messages) ← (← read).check source
  let doc ← liftIO <| Distill.inspectTreesWithMessages trees messages
  let found := doc.declarations.map fun d => (toString d.declName, d.role, d.span.startLine)
  unless found.size == 1 && found[0]!.1 == "uniqueness" && found[0]!.2.1 == "theorem" do throwError "{lines}\n{found}"

-- `2e` is the start of a number such as `2e5`, so Lean cannot read this to its end. It has no declaration then, and the page has the text itself.
-- `scripts/test-review-browser.py` looks at the page.
run_cmd below header do
  let source := "distill theorem uniqueness\n  Let G be a group.\n  Let e ∈ G.\n  Then e * e = 2e.\nproof\n  By the definition of group, e = e * 1.\n  Hence e = 1."
  let (trees, messages) ← (← read).check source
  let doc ← liftIO <| Distill.inspectTreesWithMessages trees messages
  unless doc.declarations.isEmpty && messages.hasErrors do throwError "{doc.declarations.map (·.englishText)}"

end Distill.Tests.ByDefinition
