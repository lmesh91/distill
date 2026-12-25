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

/-! ## A statement that is not understood

Lean has no such theorem then. For the author it is still the same theorem, with the same proof below it, and not an example that somebody
else wrote. -/

run_cmd below header do
  let source := "distill theorem uniqueness\n  Let G be a group. Let e be an identity element of G.\n  Then e = 1.\nproof
  By the definition of group, e = e * 1.\n  Hence e = 1."
  let (trees, messages) ← (← read).check source
  let doc ← liftIO <| Distill.inspectTreesWithMessages trees messages
  let found := doc.declarations.map fun d => (toString d.declName, d.role, d.span.startLine)
  unless found.size == 1 && found[0]!.1 == "uniqueness" && found[0]!.2.1 == "theorem" do throwError "{found}"

end Distill.Tests.ByDefinition
