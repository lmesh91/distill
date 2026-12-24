import Tests.CodeViewLib

/-!
# Proofs in the style of homework

Students name numbers while they calculate, say what kind of object something is with "∈ ℤ", and go on
as if an object that exists had been chosen. These proofs have such sentences. Each one has to check
without a warning, and a sentence that does not follow has to fail.
-/

namespace Distill.Tests.HomeworkStyle

open Lean Elab Command Distill Distill.Core

private def header := "open Distill Distill.Set Distill.English
notation \"ℤ\" => Int
distill def threefold
  Let n be an integer.
  We say that n is threefold if there exists k such that n = 3 * k.
distill def swapping
  Let R be a relation on α.
  We say that R is swapping if for every x and y, if R x y then R y x.
distill def linking
  Let R be a relation on α.
  We say that R is linking if for every x, y, and z, if R x y and R y z then R x z.
"

private def messagesOf (proof : String) : CommandElabM (List String) := do
  let cs := { Command.mkState (← getEnv) {} {} with infoState := { enabled := true } }
  let s ← liftIO <| IO.processCommands (Parser.mkInputContext (header ++ proof) "homework.lean") {} cs
  liftIO <| s.commandState.messages.toList.filter (·.severity != .information) |>.mapM (·.toString)

private def accepts (name proof : String) : CommandElabM Unit := do
  let found ← messagesOf proof
  unless found.isEmpty do throwError "[{name}] {found}"
  if let some problem ← codeViewProblem? header (proof.replace "distill example" "distill theorem example of this") then
    throwError "[{name}] its Lean does not check: {problem}"

private def rejects (name proof why : String) : CommandElabM Unit := do
  let found ← messagesOf proof
  unless found.any fun m => (m.splitOn why).length > 1 do throwError "[{name}] should say '{why}': {found}"

run_cmd do
  accepts "names in a calculation" "distill example
  Suppose m, n ∈ ℤ.
  If m and n are threefold, then m + n is threefold.
proof
  Suppose m, n ∈ ℤ are threefold.
  Then m = 3 * a for some a ∈ ℤ, and n = 3 * b for some b ∈ ℤ, by definition of a threefold number.
  Thus m + n = 3 * a + 3 * b = 3 * (a + b) = 3 * c where c = a + b ∈ ℤ.
  Therefore m + n is threefold, by definition of a threefold number."
  accepts "letting" "distill example
  If m ∈ ℤ and m is threefold, then m * m is threefold.
proof
  Suppose m is threefold.
  Then for some a ∈ ℤ, m = 3 * a by definition.
  Letting b = 3 * a * a we see that m * m = 3 * b and b ∈ ℤ.
  Therefore m * m is threefold."
  accepts "both directions" "distill example
  Suppose n ∈ ℤ.
  Then n is threefold if and only if n + 3 is threefold.
proof
  Suppose n ∈ ℤ is threefold.
  Then n = 3 * a for some integer a by definition.
  Let b = a + 1 ∈ ℤ.
  Then n + 3 = 3 * b, so n + 3 is threefold by definition.
  Conversely, we must show that n is threefold if n + 3 is threefold.
  Suppose n + 3 is threefold.
  Then n + 3 = 3 * k for some integer k by definition.
  Then n = 3 * (k - 1).
  Therefore n is threefold by definition."
  accepts "the previous relations" "distill example
  Suppose R is a swapping and linking relation on α, and there is an element c of α such that for every x, R c x.
  Then for every x, R x x.
proof
  Suppose that x is an arbitrary element of α.
  Then R c x.
  Because R is swapping, R x c is true.
  Because R is linking, and the previous two relations are true, R x x is true."
  accepts "the same argument" "distill example
  Given sets A, B, and C of elements of α, (A ∩ C) ∪ (B ∩ C) ⊆ C.
proof
  Suppose that x ∈ (A ∩ C) ∪ (B ∩ C).
  Then either x ∈ A ∩ C or x ∈ B ∩ C.
  If x ∈ A ∩ C, then x ∈ A and x ∈ C.
  Then x ∈ C.
  The same argument applies if x ∈ B ∩ C."
  accepts "remainders" "distill example
  Suppose n ∈ ℤ.
  Then n is threefold or n - 1 is threefold or n - 2 is threefold.
proof
  By the division algorithm, n = 3 * q + r for some integers q and r, with 0 ≤ r and r < 3.
  Then r = 0 or r = 1 or r = 2.
  Case 1: Suppose r = 0.
    Then n = 3 * q.
    Therefore n is threefold by definition.
  Case 2: Suppose r = 1.
    Then n - 1 = 3 * q.
    Therefore n - 1 is threefold by definition.
  Case 3: Suppose r = 2.
    Then n - 2 = 3 * q.
    Therefore n - 2 is threefold by definition."

run_cmd do
  rejects "a wrong calculation" "distill example
  Suppose m ∈ ℤ is threefold.
  Then m + 1 is threefold.
proof
  Then m = 3 * a for some a ∈ ℤ by definition.
  Let b = a + 1 ∈ ℤ.
  Then m + 1 = 3 * b." "cannot see that this follows"
  rejects "a case that is not there" "distill example
  Suppose P ∨ Q.
  Then Q ∨ P.
proof
  If P, then Q ∨ P.
  The same argument applies if R." "R"
  rejects "too few facts" "distill example
  Then 1 = 1.
proof
  Because the previous two facts are true, 1 = 1." "there are not 2 facts before this"

end Distill.Tests.HomeworkStyle
