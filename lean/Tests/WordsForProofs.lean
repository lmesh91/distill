import Distill.Course

/-!
# Words for a proof, whatever it is about

Below a sentence is what its proof does, in words, and the Lean comes last. Cases, contradictions, objects that exist and theorems have words by themselves. So this
needs nothing from a library: a theorem that Distill has no words for says its own statement, and a concept is called by its name.
-/

namespace Distill.Tests.WordsForProofs

open Lean Elab Distill Distill.Core Distill.Informalize

/-- A concept that no library has described, and what is known of it -/
def Snug (n : Int) : Prop := ∃ k : Int, n = 7 * k + 3
theorem snug_add (m n : Int) (hm : Snug m) (hn : 7 ∣ n) : Snug (m + n) := by
  obtain ⟨a, rfl⟩ := hm; obtain ⟨b, rfl⟩ := hn; exact ⟨a + b, by omega⟩

private partial def passage (s : InteractiveStep) (indent := "") : List String :=
  (indent ++ String.join (s.text.toList.map (·.plain))) :: s.children.toList.flatMap (passage · (indent ++ "  "))

/-- Both as in the command line and as in the editor, where Lean checks proofs beside each other, and nothing may add what belongs to another one. -/
private def check (source : String) (wanted : List String) : MetaM Unit := for isAsync in [false, true] do
  let state := { Command.mkState (← getEnv) {} (Elab.async.set {} isAsync) with infoState := { enabled := true } }
  let s ← IO.processCommands (Parser.mkInputContext ("open Distill Distill.English Distill.Set Distill.Tests.WordsForProofs\n" ++ source) "words") {} state
  for m in s.commandState.messages.toList do if m.severity == .error then throwError (← m.data.toString)
  let doc ← inspectTreesWithMessages s.commandState.infoState.trees.toArray s.commandState.messages
  let found := doc.declarations.toList.flatMap fun d => (d.steps.back?.map (·.children)).getD #[] |>.toList.flatMap (passage ·)
  unless found == wanted do throwError "{if isAsync then "In the editor: " else ""}{"\n".intercalate found}\n\nis not\n\n{"\n".intercalate wanted}"

-- "By routine steps" is two cases here.
run_meta check "distill theorem cases
  Let A, B, and C be sets. Then (A ∩ C) ∪ (B ∩ C) ⊆ C.
proof
  Let x ∈ (A ∩ C) ∪ (B ∩ C).
  Then x ∈ C." [
  "Since x ∈ A ∩ C ∪ B ∩ C, we have that x ∈ C by routine steps.",
  "  Since x ∈ A ∩ C ∪ B ∩ C, we consider two cases.",
  "  In the case where x ∈ A ∩ C:",
  "    Because x ∈ A ∩ C, we have that x ∈ A and x ∈ C.",
  "    We already know that x ∈ C, which is what we needed to show.",
  "  In the case where x ∈ B ∩ C:",
  "    Because x ∈ B ∩ C, we have that x ∈ B and x ∈ C.",
  "    We already know that x ∈ C, which is what we needed to show."]

-- A method has used a theorem. Its name is in the sentence, and what it says is below that. `omega` is no theorem.
run_meta check "distill theorem coprime
  Let a, b, and c be integers with gcd(a, b, c) = 1. Suppose that 3 divides a, 3 divides b, and 3 divides c. Then 1 = 2.
proof
  This is a contradiction." [
  "Since 3 divides a, 3 divides b, 3 divides c, and a, b, and c are coprime, we have a contradiction.",
  "  We use that no number greater than 1 divides all of several coprime numbers."]

-- Nobody has described `Snug` or `snug_add`.
run_meta check "distill theorem unknown
  Let a and b be integers. Suppose that Snug a and 7 divides b. Then Snug (a + b).
proof
  Then Snug (a + b) by snug_add." [
  "Because Snug a and 7 ∣ b, we have that Snug (a + b) by snug add.",
  "  We use this theorem. Let m and n be integers. Suppose that Snug m and 7 ∣ n. Then Snug (m + n)."]

-- A theorem that nobody has proved can be false, and a reader is told.
theorem big (n : Int) (h : n > 3) : n > 100 := by sorry
run_meta check "distill theorem unproved
  Let n be an integer with n > 3. Then n > 100.
proof
  Then n > 100 by big." [
  "Because n > 3, we have that n > 100 by Distill.Tests.WordsForProofs.big.",
  "  We use this theorem, which is not proved yet. Let n be an integer. Suppose that n > 3. Then n > 100."]

/-! ## What can take the place of a sentence -/

private def covered (proof : String) : MetaM Bool := do
  let source := "open Distill Distill.English\ndistill theorem t\n  Let a, b, k, and n be integers. Suppose that a is even and b is even. Suppose n = 2k + 1. Suppose that 4 divides k. Then 1 = 1.\nproof\n  " ++ proof
  let state := { Command.mkState (← getEnv) {} (Elab.async.set {} false) with infoState := { enabled := true } }
  let s ← IO.processCommands (Parser.mkInputContext source "covered") {} state
  for m in s.commandState.messages.toList do if m.severity == .error then throwError (← m.data.toString)
  let doc ← inspectTreesWithMessages s.commandState.infoState.trees.toArray s.commandState.messages
  let some step := doc.declarations[0]?.bind (·.steps[0]?) | throwError "no step"
  if step.children.isEmpty then throwError "nothing explains '{proof}'"
  return step.children.all (·.isCovering)

run_meta do
  for proof in ["Then 4 divides a^2.", "Hence 4 divides a^2.", "Then a^2 is even and b^2 is even.", "Then a^2 is even, so a^4 is even."] do
    unless ← covered proof do throwError "'{proof}' only claims something"
  -- What these say besides their claims would be lost: a name, a step of a calculation, and a reason.
  for proof in ["Then a = 2*m for some integer m, and 4 divides a^2.", "Then a = 2*m for some integer m, and hence 4 divides a^2.",
      "Then n^2 = (2k+1)^2 = 4k^2 + 4k + 1 = 2(2k^2 + 2k) + 1, so n^2 is odd by definition.", "Since a is even, 4 divides a^2.", "Then 4 divides a^2 by divisibility of powers."] do
    if ← covered proof then throwError "'{proof}' says more"

end Distill.Tests.WordsForProofs
