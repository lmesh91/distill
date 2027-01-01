import Distill.Course

/-!
# What an explanation of a fact about divisibility says

The steps that a reader needs, each with the facts that it needs and no others. Lean has read every one of them (`recordPassage`).
-/

namespace Distill.Tests.NumberSteps

open Lean Elab Distill Distill.Core Distill.Informalize

/-- The sentences of an explanation, each with what explains it indented below -/
private partial def passage (s : InteractiveStep) (indent := "") : List String :=
  s.englishSource?.toList.map (indent ++ ·) ++ s.children.toList.flatMap (passage · (indent ++ "  "))

/-- What the sentences of a proof leave to the reader, sentence by sentence. -/
private def explanations (source : String) : MetaM (List String) := do
  let state := { Command.mkState (← getEnv) {} (Elab.async.set {} false) with infoState := { enabled := true } }
  let s ← IO.processCommands (Parser.mkInputContext ("open Distill Distill.English\n" ++ source) "steps") {} state
  for m in s.commandState.messages.toList do if m.severity == .error then throwError (← m.data.toString)
  let doc ← inspectTreesWithMessages s.commandState.infoState.trees.toArray s.commandState.messages
  return doc.declarations.toList.flatMap fun d => d.steps.toList.flatMap fun s => s.children.toList.flatMap (passage ·)

private def check (source : String) (wanted : List String) : MetaM Unit := do
  let found ← explanations source
  unless found == wanted do throwError "{"\n".intercalate found}\n\nis not\n\n{"\n".intercalate wanted}"

private def equation := "Let a, b, c, and n be integers with n ≥ 2. Suppose that 2 * a ^ n + 3 * b ^ n = 4 * c ^ n."

-- An equation solved for what the claim is about, and a prime that divides a power
run_meta do
  check s!"distill theorem first
  {equation} Suppose that b is odd. Then a = c.
proof
  Then b ^ n is even, so b is even. This is a contradiction.
"   [
    "Since 2 * a ^ n + 3 * b ^ n = 4 * c ^ n, 3 * b ^ n = 4 * c ^ n - 2 * a ^ n.",
    "So 2 divides 3 * b ^ n and b ^ n is even.",
    "  Because 2 * a ^ n + 3 * b ^ n = 4 * c ^ n, we have that 2 ∣ 3 * b ^ n by arithmetic.",
    "  We show that b ^ n is even.",
    "    Because 2 * a ^ n + 3 * b ^ n = 4 * c ^ n, we have that b ^ n = 2 * (b ^ n / 2) by arithmetic.",
    "    Since b ^ n = 2 * (b ^ n / 2), b ^ n is even by the definition of even.",
    "  Therefore, 2 ∣ 3 * b ^ n and b ^ n is even.",
    "Since b ^ n is even, b is even by Euclid's lemma.",
    "  We use that a prime that divides a power divides its base.",
    "We know that b is even and that b is odd."]

-- A power of an even number. What is known of `c` is not needed, and 4 is enough, where 8 divides `b ^ n` as well.
run_meta do
  check s!"distill theorem second
  {equation} Suppose that n ≥ 3, b is even, and c is odd. Then a = 2 * b.
proof
  We have that a ^ n is even. So a is even.
"   [
    "Since b is even and n ≥ 3, 4 divides b ^ n.",
    "  We use that if $p$ divides $b$ and $k ≤ n$, then $p^k$ divides $b^n$.",
    "Since 2 * a ^ n + 3 * b ^ n = 4 * c ^ n, 2 * a ^ n = 4 * c ^ n - 3 * b ^ n.",
    "So 4 divides 2 * a ^ n and a ^ n is even.",
    "Since a ^ n is even, a is even by Euclid's lemma.",
    "  We use that a prime that divides a power divides its base."]

-- Squares and their remainders. That is true of all numbers, and below the step that uses it.
run_meta do
  check "distill theorem third
  Let a, b, and c be integers with 2 * a ^ 2 + 3 * b ^ 2 = 4 * c ^ 2. Suppose that 3 does not divide a. Then b = c.
proof
  Then 3 divides a. This is a contradiction.
"   [
    "Since 2 * a ^ 2 + 3 * b ^ 2 = 4 * c ^ 2, 3 divides 2 * a ^ 2 - 4 * c ^ 2.",
    "So 3 divides a ^ 2.",
    "  We have that a ^ 2 ≡ 0 (mod 3) or a ^ 2 ≡ 1 (mod 3) by looking at all remainders.",
    "    If a ≡ 0 (mod 3) then a ^ 2 ≡ 0 (mod 3).",
    "    If a ≡ 1 (mod 3) then a ^ 2 ≡ 1 (mod 3).",
    "    If a ≡ 2 (mod 3) then a ^ 2 ≡ 1 (mod 3).",
    "  We have that c ^ 2 ≡ 0 (mod 3) or c ^ 2 ≡ 1 (mod 3) by looking at all remainders.",
    "    If c ≡ 0 (mod 3) then c ^ 2 ≡ 0 (mod 3).",
    "    If c ≡ 1 (mod 3) then c ^ 2 ≡ 1 (mod 3).",
    "    If c ≡ 2 (mod 3) then c ^ 2 ≡ 1 (mod 3).",
    "So 3 divides a by Euclid's lemma.",
    "  We use that a prime that divides a power divides its base.",
    "We know that 3 ∣ a and that ¬3 ∣ a."]

-- Numbers that are known
run_meta do
  check "distill theorem fourth
  Let n be an integer with n = 1. Then there exist integers a and b with 2 * a ^ n = b ^ n.
proof
  Let a = 1 and b = 2. Then 2 * a ^ n = b ^ n.
"   ["Since n = 1, 2 * a ^ n = 2 and b ^ n = 2."]

end Distill.Tests.NumberSteps
