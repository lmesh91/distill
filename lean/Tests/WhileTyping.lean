import Distill.Course

/-!
# Proofs as people type them

What an author (Logan, after a whole workshop) and testers who had not seen the guide wrote from their heads: proofs that stop in the middle, cases that nobody announced,
sentences with a word too many. What is right has to be accepted, and for the rest it matters what is said, since that is all that a beginner has.
Each document has the messages that belong to it, by line, and no others.
-/

namespace Distill.Tests.WhileTyping

open Lean Elab Command

private def header := "open Distill Distill.English
distill def triple
  Let x, y, and z be integers.
  We say that x, y, and z form a triple if x^2+y^2=z^2 and there exists no integer w such that w>1 and w|x and w|y and w|z.
distill lemma Remainders
  For every integer n, n^2 ≡ 0 (mod 4) or n^2 ≡ 1 (mod 4).
proof
  sorry
distill lemma Even squares
  Let n be an integer. If n is even, then n^2 is even.
proof
  sorry
"

/-- `expected`: the line of each message, counted from the first line of `document`, and what it says -/
private def reads (name document : String) (expected : List (Nat × String) := []) : CommandElabM Unit := do
  let state := { Command.mkState (← getEnv) {} (Elab.async.set {} true) with infoState := { enabled := true } }
  let before := (header.splitOn "\n").length - 1
  let s ← liftIO <| IO.processCommands (Parser.mkInputContext (header ++ document ++ "\n") name) {} state
  let found ← liftIO <| s.commandState.messages.toList.filterMapM fun m => do
    if m.severity == .information || m.pos.line ≤ before then return none
    let said ← m.data.toString
    if (said.splitOn "declaration uses").length > 1 then return none
    return some (m.pos.line - before, said)
  unless found.length == expected.length && (found.zip expected).all fun ((line, said), (line', why)) => line == line' && (said.splitOn why).length > 1 do
    throwError "[{name}] expected {expected}, and got {found}"

run_cmd
  reads "cases of what is known" "distill lemma a
  Let a, b, and c be integers. Suppose that a, b, and c form a triple.
  Suppose that (a is odd and b is even) or (a is even and b is odd). Then a + b is odd.
proof
  Case 1: a is odd and b is even.
    Then a = 2k + 1 and b = 2m for some integers k and m.
    So a + b = 2(k + m) + 1.
  Case 2: a is even and b is odd.
    Then a = 2k and b = 2m + 1 for some integers k and m.
    So a + b = 2(k + m) + 1."
  reads "suppose one of the cases" "distill lemma a
  Let n be an integer. Suppose that n is odd. Then n^2 ≡ 1 (mod 4).
proof
  By Remainders, n^2 ≡ 0 (mod 4) or n^2 ≡ 1 (mod 4).
  Suppose that n^2 ≡ 0 (mod 4).
  Then n^2 = 4k for some integer k by the definition of congruence.
  We have n = 2m + 1 for some integer m.
  Then n^2 = 4(m^2 + m) + 1.
  This is a contradiction."
  reads "a case inside of a case" "distill lemma a
  Let n be an integer. Then n^2 + n is even.
proof
  Case 1: n is even.
    Then n = 2k for some integer k.
    Hence n^2 + n = 2(2k^2 + k).
    Case 2: n is odd." [(7, "written as a part of Case 1")]
  reads "cases of what is refuted" "distill lemma a
  Let a and b be integers. Suppose that a is odd and b is even. Then it is not true that a and b are odd or a and b are even.
proof
  Case 1: a and b are odd.
    This is a contradiction.
  Case 2: a and b are even.
    This is a contradiction.
  Hence it is not true that a and b are odd or a and b are even."

run_cmd
  reads "two letters changed places" "distill lemma a
  Let a, b, and c be integers. Suppose that a, b, and c form a triple. Then b, a, and c form a triple.
proof
  By definition, b, a, and c form a triple."
  reads "without loss of generality, by hand" "distill lemma a
  Let a, b, and c be integers. Suppose that a, b, and c form a triple.
  Suppose that (a is odd and b is even) or (a is even and b is odd). Then c is odd.
proof
  We claim that for any integers x, y, and z, if x, y, and z form a triple, x is even, and y is odd, z is odd.
    sorry
  We claim that if a is even and b is odd, then c is odd.
    Suppose that a is even and b is odd.
    Hence c is odd.
  We claim that if a is odd and b is even, then c is odd.
    Suppose that a is odd and b is even.
    Then b, a, and c form a triple.
    Hence c is odd.
  Hence c is odd."
  reads "one reason for a list" "distill lemma a
  Let a, b, and c be integers. Suppose that a, b, and c are even. Then a, b, and c do not form a triple.
proof
  Since a, b, and c are even, 2|a, 2|b, and 2|c.
  Hence there exists an integer d>1 such that d|a, d|b, and d|c.
  Therefore a, b, and c do not form a triple."
  reads "congruence" "distill lemma a
  Let n be an integer. Suppose that n^2 ≡ 0 (mod 4). Then n^2 is even.
proof
  By definition of congruence, n^2 = 4k for some integer k.
  Hence n^2 = 2(2k)."
  reads "by definition, from three facts" "distill lemma a
  Let a, j, k, b, c be integers. Suppose that a^2 = 4j+1, b^2=4k+1, and a^2+b^2=c^2. Then c^2 ≡ 2 (mod 4).
proof
  Hence c^2 ≡ 2 (mod 4) by definition."
  reads "the contrapositive of a lemma" "distill lemma a
  Let n be an integer. Suppose that n^2 is odd. Then n is odd.
proof
  By contrapositive, suppose that n is even.
  Since n is even, by Even squares, n^2 is even."
  reads "the contrapositive, and nothing else" "distill lemma a
  Let n be an integer. Suppose that n^2 is even. Then n is even.
proof
  By contrapositive.
  Suppose n is odd.
  Then n = 2k + 1 for some integer k.
  So n^2 = 2(2k^2+2k)+1, which is odd."

run_cmd
  reads "a claim on the way" "distill lemma a
  Let a, b, c be integers. If a | b and a | c then a | b + c.
proof
  Suppose a | b and a | c.
  We claim that b + c = a(k + m) for some integers k and m.
  We have b = ak and c = am for some integers k and m.
  Then b + c = ak + am = a(k+m). Hence b + c = a(k+m) for some integers k and m.
  This proves the claim.
  Hence a | b + c."
  reads "an induction that ends with a chain" "distill lemma a
  For every natural number n, 2^n > n.
proof
  We use induction on n.
  Base case: n = 0. Then 2^0 = 1 > 0.
  Inductive step: Suppose 2^k > k.
  So 2^k >= k + 1.
  Then 2^(k+1) = 2 * 2^k >= 2(k + 1) > k + 1."
  reads "one part is enough" "distill lemma a
  Let A, B, and C be sets. Then A ∩ (B ∪ C) ⊆ (A ∩ B) ∪ (A ∩ C).
proof
  Let x ∈ A ∩ (B ∪ C).
  Then x ∈ A and x is in B or C.
  Case 1: x ∈ B.
    Then x ∈ A ∩ B.
  Case 2: x ∈ C.
    Then x ∈ A ∩ C.
    So we are done."
  reads "stopped before the cases" "distill lemma a
  Let A, B, and C be sets. Then A ∩ (B ∪ C) ⊆ (A ∩ B) ∪ (A ∩ C).
proof
  Let x ∈ A ∩ (B ∪ C).
  Then x ∈ A and x is in B or C." [(5, "This proof is not finished")]

run_cmd
  reads "one letter for two numbers" "distill lemma a
  Let a and b be integers. Suppose that a and b are even. Then a + b is even.
proof
  Then a = 2k and b = 2k for some integer k.
  Hence a + b = 2(2k)." [(4, "Give the objects different names")]
  reads "no full stop" "distill lemma a
  Let n be an integer. Suppose that n is odd. Then n^2 is odd.
proof
  Then n = 2k + 1 for some integer k
  So n^2 = 2(2k^2+2k)+1." [(4, "full stop")]
  reads "no comma" "distill lemma a
  Let n be an integer. Suppose that n is odd. Then n^2 is odd.
proof
  Then n = 2k + 1 for some integer k.
  So n^2 = 2(2k^2+2k)+1 which is odd." [(5, "So n^2 = 2(2k^2+2k)+1, which is odd.")]
  reads "which link" "distill lemma a
  Let n and k be integers. Suppose that n = 2k. Then n^2 is even.
proof
  Then n^2 = 4k^2 = 2(k^2) = 2k^2." [(4, "'4 * k ^ 2 = 2 * k ^ 2' follows")]
  reads "which part" "distill lemma a
  Let a and b be integers. Suppose that a is even. Then a^2 is even.
proof
  Then a is not odd and b^2 is even." [(4, "'b ^ 2' is even follows")]
  reads "nothing to introduce" "distill lemma a
  Let c be an integer. Suppose that c is odd. Then c^2 is odd.
proof
  Let x be an integer." [(4, "To show something for every 'x' on the way there")]
  reads "This is odd" "distill lemma a
  Let n be an integer. Suppose that n^2 is even. Then n is even.
proof
  Suppose, for contradiction, that n is odd.
  This is odd, which contradicts that n^2 is even." [(5, "Say what is meant")]
  reads "stopped before the exercise" "distill lemma a
  Let R be a relation on ℤ. Suppose for all x and y, if x R y, then y R x. Suppose for all x, y, and z, if x R y and y R z, then x R z.
  Then for all x and y, if x R y, then x R x.
proof
  Let x and y be integers. Suppose x R y.
  Then x R y." [(6, "is left to show that 'R x x'")]
  reads "the goal once more" "distill lemma a
  Let P and Q be propositions. Suppose if P, then Q. Then if not Q, then not P.
proof
  Hence if not Q, then not P."
  reads "contradiction is no number" "distill lemma a
  Let n be an integer. Suppose n > 3. Then n ≠ 1.
proof
  Suppose n = 1. Then n = 1 * k for some integer k, contradiction."
  for word in ["absurd", "impossible", "done"] do
    reads "a word is no integer" s!"distill lemma a
  Let n be an integer. Suppose n > 3. Then n ≠ 1.
proof
  Suppose n = 1. Then n = 1 * k for some integer k, {word}." [(4, s!"', {word}' cannot be read here")]
  reads "both halves of an intersection" "distill lemma a
  Let A, B, and C be sets. Suppose A ⊆ B. Then A ∩ C ⊆ B ∩ C.
proof
  Let x ∈ A ∩ C. Then x ∈ B. Then x ∈ C."
  reads "one half of an intersection" "distill lemma a
  Let A, B, and C be sets. Suppose A ⊆ B. Then A ∩ C ⊆ B ∩ C.
proof
  Let x ∈ A ∩ C. Then x ∈ B." [(4, "it is left to show that 'x ∈ B ∩ C'")]
  reads "what was known all along" "distill lemma a
  Let n be an integer. Suppose that for every integer m, if m^2 is even, then m is even. Suppose n^2 is even. Then n is even.
proof
  Then for every integer m, if m^2 is even, then m is even." [(4, "it is left to show that 'n' is even")]
  for said in ["n is sixy if n = 6k for some integer k.", "n is called sixy if n = 6k for some integer k.", "We say that n is sixy if n = 6k for some integer k."] do
    reads "a definition" s!"distill def sixy
  Let n be an integer.
  {said}

distill lemma a
  Let n be an integer. Suppose n is sixy. Then n is even.
proof
  Since n is sixy, n = 6k for some integer k by definition.
  Then n = 2(3k)."
  reads "half a definition" "distill def sixy
  Let n be an integer.
  n is sixy" [(3, "something is missing after 'n is sixy'")]
  reads "no definition" "distill def sixy
  Let n be an integer." [(2, "what is defined is missing here")]
  reads "the same in the words of the definition" "distill def right triple
  Let a, b, and c be integers.
  a, b, and c form a right triple if a^2 + b^2 = c^2.

distill lemma a
  Let a, b, and c be integers. Suppose a, b, and c form a right triple. Then b, a, and c form a right triple.
proof
  Since a, b, and c form a right triple, a^2 + b^2 = c^2 by definition.
  Hence b^2 + a^2 = c^2.
  Therefore b, a, and c form a right triple."
  reads "steps under an announcement" "distill lemma a
  Let A and B be sets. Then A ∩ B = B ∩ A.
proof
  We show both inclusions.
    Let x ∈ A ∩ B. Then x ∈ B and x ∈ A.
    Let x ∈ B ∩ A. Then x ∈ A and x ∈ B."
  reads "one part of them" "distill lemma a
  Let A and B be sets. Then A ∩ B = B ∩ A.
proof
  We show both inclusions.
    Let x ∈ A ∩ B. Then x ∈ B and x ∈ A." [(4, "it is left to show that 'B ∩ A ⊆ A ∩ B'")]
  reads "a case that goes on under its line" "distill lemma a
  Let n be an integer. Then n^2 + n is even.
proof
  Case 1: n is even.
    Then n = 2k for some integer k.
    So n^2 + n = 2(2k^2 + k).
  Case 2: n is odd. Then n = 2k + 1 for some integer k.
    So n^2 + n = 2(2k^2 + 3k + 1)."
  let powers := "distill lemma a
  Let n be a natural number. Then 2^n > n.
proof
  We use induction on n.
  Base case: 2^0 = 1 > 0.
  Suppose 2^k > k for some natural number k.
  Then 2^(k+1) = 2 * 2^k ≥ 2 * (k + 1) > k + 1.
"
  reads "the claim for all numbers at the end" (powers ++ "  By induction, 2^n > n for all n.")
  reads "another claim at the end" (powers ++ "  By induction, 2^n > n + 1 for all n.") [(8, "does not follow")]
  reads "an assumption left out at the end" "distill lemma a
  Let n be a natural number. Suppose n > 3. Then n > 2.
proof
  Then n > 2.
  Hence n > 2 for all n." [(5, "does not follow")]
  reads "a definition with a noun" "distill def multiple of six
  An integer n is a multiple of six if n = 6k for some integer k.
distill lemma b
  Let n be a multiple of six. Then n is even.
proof
  Then n = 6k for some integer k. Hence n = 2(3k)."
  reads "a letter too few" "distill lemma a
  Let n be an integer. Supose n is even. Then n + 2 is even.
proof
  sorry" [(2, "Did you mean 'Suppose'?")]
  reads "another word" "distill def even
  Let n be an integer.
  n is even only if n = 4." [(1, "and not 'only if'")]
  for (said, why) in [("n is really even if n = 4", "'really' would be a part of the word"), ("n is even and good if n = 4", "'even and good'"),
      ("n is even or odd if n = 4", "'even or odd'"), ("n is positive and good if n = 4", "has a meaning already"), ("n is clearly even if n = 4", "'clearly even'"),
      ("n can be even if n = 4", "'can be even'"), ("n is evenly even if n = 4", "make it the title")] do
    reads "another word" s!"distill def evn
  Let n be an integer.
  {said}." [(1, why)]
  reads "a longer word that the title names" "distill def evenly even
  Let n be an integer.
  n is evenly even if n = 4k for some integer k."
  reads "a word about two objects" "distill def prime to another number
  Let m and n be integers.
  m is prime to n if m = n."
  reads "a known word about two objects" "distill def close
  Let m and n be integers.
  m is clearly divisible by n if m = n." [(1, "'clearly divisible by'")]
  for said in ["n clearly is even if n = 4", "n always is even if n = 4"] do
    reads "a word before the verb" s!"distill def close
  Let n be an integer.
  {said}." [(1, "has a meaning already")]
  reads "a title with accents" "distill def naïvely even
  Let n be an integer.
  n is naïvely even if n = 4."
  reads "a comment is no title" "/-- When a number is even and good -/
distill def D
  Let n be an integer.
  n is even and good if n = 4." [(1, "'even and good'")]
  reads "a small word more" "distill def close
  Let m and n be integers.
  m is even for n if m = n." [(1, "'even for'")]
  reads "a divisor of" "distill def proper divisor
  Let m and n be integers.
  m is a proper divisor of n if m ∣ n and m < n."
  reads "a known verb" "distill def close
  Let m and n be integers.
  m clearly divides n if m = n." [(1, "'clearly divides'")]
  reads "a phrase has no title" "distill phrase
  Let n be an integer.
  We say that n is even and good if n = 4." [(3, "in quotation marks")]
  for title in ["evenly even", "evenly-even", "evenlyEven", "evenly even numbers"] do
    reads "the title in other forms" s!"distill def {title}
  Let n be an integer.
  n is an evenly even number if n = 4k for some integer k."
  reads "precisely if" "distill def fourish
  Let n be an integer.
  n is fourish precisely if n = 4k for some integer k."
  reads "a set called A" "distill def small
  Let A be a set of integers.
  A is small if A = ∅."
  reads "steps under the contrapositive" "distill lemma a
  Let n be an integer. If n^2 is even, then n is even.
proof
  We prove the contrapositive.
    Suppose n is odd. Then n = 2k + 1 for some integer k.
    Then n^2 = 2(2k^2 + 2k) + 1, so n^2 is odd."
  reads "sums with dots" "distill lemma a
  1 + 2 + ... + n = n(n+1)/2 for every natural number n.
proof
  sorry" [(2, "does not read sums and lists with dots yet")]

end Distill.Tests.WhileTyping
