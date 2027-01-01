import Tests.RememberedLib

/-!
# What is remembered makes no difference, except in time

Searches are remembered (`Distill/English/Recall.lean`), and what was known after each step of a block (`Distill/English/Resume.lean`). Here documents are
changed as somebody types, forwards and backwards, and after each key everything that Lean says about a document has to be what it says about the same text
that it has never seen: the messages, the English, and the Lean for each step.
-/

namespace Distill.Tests.Remembered

open Lean Elab Command Distill.Informalize

/-- Everything that is said about `document` -/
private def said (name document : String) (isAsync : Bool := false) : CommandElabM String := do
  let state := { Command.mkState (← getEnv) {} (Elab.async.set {} isAsync) with infoState := { enabled := true } }
  let s ← liftIO <| IO.processCommands (Parser.mkInputContext ("open Distill Distill.English\n" ++ document ++ "\n") name) {} state
  let messages ← liftIO <| s.commandState.messages.toList.mapM fun m => return s!"{m.pos.line}:{m.pos.column} {← m.data.toString}"
  let inspection ← liftIO <| inspectTreesWithMessages s.commandState.infoState.trees.toArray s.commandState.messages
  return "\n".intercalate messages ++ "\n" ++ (toJson inspection).pretty


/-- Go through `versions` of one document. -/
private def sameEachTime (name : String) (versions : List String) (isAsync : Bool := false) : CommandElabM Unit := do
  for version in versions, i in [0:versions.length] do
    let remembered ← said name version isAsync
    let anew ← said s!"{name}, number {i}, for the first time" version isAsync
    unless remembered == anew do
      let differs := (remembered.splitOn "\n").zip (anew.splitOn "\n") |>.filter fun (a, b) => a != b
      throwError "[{name}] version {i} is said in another way because of the versions before it:\n{differs.take 6}\n{version}"

/-- `text` with `typed` in the place of `‸`, a few letters at a time, and away again -/
private def typing (text typed : String) (step : Nat := 9) : List String :=
  let whole := typed.toList
  let ends := (List.range (whole.length / step + 1)).map (· * step) ++ [whole.length]
  let at_ (n : Nat) := text.replace "‸" (String.ofList (whole.take n))
  ends.map at_ ++ ends.reverse.map at_

private def cases := "distill lemma Remainders
  For every integer n, n^2 ≡ 0 (mod 4) or n^2 ≡ 1 (mod 4).
proof
  Let n be an integer.
  Case 1: n is even.
    Then n = 2k for some integer k.
    So n^2 = 4k^2.‸
    Hence n^2 ≡ 0 (mod 4).
  Case 2: n is odd.
    Then n = 2k + 1 for some integer k.
    So n^2 = 4(k^2 + k) + 1.
    Hence n^2 ≡ 1 (mod 4).
"

private def claims := "distill theorem Sums
  Let a, b, and c be integers. Suppose that a is odd and b is odd. Then a + b is even, and a * b is odd.
proof
  First we show that a + b is even.
    There exist integers j and k such that a = 2j + 1 and b = 2k + 1.
    Hence a + b = 2(j + k + 1).‸
    Therefore a + b is even.
  We now show that a * b is odd.
    We claim that for any integers x and y, if x is odd and y is odd, then x * y is odd.
      Let x and y be integers. Suppose that x is odd and y is odd.
      Then x = 2m + 1 and y = 2n + 1 for some integers m and n.
      So x * y = 2(2m * n + m + n) + 1.
      Hence x * y is odd.
    Since a is odd and b is odd, a * b is odd.
"

run_cmd
  sameEachTime "cases" (typing cases " Then n^2 is even.")
  sameEachTime "a wrong step" (typing cases " So n^2 = 4k^2 + 1.")
  sameEachTime "claims" (typing claims " Since a is odd, a + 1 is even.")
  sameEachTime "Lean in a block" (typing cases "\n    have : 2 + 2 = 4 := by decide\n    exact foo")
  -- Something above or below the steps is changed.
  sameEachTime "the assumption" [cases, cases.replace "n is even." "n is odd.", cases, cases.replace "4k^2" "4k", cases]
  sameEachTime "a line less" [claims, claims.replace "    Therefore a + b is even.\n" "", claims, claims.replace "    Hence a + b = 2(j + k + 1).‸\n" "", claims]
  sameEachTime "further in" [claims, claims.replace "      Hence x * y" "    Hence x * y", claims, claims.replace "    Therefore" "  Therefore", claims]
  sameEachTime "the end of a block" [cases, cases.replace "    Hence n^2 ≡ 1 (mod 4).\n" "", cases ++ "    This is a contradiction.\n", cases]

/-! What the words mean is above the proof, and the proof is the same text each time. -/

private def about (definition : String) := s!"distill def good number
  An integer n is good if {definition}.
distill lemma It is even
  Let n be an integer. If n is good, then n is even.
proof
  Suppose that n is good.
  First we show that n is even.
    Then n is even.
  Hence n is even.
"

run_cmd
  sameEachTime "what a word means" [about "n = 2 * k for some integer k", about "n = 4 * k for some integer k", about "n = 3 * k for some integer k",
    about "n = 2 * k for some integer k"]
  sameEachTime "a setting" [about "n is even", "set_option maxRecDepth 100\n" ++ about "n is even", "set_option distill.stepSize \"small\"\n" ++ about "n is even", about "n is even"]
  sameEachTime "a lemma" [cases ++ about "n is even", "distill lemma One\n  1 + 1 = 2.\nproof\n  Trivial.\n" ++ about "n is even", about "n is even"]

/-! What an adversarial review found. -/

private def contradicting := "distill lemma X
  Let n be an integer. Suppose n is odd and n is even. Then n^2 is congruent to 1 modulo 4.
proof
  Then n=2k+1 for some integer k.
  Suppose n=2j for some integer j. Then n^2=(2k+1)^2=4k^2+4k+1.
  Then n^2 is congruent to 1 modulo 4.
"

private def belowProof (n : Nat) := s!"distill lemma M
  1 + 1 = 2.
proof
    Then 1 + 1 = 2.
  distill def good number
    An integer n is good if n = {n}.
distill lemma L
  Let n be an integer. If n is good, then n is even.
proof
  Suppose n is good.
  Then n is even.
"

private def inComment (n : Nat) := s!"/-
proof
-/
  distill def good number
    An integer n is good if n = {n}.
distill lemma L
  Let n be an integer. If n is good, then n is even.
proof
  Suppose n is good.
  Then n is even.
"

/-- One claim, inside of nine others and then alone -/
private def nested (n : Nat) : String := Id.run do
  let mut out := "set_option maxRecDepth 36\ndistill lemma D\n  Let a be an integer. If a is even, then a^2 is even.\nproof\n  Suppose a is even.\n"
  let mut space := "  "
  for _ in [0:n] do
    out := out ++ s!"{space}We claim that a^2 is even.\n"
    space := space ++ "  "
  return out ++ s!"{space}Then a^2 is even.\n  Hence a^2 is even.\n"

private def definesMore (n : Nat) := s!"distill lemma M
  1 + 1 = 2.
proof
  let rec go (n : Int) : Prop := n = {n}
  exact rfl
attribute [reducible] m.go
distill lemma L
  Let n be an integer. Suppose m.go n. Then n is even.
proof
  Then n is even.
"

run_cmd
  sameEachTime "a proof that defines something" ([3, 4, 3].map definesMore)
  -- A search that finds nothing leaves nothing behind.
  sameEachTime "facts that contradict each other" [contradicting, contradicting]
  -- The parser knows where a proof ends, and the look of a line does not.
  sameEachTime "a definition with the indentation of a proof" ([3, 4, 3].map belowProof)
  sameEachTime "a proof in a comment" ([3, 4, 3].map inComment)
  sameEachTime "how deep a claim is" ([9, 1, 9].map nested)
  -- Proofs that Lean is still checking
  sameEachTime "at the same time" (isAsync := true) (typing claims " Then a + b = 2(j + k) + 2." 14)

/-! And it does remember. A step is carried out once, as long as nothing changes above it. -/

private def times (name : String) (versions : List String) : CommandElabM Nat := do
  counter.set 0
  for version in versions do discard <| said name version
  counter.get

private def counting := "open Distill.Tests.Remembered\n" ++ cases.replace "    So n^2 = 4k^2." "    counted\n    So n^2 = 4k^2."

run_cmd
  let once ← times "once" [counting]
  let typed ← times "typing below it" (typing counting " Then n^2 is even.")
  unless once > 0 && typed == once do throwError "the step above was carried out {typed} times, and {once} for one version"
  let above ← times "typing above it" (typing (counting.replace "‸" "" |>.replace "some integer k." "some integer k.‸") " So n is even." 20)
  unless above > once do throwError "the step was not carried out again"

end Distill.Tests.Remembered
