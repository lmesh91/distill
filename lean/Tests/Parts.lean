import Distill.Course

/-!
# The parts of a proof

Which sentences belong to a direction or a case, from the goals alone, and what Distill says of each of them. The page closes a part and shows
these words in its place, so they have to be what the part is about, and no more than what is known.
-/

namespace Distill.Tests.PartsOfProofs

open Lean Elab Distill Distill.Core Distill.Informalize

/-! ## From the goals alone -/

private partial def shape (p : FoundPart Nat) : String :=
  s!"{p.goal}: {p.first}-{p.last}{if p.isFinished then "" else "…"}{if p.children.isEmpty then "" else s!" {p.children.map shape}"}"

private def step (before after : List Nat) (isInFirst := false) (isHeading := false) : GoalStep Nat := { before, after, isInFirst, isHeading }

private def shapes (steps : Array (GoalStep Nat)) : Array String := (findParts steps).map shape

-- "Suppose Q. Then P. Conversely, suppose P. Then Q."
#guard shapes #[step [0] [1, 2] true, step [1, 2] [2], step [2] [3], step [3] []] == #["1: 0-2", "2: 2-4"]
-- "We show both directions." is above both.
#guard shapes #[step [0] [1, 2], step [1, 2] [2], step [2] []] == #["1: 1-2", "2: 2-3"]
-- The parts can be shown in another order.
#guard shapes #[step [0] [1, 2], step [1, 2] [1], step [1] []] == #["2: 1-2", "1: 2-3"]
-- Cases in the second direction, which is as long as they are.
#guard shapes #[step [0] [1, 2] true, step [1, 2] [2], step [2] [3, 4] true true, step [3, 4] [4], step [4] [4] false true, step [4] []] ==
  #["1: 0-2", "2: 2-6 #[3: 2-4, 4: 4-6]"]
-- "Case 1" begins a part inside of the direction, and does not end the direction.
#guard shapes #[step [0] [1, 2] true, step [1, 2] [2], step [2] [3, 4] true true, step [3, 4] [5, 4], step [5, 4] [4] false true, step [4] []] ==
  #["1: 0-2", "2: 2-6 #[3: 2-4, 4: 4-6]"]
-- "Case 2" also closes what "Case 1" has left. It is in the second case.
#guard shapes #[step [0] [1, 2] true true, step [1, 2] [3, 2], step [3, 2] [4] false true, step [4] []] == #["1: 0-2", "2: 2-4"]
-- "Case 2" of three splits what is left, and the third case is next to it.
#guard shapes #[step [0] [1, 2] true true, step [1, 2] [2], step [2] [3, 4] true true, step [3, 4] [4], step [4] [4] false true, step [4] []] ==
  #["1: 0-2", "3: 2-4", "4: 4-6"]
-- A remark changes no goal, and belongs to the part that it is in.
#guard shapes #[step [0] [1, 2] true, step [1, 2] [1, 2], step [1, 2] [2], step [2] [2], step [2] []] == #["1: 0-3", "2: 3-5"]
-- A part that is not finished says so.
#guard shapes #[step [0] [1, 2] true, step [1, 2] [2], step [2] [3]] == #["1: 0-2", "2: 2-3…"]
-- Mixed parts, and a goal that nothing is about: nobody could say what belongs to what.
#guard shapes #[step [0] [1, 2], step [1, 2] [3, 2], step [3, 2] [3], step [3] []] == #[]
#guard shapes #[step [0] [1, 2] true, step [1, 2] [2]] == #[]
#guard shapes #[step [0] [1], step [1] []] == #[]

/-! ## In words -/

private partial def lines (d : InteractiveDecl) (p : ProofPart) (indent := "") : List String :=
  let said (t : RichText) := String.join (t.toList.map (·.plain))
  let first := (allSteps d.steps).find? (some ·.id == p.steps[0]?)
  let heading := if p.hasHeading then (first.bind (·.englishSource?)).getD "?" ++ " " else ""
  (if p.lead.isEmpty then [] else [indent ++ said p.lead]) ++
    [s!"{indent}{heading}{said p.shown} | {said p.announced} | {p.steps.size}{if p.isFinished then "" else " …"}"] ++
    p.children.toList.flatMap (lines d · (indent ++ "  "))

private def partsIn (source : String) : MetaM (List String) := do
  let state := { Command.mkState (← getEnv) {} (Elab.async.set {} false) with infoState := { enabled := true } }
  let s ← IO.processCommands (Parser.mkInputContext ("open Distill Distill.English\n" ++ source) "parts") {} state
  let doc ← inspectTreesWithMessages s.commandState.infoState.trees.toArray s.commandState.messages
  return doc.declarations.toList.flatMap fun d => d.parts.toList.flatMap (lines d)

private def check (source : String) (wanted : List String) : MetaM Unit := do
  let found ← partsIn source
  unless found == wanted do throwError "{"\n".intercalate found}\n\nis not\n\n{"\n".intercalate wanted}"

private def solution := "there exist positive integers a, b, and c satisfying 2 * a ^ n + 3 * b ^ n = 4 * c ^ n"

-- Putnam 2024 A1, as in `Tests.Putnam2024A1`
run_meta do
  check "distill theorem a1
  Let n be a positive integer. Then there exists positive integers a, b, and c satisfying 2a^n+3b^n=4c^n if and only if n=1.
proof
  Suppose n=1. Let a=1, b=2, and c=2. Then 2a^n+3b^n=4c^n.
  Conversely, suppose there exist positive integers a, b, and c satisfying 2a^n+3b^n=4c^n.
  Suppose for contradiction that n ≥ 2.
  We may assume that gcd(a, b, c) = 1.
  Case 1: n = 2. Then 2a^2+3b^2=4c^2. So 3 divides a and 3 divides c. Then 9 divides 3b^2, so 3 divides b^2, and 3 divides b. This contradicts gcd(a, b, c) = 1.
  Case 2: n ≥ 3. Then b^n is even, so b is even. Then a^n is even, so a is even. Then c^n is even, so c is even. This contradicts gcd(a, b, c) = 1.
"   [
    "We show both directions.",
    s!"If n = 1, then {solution}. | We show that if n = 1, then {solution}. | 3",
    s!"Conversely, if {solution}, then n = 1. | We show that if {solution}, then n = 1. | 13",
    "  Case 1: n = 2. This leads to a contradiction. | We derive a contradiction. | 5",
    "  Case 2: n ≥ 3. This leads to a contradiction. | We derive a contradiction. | 5"]

-- Those words mean what the goals of the two directions are.
open English in
distill theorem first direction
  Let n be a positive integer. If n = 1, then there exist positive integers a, b, and c satisfying 2 * a ^ n + 3 * b ^ n = 4 * c ^ n.
proof
  Suppose n = 1. Let a = 1, b = 2, and c = 2. Then 2a^n + 3b^n = 4c^n.

example : ∀ n : Int, 0 < n → n = 1 → ∃ a b c : Int, 0 < a ∧ 0 < b ∧ 0 < c ∧ 2 * a ^ n.toNat + 3 * b ^ n.toNat = 4 * c ^ n.toNat := @first_direction

-- The author's own sentence is above the directions, so Distill has none to add.
run_meta do
  check "distill theorem own words
  Let n be an integer. Then n = 1 if and only if n + 1 = 2.
proof
  We show both directions.
  Suppose n = 1. Then n + 1 = 2.
  Suppose n + 1 = 2. Then n = 1.
"   [
    "If n = 1, then n + 1 = 2. | We show that if n = 1, then n + 1 = 2. | 2",
    "Conversely, if n + 1 = 2, then n = 1. | We show that if n + 1 = 2, then n = 1. | 2"]

-- One direction is missing. "We show both directions" would hide that.
run_meta do
  check "distill theorem half
  Let n be an integer. Then n = 1 if and only if n + 1 = 2.
proof
  Suppose n = 1. Then n + 1 = 2.
"   []

private def powers := "Let a, b, c, and n be integers with n ≥ 2. Suppose that 2 * a ^ n + 3 * b ^ n = 4 * c ^ n. Suppose that a and b are even and c is odd. Then n = 2."

-- Cases that no heading begins: the part says what the author supposed there, and nothing that follows from it, and begins with that sentence.
run_meta do
  check s!"distill theorem without headings
  {powers}
proof
  If n ≥ 3, then 8 divides a ^ n and 8 divides b ^ n. Hence c ^ n is even, and so c is even. This is a contradiction.
  If n = 2, then n < 3. So n = 2.
"   [
    "If n ≥ 3, then n = 2. | We show that if n ≥ 3, then n = 2. | 3",
    "If n < 3, then n = 2. | We show that if n < 3, then n = 2. | 2"]

-- What an indented case shows
run_meta do
  check s!"distill theorem indented
  {powers}
proof
  Case 1: n ≥ 3.
    Then 8 divides a ^ n and 8 divides b ^ n. Hence c ^ n is even, and so c is even. This is a contradiction.
  Case 2: n = 2.
    Then n < 3.
"   [
    "Case 1: n ≥ 3. Therefore, n = 2. | We show that n = 2. | 1"]

-- A case that leaves something out does not say that it is done.
run_meta do
  check s!"distill theorem indented and not finished
  {powers}
proof
  Case 1: n ≥ 3.
    Proof omitted.
  Case 2: n = 2.
    Then n < 3.
"   [
    "Case 1: n ≥ 3. Therefore, n = 2. | We show that n = 2. | 1 …"]

-- The cases of a split are next to each other, however many there are. "We show all parts" is not what two cases do.
run_meta do
  check "distill theorem three cases
  Let n be an integer. Then 3 divides n^3 - n.
proof
  Case 1: n ≡ 0 (mod 3). Then 3 divides n^3 - n.
  Case 2: n ≡ 1 (mod 3). Then 3 divides n^3 - n.
  Case 3: n ≡ 2 (mod 3). Then 3 divides n^3 - n.
distill theorem two claims
  Let n be an integer. Then n + 0 = n and n * 1 = n.
proof
  Case 1: n is even. Then n + 0 = n. Then n * 1 = n.
  Case 2: n is odd. Then n + 0 = n. Then n * 1 = n.
"   [
    "Case 1: n ≡ 0 (mod 3). Therefore, 3 ∣ n ^ 3 - n. | We show that 3 ∣ n ^ 3 - n. | 2",
    "Case 2: n ≡ 1 (mod 3). Therefore, 3 ∣ n ^ 3 - n. | We show that 3 ∣ n ^ 3 - n. | 2",
    "Case 3: n ≡ 2 (mod 3). Therefore, 3 ∣ n ^ 3 - n. | We show that 3 ∣ n ^ 3 - n. | 2",
    "Case 1: n is even. Therefore, n + 0 = n and n * 1 = n. | We show that n + 0 = n and n * 1 = n. | 3",
    "Case 2: n is odd. Therefore, n + 0 = n and n * 1 = n. | We show that n + 0 = n and n * 1 = n. | 3"]

/-! ## What the cases rest on -/

/-- "Either …", which is recorded with the last case, and whether Lean has read it -/
private def casesIn (source : String) : MetaM (List String) := do
  let state := { Command.mkState (← getEnv) {} (Elab.async.set {} false) with infoState := { enabled := true } }
  let s ← IO.processCommands (Parser.mkInputContext ("open Distill Distill.English\n" ++ source) "cases") {} state
  let doc ← inspectTreesWithMessages s.commandState.infoState.trees.toArray s.commandState.messages
  return doc.declarations.toList.flatMap fun d => (allSteps d.steps).toList.filter (·.kind == .cases) |>.map fun c =>
    (c.englishSource?.getD "") ++ if c.isRead then "" else " (not read)"

private def checkCases (proof : String) (wanted : List String) (statement := "Let m and n be integers with n ≥ 2. Then n = n.") : MetaM Unit := do
  let found ← casesIn s!"distill theorem t\n  {statement}\nproof\n{proof}"
  unless found == wanted do throwError "{found}\nis not\n{wanted}"

run_meta do
  checkCases "  Case 1: n = 2. Then n = n.\n  Case 2: n ≥ 3. Then n = n." ["Either n = 2 or n ≥ 3."]
  checkCases "  Case 1: n = 2. Then n = n.\n  Case 2: n = 3. Then n = n.\n  Case 3: n ≥ 4. Then n = n." ["Either n = 2, n = 3, or n ≥ 4."]
  -- With the steps indented under them, and the first one a negation
  checkCases "  Case 1: n ≠ 2.\n    Then n = n.\n  Case 2: n < 3.\n    Then n = n." ["Either n ≠ 2 or n < 3."]
  -- Cases in a case: each split has its own.
  checkCases "  Case 1: m is even.\n    Then n = n.\n  Case 2: m is odd.\n    Case 1: n = 2.\n      Then n = n.\n    Case 2: n ≥ 3.\n      Then n = n."
    ["Either n = 2 or n ≥ 3.", "Either m is even or m is odd."]
  -- The author has said it, or it says nothing.
  checkCases "  Either n = 2 or n ≥ 3.\n  Case 1: n = 2. Then n = n.\n  Case 2: n ≥ 3. Then n = n." []
  checkCases "  Case 1: n = 2. Then n = n.\n  Case 2: n ≠ 2. Then n = n." []
  -- There is another case, so nothing says that there is none.
  checkCases "  Case 1: n = 2. Then n = n.\n  Case 2: n ≥ 4. Then n = n." []

/-! ## What is said of several objects at once -/

private def saidOf (e : Expr) : MetaM String :=
  withOptions (distill.describesObjects.set · true) do return (← (← Formula.of e).asClaim).source

private def checkSaid (text : String) (wanted : String) : MetaM Unit := do
  let .ok stx := Parser.runParserCategory (← getEnv) `term text | throwError "{text} is no term"
  let e ← Term.TermElabM.run' do instantiateMVars (← Term.elabTermAndSynthesize stx none)
  let said ← saidOf e
  unless said == wanted do throwError "{said}\nis not\n{wanted}"

run_meta
  -- Each of them
  checkSaid "∃ a b : Int, 0 < a ∧ 0 < b ∧ a = b + 1" "there exist positive integers a and b satisfying a = b + 1"
  -- Only one of them: then it is said of this one.
  checkSaid "∃ a b : Int, 0 < a ∧ a = b + 1" "there exist integers a and b such that 0 < a and a = b + 1"
  -- An order between them is about both, and something else than 0 is no adjective.
  checkSaid "∃ a b : Int, 0 < a ∧ 0 < b ∧ a < b ∧ 1 < b" "there exist positive integers a and b such that a < b and 1 < b"
  -- Objects of two kinds
  checkSaid "∃ (a : Int) (b : Nat), 0 < a ∧ 0 < b ∧ a = b" "there exists an integer a such that there exists a natural number b such that 0 < a and 0 < b and a = b"

end Distill.Tests.PartsOfProofs
