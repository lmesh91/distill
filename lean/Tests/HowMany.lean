import Distill.Course
import Tests.CodeViewLib

/-!
"Exactly one of", "but not both", "neither a nor b", and "n is 0": what Lean understands, and that it can be shown. Also that an `x` which only
becomes an integer inside of "there is an integer k with x = k" is asked about.
-/

namespace Distill.Tests.HowMany

open Distill Distill.Set Distill.English Lean Elab Command

/-- What Lean understands of a statement in English, or what is wrong with it -/
def understood (said : String) : CommandElabM String := do
  let source := s!"distill theorem said\n  {said}\nproof\n  Proof omitted.\n"
  let .ok stx := Parser.runParserCategory (← getEnv) `command source | return "error: it cannot be read"
  let saved ← get
  modify ({ · with messages := {} })
  try
    withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) <| elabCommand stx
    for m in (← get).messages.toList do
      let text ← m.data.toString
      if text.startsWith "This proof is omitted" || text.startsWith "declaration uses" then continue
      return s!"{if m.severity == .error then "error" else "asked"}: {text}"
    let some info := (← getEnv).find? ((← getCurrNamespace) ++ `said) | return "no theorem"
    return (toString (← liftTermElabM <| Meta.ppExpr info.type)).replace "\n" " "
  finally set saved

run_cmd do
  for (said, wanted) in [
      ("Let m and n be integers. Then m is even or n is even, but not both.", "(Even m ∨ Even n) ∧ ¬(Even m ∧ Even n)"),
      ("Let n be an integer. Then n is even or odd, but not both.", "(Even n ∨ Odd n) ∧ ¬(Even n ∧ Odd n)"),
      ("Let n be an integer. Then either n is even or n is odd, but not both.", "(Even n ∨ Odd n) ∧ ¬(Even n ∧ Odd n)"),
      ("Let m and n be integers. If m or n is even, but not both, then m + n is odd.", "(Even m ∨ Even n) ∧ ¬(Even m ∧ Even n) → Odd (m + n)"),
      ("Either P or Q, but not both.", "(P ∨ Q) ∧ ¬(P ∧ Q)"),
      ("Exactly one of P and Q is true.", "(P ∨ Q) ∧ ¬(P ∧ Q)"),
      ("At least one of P and Q holds.", "P ∨ Q"),
      ("At most one of P and Q holds.", "¬(P ∧ Q)"),
      ("Not both P and Q are true.", "¬(P ∧ Q)"),
      ("Let x be an integer. Then exactly one of x < 0, x = 0 and x > 0 holds.",
        "(x < 0 ∨ x = 0 ∨ x > 0) ∧ ¬(x < 0 ∧ x = 0) ∧ ¬(x < 0 ∧ x > 0) ∧ ¬(x = 0 ∧ x > 0)"),
      ("Let m and n be integers. If m + n is odd, then exactly one of m and n is even.", "Odd (m + n) → (Even m ∨ Even n) ∧ ¬(Even m ∧ Even n)"),
      ("Let a and b be integers. If a * b ≠ 0, then neither a nor b is 0.", "a * b ≠ 0 → ¬a = 0 ∧ ¬b = 0"),
      ("Let a and b be integers. If a * b = 0, then a or b is 0.", "a * b = 0 → a = 0 ∨ b = 0"),
      ("Let a and b be integers. If a and b are not both 0, then a^2 + b^2 > 0.", "¬(a = 0 ∧ b = 0) → a ^ 2 + b ^ 2 > 0"),
      ("Let n be an integer. Then n % 2 is 0 or 1.", "n % 2 = 0 ∨ n % 2 = 1"),
      -- Two things that each have an object of their own
      ("Let n be an integer. Then n = 2 * k for some integer k or n = 2 * k + 1 for some integer k.", "(∃ k, n = 2 * k) ∨ ∃ k, n = 2 * k + 1"),
      ("Let n be an integer. If n = 2 * a for some integer a and n = 2 * b + 1 for some integer b, then n = 5.",
        "((∃ a, n = 2 * a) ∧ ∃ b, n = 2 * b + 1) → n = 5"),
      ("Let n be an integer. If n = 2 * a for some integer a and a is odd, then n is even.", "(∃ a, n = 2 * a ∧ Odd a) → Even n"),
      ("Let n be an integer. Then n = 3 * k for some integer k, n = 3 * k + 1 for some integer k, or n = 3 * k + 2 for some integer k.",
        "(∃ k, n = 3 * k) ∨ (∃ k, n = 3 * k + 1) ∨ ∃ k, n = 3 * k + 2"),
      ("Let n be an integer. Then n = 2 * k for some integer k or n is odd, but not both.", "((∃ k, n = 2 * k) ∨ Odd n) ∧ ¬((∃ k, n = 2 * k) ∧ Odd n)"),
      ("Let n be an integer. If n = 2 * a for some integer a and n is even or n is odd, then n > 0.", "error"),
      -- "for some k" changes nothing about what belongs together.
      ("Let n be an integer. Then n is odd if and only if n = 2 * k + 1 for some integer k or n = 4 * k for some integer k.",
        "Odd n ↔ (∃ k, n = 2 * k + 1) ∨ ∃ k, n = 4 * k"),
      ("Let n be an integer. Then n > 0 implies n = 2 * k for some integer k or n is odd.", "n > 0 → (∃ k, n = 2 * k) ∨ Odd n"),
      ("Let n be an integer. Then n > 0 if n = 2 * k for some integer k and n is odd.", "(∃ k, n = 2 * k) ∧ Odd n → n > 0"),
      ("Let n be an integer. Then n = 2 * k for some integer k and n > 0 if and only if n is even.", "(∃ k, n = 2 * k) ∧ n > 0 ↔ Even n"),
      ("Let n be an integer. Then n is even if and only if n = 2 * k for some integer k, n = 3 * k for some integer k, or n = 5 * k for some integer k.",
        "Even n ↔ (∃ k, n = 2 * k) ∨ (∃ k, n = 3 * k) ∨ ∃ k, n = 5 * k"),
      ("Let n be an integer. Then n is even if and only if n = 2 * k for some integer k, and n is not odd.", "error"),
      ("Let n be an integer. Then n is even, or n = 2 * k + 1 for some integer k and n is not even.", "error"),
      ("Let n be an integer. Then n is even, and n = 2 * k for some integer k or n = 0.", "error"),
      ("Let n be an integer. Then n is even, or n = 2 * k + 1 for some integer k, and n is not even.", "error"),
      ("Let a and b be integers. If a is even or a = 2 * k for some integer k and b is odd, then b = 4.", "error"),
      -- There can be another `k` for each of them.
      ("At most one of 2 and 4 is 2 * k for some integer k.", "error"),
      ("Every even integer is 2 * k for some integer k.", "error"),
      ("No integer is 2 * k for some integer k.", "error"),
      ("Let m and n be integers. If neither m nor n is 2 * k for some integer k, then m * n is odd.", "error"),
      ("Let m and n be integers. If exactly one of m and n is 2 * k for some integer k, then m + n is odd.", "error"),
      ("Let m and n be integers. If m and n are 2 * k for some integer k, then m + n is even.", "error"),
      ("Let n be an integer. If n is not 2 * k for some integer k, then n is odd.", "error"),
      ("Let n be an integer. If n is not equal to 2 * k for some integer k, then n is odd.", "error"),
      ("For every even integer n, n is 2 * k for some integer k.", "∀ (n : Int), Even n → ∃ k, n = 2 * k"),
      ("Let m and n be integers. If m and n equal 2 * k for some integer k, then m = n.", "error"),
      ("Let m and n be integers. If m or n is equal to 2 * k for some integer k, then m * n is even.", "(∃ k, m = 2 * k ∨ n = 2 * k) → Even (m * n)"),
      ("Let A be a set of integers. Then every x ∈ A satisfies x ≤ k for some integer k.", "error"),
      ("Every integer x satisfies x = c for some integer c.", "error"),
      -- `n` is no second object in "for some integer k and n > 0".
      ("Let n be an integer. Then n = 4 * k for some integer k and n > 0.", "(∃ k, n = 4 * k) ∧ n > 0"),
      ("Let n be an integer. Then n = a + b for some integers a and b > 0.", "∃ a b, a > 0 ∧ b > 0 ∧ n = a + b"),
      ("Let a and b be integers. If a = 0 and b = 1, then a and b are neither 0 nor 1.", "a = 0 ∧ b = 1 → (¬a = 0 ∧ ¬b = 0) ∧ ¬a = 1 ∧ ¬b = 1"),
      ("Let a and b be integers. Then a and b are neither even nor positive.", "(¬Even a ∧ ¬Even b) ∧ ¬0 < a ∧ ¬0 < b"),
      ("Let A and B be sets of integers. Then A and B are neither disjoint nor empty.", "¬Disjoint A B ∧ ¬A = ∅ ∧ ¬B = ∅"),
      -- What `y` is has to be said, and also what is meant if the sentence goes on.
      ("Let n be an integer. Then n > 0 if and only if n = x + y for some integer x and y > 0.", "error"),
      ("Let n be an integer. If it is not the case that n = x + y for some integer x and y > 0, then n = 7.", "error"),
      ("For every integer n, n = 4 * k for some integer k and n > 0.", "(∃ k, n = 4 * k) ∧ n > 0"),
      ("Let A be a set of integers. Then every x ∈ A satisfies x ≤ k for some integer k, and 0 ∈ A.", "error"),
      ("Let A be a set of integers. Then every x ∈ A satisfies x ≤ k for some integer k and 0 ∈ A.", "error"),
      ("Let A be a set of integers. Then every x ∈ A satisfies x ≤ k for some integer k or A = ∅.", "error"),
      ("Let A be a set of integers. Then every x ∈ A satisfies x ≤ k for some integer k if and only if A = ∅.", "error"),
      ("Let n be an integer. Then n = 2 * k for some integer k if and only if n is even.", "(∃ k, n = 2 * k) ↔ Even n"),
      ("Let n be an integer. Then n = 2 * k for some integer k implies n is even.", "(∃ k, n = 2 * k) → Even n"),
      ("Let n be an integer. Then n = 2 * k for some integer k if and only if k > 3.", "error"),
      ("Let n be an integer. Then n > 0, and n = 2 * k for some integer k implies n is even.", "error"),
      ("Let n be an integer. Then n > 0, or n = 2 * k for some integer k if and only if n is even.", "error"),
      ("Let n be an integer. Then n = 2 * k for some integer k if and only if n is even, and n > 0.", "error"),
      ("Let n be an integer. Then n = 2 * k for some integer k implies n is even, and n > 0.", "error"),
      ("Let n be an integer. Then n = 2 * k for some integer k if n is even, or n > 0.", "error"),
      ("Let n be an integer. Then n is 0 or positive.", "n = 0 ∨ 0 < n"),
      ("Let m be an integer. Then m is divisible by 2 or 3.", "2 ∣ m ∨ 3 ∣ m"),
      ("Let m be an integer. Then m is 1 or divisible by 2 or 3.", "m = 1 ∨ 2 ∣ m ∨ 3 ∣ m"),
      ("Let n be an integer. Then n % 3 is neither 1 nor 2.", "¬n % 3 = 1 ∧ ¬n % 3 = 2"),
      ("Let n be an integer. Then n is 2 * (n + 1).", "n = 2 * (n + 1)"),
      ("For every integer x there is a y with y > x.", "∀ (x : Int), ∃ y, y > x"),
      -- Not said of three, and not an equation of an equation.
      ("Let n be an integer. Then n > 1 or n < 5 or n = 3, but not both.", "error"),
      ("Let x be an integer. If x is 5 = 3, then x > 1.", "error"),
      ("Let x be an integer. Then x is 0 and 1.", "error"),
      ("Let n be an integer. If n is 1 more than an even number, then n is odd.", "error"),
      -- What only the claim says about `x`, inside of something else
      ("For every x there is an integer k with x = k.", "asked"),
      ("For all n, 2 * n ≠ 3 or there is an integer k with n = k.", "asked"),
      ("There is no x such that 2 * x = 3 and for every integer k, x ≠ k.", "asked"),
      ("It is not the case that 2 * n = 3 and for every integer k, n ≠ k.", "asked"),
      ("There is x > 0 such that for every y > x, there is an integer k with y = k.", "asked"),
      -- Everything is said here.
      ("For every integer n, there is an integer m such that m > n.", "∀ (n : Int), ∃ m, m > n"),
      ("There is a unique integer x such that 2 * x = 6.", "∃ x, 2 * x = 6 ∧ ∀ (x' : Int), 2 * x' = 6 → x' = x"),
      ("If n = 2 * k for some integer k, then n^2 = 4 * m for some integer m.", "∀ (n : Int), (∃ k, n = 2 * k) → ∃ m, n ^ 2 = 4 * m")] do
    let found ← understood said
    let fits := if ["error", "asked"].contains wanted then found.startsWith wanted else found == wanted || found.endsWith s!", {wanted}"
    unless fits do logError m!"{said}\n  is understood as: {found}\n  and not as: {wanted}"

distill theorem one parity
  Let n be an integer. Then n is even or odd, but not both.
proof
  Every integer is even or odd, so n is even or n is odd.
  Suppose that n is both even and odd.
  Then n = 2 * a for some integer a and n = 2 * b + 1 for some integer b.
  Then 2 * a = 2 * b + 1. This is a contradiction.

distill theorem not both zero
  Let a and b be integers. If a * b ≠ 0, then neither a nor b is 0.
proof
  Suppose that a * b ≠ 0.
  We show that a is not 0.
    Suppose that a is 0. Then a * b = 0. This is a contradiction.
  We show that b is not 0.
    Suppose that b is 0. Then a * b = 0. This is a contradiction.

-- Not both are odd, so one of them is even: arithmetic with remainders
distill theorem both odd
  Let a and b be integers. If a * b is odd, then a and b are both odd.
proof
  Suppose, for contradiction, that a or b is even.
  In both cases, a * b is even. This is a contradiction. ∎

distill theorem both odd contrapositive
  Let a and b be integers. If a * b is odd, then a is odd and b is odd.
proof
  We prove the contrapositive. Suppose that a is even or b is even, so a * b is even in both cases.

-- "We have P, so Q": another form with a comma does not hide it.
distill theorem not odd
  Let a be an integer. Suppose a is not odd. Then a is even.
proof
  We have that a is not odd, so a is even.
  QED

-- What is supposed with "for some" has a name afterwards.
distill theorem supposed for some
  Let n be an integer. If n = 4 * k + 2 for some integer k, then n is even.
proof
  Suppose that n = 4 * k + 2 for some integer k.
  Then n = 2 * (2 * k + 1). Hence n is even.

distill theorem supposed for some two
  Let n be an integer. If n = 2 * a + 2 * b for some integers a and b, then n is even.
proof
  Suppose that n = 2 * a + 2 * b for some integers a and b. Then n = 2 * (a + b). Hence n is even.

distill theorem supposed two for some
  Let a, b and c be integers. If a divides b and b divides c, then a divides c.
proof
  Suppose that b = a * k for some integer k and c = b * j for some integer j.
  Then c = a * (k * j). Hence a divides c.

distill theorem supposed for some and more
  Let m and n be integers. If m = 2 * k for some integer k and n > 0, then m is even.
proof
  Suppose that m = 2 * k for some integer k and n > 0. Then m = 2 * k. Hence m is even.

distill theorem other words for some
  Let n be an integer. If n is odd, then n^2 is odd.
proof
  Suppose that n = 2 * k + 1 for some integer k.
  Then n^2 = 2 * (2 * k^2 + 2 * k) + 1. Hence n^2 is odd.

distill theorem cases of exactly one
  Let m and n be integers. If exactly one of m and n is even, then m + n is odd.
proof
  Suppose exactly one of m and n is even.
  Case 1: m is even and n is odd. Then m + n is odd.
  Case 2: m is odd and n is even. Then m + n is odd.

-- A definition is asked the same as a theorem.
distill def fourfold
  Let n be an integer. We say that n is fourfold if n = 4 * k for some integer k and n > 0.
distill theorem not all are fourfold
  It is not the case that 1 is fourfold.
proof
  Suppose that 1 is fourfold. Then 1 = 4 * k for some integer k. This is a contradiction.

/-- error: 'n' stands for two things in this statement. Give one of them another name -/
#guard_msgs in
distill def twice said
  Let n be an integer. We say that n is twice said if there are integers k and n such that n > k.

/-- error: This can mean ∃ k, ∀ (x : Int), x ∈ A → x ≤ k or ∀ (x : Int), x ∈ A → ∃ k, x ≤ k. Say which one is meant -/
#guard_msgs in
distill def capped
  Let A be a set of integers. We say that A is capped if every x ∈ A satisfies x ≤ k for some integer k.

-- In an induction, "for some k" names the number, however it says what holds for it.
theorem step_of_statement (n : Nat) : 0 + n = n := by
  We prove this by induction on n.
  Base case: 0 + 0 = 0.
  Now assume the statement is true for some k ≥ 0.
  Then 0 + (k + 1) = (0 + k) + 1 = k + 1.
theorem step_of_formula (n : Nat) : 0 + n = n := by
  We prove this by induction on n.
  Base case: 0 + 0 = 0.
  Now assume that 0 + k = k for some k ≥ 0.
  Then 0 + (k + 1) = (0 + k) + 1 = k + 1.

/-- error: the step is about every k, so nothing else can be supposed of k than the claim -/
#guard_msgs (error) in
theorem step_from_one (n : Nat) : 0 + n = n := by
  We prove this by induction on n.
  Base case: 0 + 0 = 0.
  Suppose the claim is true for some k ≥ 1.
  Then 0 + (k + 1) = (0 + k) + 1 = k + 1.

end Distill.Tests.HowMany
