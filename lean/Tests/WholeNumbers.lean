import Tests.Reasons

/-!
# Differences and quotients that a reader takes for something else

`n - (n + 1) = 0` was a verified theorem about natural numbers. People wrote "2^n - 1" in a proof, and nobody asked. Now there is a question,
unless it makes no difference. These are both kinds, since a question about every `n - 1` would teach people to overlook it.
-/

namespace Distill.Tests.WholeNumbers

open Lean Elab Command Distill Distill.Core

private def questionsOf (lines : List String) : CommandElabM (List String) := do
  let source := "open Distill Distill.Set Distill.English\ndistill theorem t\n" ++ String.join (lines.map (s!"  {·}\n")) ++ "proof\n  Proof omitted.\n"
  let state := { Command.mkState (← getEnv) {} (Elab.async.set {} true) with infoState := { enabled := true } }
  let s ← IO.processCommands (Parser.mkInputContext source "t.lean") {} state
  let messages ← (s.commandState.messages.toList.filter (·.severity != .information)).mapM (·.toString)
  if s.commandState.messages.hasErrors then throwError "{lines}: {messages}"
  -- What the author is told is also why the document is not verified.
  let asked := messages.filter fun m => (m.splitOn "' is 0 here if '").length > 1 || (m.splitOn "' is rounded down here if '").length > 1 ||
    (m.splitOn "' is nothing if '").length > 1 || (m.splitOn "this divides by 0").length > 1
  let doubts ← s.commandState.infoState.trees.toList.filterMapM (Informalize.doubtIn? ·)
  unless asked.isEmpty == doubts.isEmpty do throwError "{lines}: the author is told {asked}, and the verdict says {doubts}"
  return asked

run_cmd do
  let mut wrong := #[]
  let n := "Let n be a natural number."
  let x := "Let x be an integer."
  let q := "Let q be a rational number."
  for lines in [
      [n, "Then n - (n + 1) = 0."], [n, "Then n - 1 + 1 = n."], [n, "Then n - 1 < n + 1."], [n, "Then (n - 1) * (n + 1) + 1 = n * n."],
      [n, "Then if n - 1 = 0, then n = 1."], [n, "Suppose that n - 5 = 0.", "Then n = 5."],
      [n, "Then there exists a natural number m such that m - n = 0."], ["Then for every natural number n, n - 1 + 1 = n."],
      -- Two reasons for each other are none.
      ["Then for all natural numbers a and b, if a - b + b = a and b + (a - b) = a, then b ≤ a."],
      ["Then for every natural number n, if 2 * (n / 2) = n and n / 2 * 2 = n, then 2 divides n."],
      -- The assumption comes too late, or is about something else.
      [n, "Suppose that n ≥ 1.", "Then n - 2 + 2 = n."], [n, "Let m be a natural number.", "Suppose that m ≥ 1.", "Then n - 1 + 1 = n."],
      [n, "Then n - 1 = 0 or n ≥ 1."], [n, "Then either n ≥ 1 or n - 1 = 0."],
      -- Quotients
      ["There exists a natural number n such that n / 2 + n / 2 ≠ n."], [x, "Suppose that x = 7.", "Then x / 2 = 3."], [n, "Then n / 2 * 2 = n."],
      [n, "Then n * (n + 2) / 2 * 2 = n * (n + 2)."], [n, "Then n * (n + 1) / 3 * 3 = n * (n + 1)."], [x, "Then x / 0 = 0."],
      [n, "Let m be a natural number.", "Suppose that m divides n.", "Then n / m * m = n."],
      -- Nothing is divided by 0, among fractions, too, and whoever writes the type can still have forgotten it.
      [q, "Then q / 0 = 0."], [q, "Then (q / 0 : ℚ) = 0."], ["Then (1 : ℚ) / 0 = 0."], [q, "Then q / q = 1."], [q, "Then q⁻¹ * q = 1."],
      ["Let f : ℚ → ℚ be the function defined by f(x) = 1 / x.", "Then f is surjective."], [n, "Then 5 % n = 5 or n ≥ 1."],
      [q, "Suppose that q ≥ 0.", "Then 1 / q ≥ 0."], [q, "Then 1 / (q - 1) = 1 / (q - 1)."],
      -- A power with a negative exponent is a quotient, too.
      ["Then (0 : ℚ) ^ (-1 : ℤ) = 0."], [q, "Then q ^ (-1 : ℤ) * q ^ 2 = q."],
      [q, "Then q / (1 ^ (-1 : ℤ) - 1) = 0."], ["Then (1 : ℚ) / (1 ^ (-1 : ℤ) - 1) = 0."], ["Then (1 : ℚ) / (2 ^ (-1 : ℤ) + 2 ^ (-1 : ℤ) - 1) = 0."],
      -- Large exponents
      [n, "Then n ^ 1001 / 2 * 2 = n ^ 1001."], [n, "Then n ^ 1001 * (n + 1) / 3 * 3 = n ^ 1001 * (n + 1)."],
      -- A divisor with a zero that nothing excludes
      [q, "Suppose that q ≠ 1.", "Then 1 / (q ^ 2 - 1) = 1 / (q ^ 2 - 1)."], [q, "Then 1 / (q ^ 2 + 2 * q + 1) ≥ 0."],
      [q, "Let r be a rational number.", "Then 1 / (q ^ 2 + r ^ 2) ≥ 0."], [q, "Then q ≠ 0 or 1 / q = 0."],
      ["Let A = {x ∈ ℚ | x ≥ 0 and 1 / x ≥ 0}.", "Then A = A."], [x, "Then (1 : ℚ) / (x + 1) = 1 / (x + 1)."]] do
    if (← questionsOf lines).isEmpty then wrong := wrong.push s!"nobody is asked: {lines}"
  for lines in [
      [n, "Suppose that n ≥ 1.", "Then n - 1 + 1 = n."], [n, "Suppose that n > 0.", "Then n - 1 < n."], [n, "Then if n ≥ 3, then n - 2 + 2 = n."],
      ["Then for every natural number n, if n ≥ 1, then n - 1 + 1 = n."],
      ["Then for all natural numbers a and b, if a - b + b = a and b ≤ a and b + (a - b) = a, then a = a."], [n, "Then n - 1 + 1 = n whenever n ≥ 1."],
      ["There exists a natural number n such that n ≥ 1 and n - 1 = 0."], [n, "Then n - n = 0."], [n, "Then (n + 3) - 2 = n + 1."],
      [n, "Let m be a natural number.", "Suppose that m ≤ n.", "Then n - m + m = n."], [n, "Then 3 divides 4 ^ n - 1."],
      [n, "Then 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1."],
      [n, "Then n * (n + 1) / 2 * 2 = n * (n + 1)."], [n, "Then n * (n + 1) * (2 * n + 1) / 6 * 6 = n * (n + 1) * (2 * n + 1)."],
      [n, "Then n ^ 2 * (n + 1) ^ 2 / 4 * 4 = n ^ 2 * (n + 1) ^ 2."], [n, "Then n = n."],
      [n, "Suppose that there exists a natural number k such that n = 2 * k.", "Then n / 2 + n / 2 = n."],
      [x, "Then x - 1 < x."], [x, "Then x * (x - 1) / 2 * 2 = x * (x - 1)."], ["Let q be a rational number.", "Then q / 2 + q / 2 = q."],
      [q, "Suppose that q ≠ 0.", "Then q / q = 1."], [q, "Suppose that q > 0.", "Then 1 / q > 0."], [q, "Suppose that q < 0.", "Then 1 / q < 0."],
      [q, "Suppose that q > 1.", "Then 1 / (q - 1) > 0."], [q, "Suppose that q ≠ 0.", "Then 1 / (2 * q ^ 2) = 1 / (2 * q * q)."],
      [n, "Then (n : ℚ) / (n + 1) < 1."], ["Let a and b be integers with b ≠ 0.", "Then (a : ℚ) / b * b = a."],
      ["For every rational number q, if q ≠ 0, then q / q = 1."], [n, "Suppose that n > 0.", "Then 0 % n = 0."],
      [q, "Then q = 0 or q / q = 1."], [q, "Then q / q = 1 or q = 0."], [q, "Then 1 / (q ^ 2 + 1) > 0."], [q, "Then 1 / (q ^ 2 + q + 1) > 0."],
      [q, "Suppose that q ≠ 1 and q ≠ -1.", "Then 1 / (q ^ 2 - 1) = 1 / ((q - 1) * (q + 1))."], [q, "Suppose that q > 1 or q < -1.", "Then 1 / (q ^ 2 - 1) > 0."],
      [q, "Suppose that 0 < q and q < 1.", "Then 1 / (1 - q ^ 2) > 1."], [q, "Let r be a rational number.", "Suppose that q ≠ 0 or r ≠ 0.", "Then 1 / (q ^ 2 + r ^ 2) > 0."],
      [q, "Then 1 / (q ^ 2 - 2) = 1 / (q ^ 2 - 2)."], [x, "Then (1 : ℚ) / (x ^ 2 + 1) > 0."], [x, "Suppose that x > 1.", "Then (1 : ℚ) / (x - 1) > 0."],
      [x, "Then (1 : ℚ) / (2 * x + 1) = 1 / (2 * x + 1)."], ["For every positive integer n, (1 : ℚ) / n - 1 / (n + 1) = 1 / (n * (n + 1))."],
      ["Let a and b be integers such that a * b ≠ 0.", "Then (1 : ℚ) / a + 1 / b = (a + b) / (a * b)."],
      [q, "Suppose that q > 0.", "Then 1 / (q + 1 / q) > 0."], ["Let A = {x ∈ ℚ | x ≠ 0 and 1 / x > 0}.", "Then A = A."], [q, "Suppose that q ≠ 0.", "Then q ^ (-1 : ℤ) = 1 / q."],
      [n, "Then n ^ 1001 * (n + 1) / 2 * 2 = n ^ 1001 * (n + 1)."], ["Then (1 : ℚ) / 2 ^ (-1 : ℤ) = 2."],
      -- Whoever writes the type knows it.
      [n, "Then (n : Nat) - (n + 1) = 0."], ["Then 5 - 2 = 3 and 6 / 2 = 3."]] do
    let asked ← questionsOf lines
    unless asked.isEmpty do wrong := wrong.push s!"asked without need: {lines}: {asked}"
  unless wrong.isEmpty do throwError ("\n".intercalate wrong.toList)

-- What Lean says is what Lean says.
#guard_msgs in
theorem ofLean (n : Nat) : n - (n + 1) = 0 := by omega

end Distill.Tests.WholeNumbers
