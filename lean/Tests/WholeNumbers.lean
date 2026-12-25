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
  let asked := messages.filter fun m => (m.splitOn "' is 0 here if '").length > 1 || (m.splitOn "' is rounded down here if '").length > 1
  let doubts ← s.commandState.infoState.trees.toList.filterMapM (Informalize.doubtIn? ·)
  unless asked.isEmpty == doubts.isEmpty do throwError "{lines}: the author is told {asked}, and the verdict says {doubts}"
  return asked

run_cmd do
  let mut wrong := #[]
  let n := "Let n be a natural number."
  let x := "Let x be an integer."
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
      [n, "Let m be a natural number.", "Suppose that m divides n.", "Then n / m * m = n."]] do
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
      -- Whoever writes the type knows it.
      [n, "Then (n : Nat) - (n + 1) = 0."], ["Then 5 - 2 = 3 and 6 / 2 = 3."]] do
    let asked ← questionsOf lines
    unless asked.isEmpty do wrong := wrong.push s!"asked without need: {lines}: {asked}"
  unless wrong.isEmpty do throwError ("\n".intercalate wrong.toList)

-- What Lean says is what Lean says.
#guard_msgs in
theorem ofLean (n : Nat) : n - (n + 1) = 0 := by omega

end Distill.Tests.WholeNumbers
