import Distill

/-!
# Unfinished proofs, compound cases, and formula symbols

- Unfinished work is one warning where it happens and never verifies; mistakes stay errors.
- Compound disjunctions read the same in both directions, or fall back to an opaque step.
- Formula symbols resolve to the definition they stand for.
-/

namespace Distill.Tests.UnfinishedProofs

open Lean Elab Command Distill Distill.Core

private structure Outcome where
  inspection : DocumentInspection
  errors : List (Nat × String)
  warnings : List (Nat × String)

private def run (env : Environment) (lines : List String) : IO Outcome := do
  let src := String.intercalate "\n" ("open Distill Distill.English" :: lines)
  let cs := { Command.mkState env {} {} with infoState := { enabled := true } }
  let s ← IO.processCommands (Parser.mkInputContext src "unfinished.lean") {} cs
  let msgs := s.commandState.messages
  let ofSeverity (sev : MessageSeverity) := (msgs.toList.filter (·.severity == sev)).mapM fun m => do
    let text ← m.data.toString
    if (text.splitOn "PANIC").length > 1 then throw <| IO.userError text
    return (m.pos.line, text.trimAscii.toString)
  return {
    inspection := ← Distill.inspectTreesWithMessages s.commandState.infoState.trees.toArray msgs
    errors := ← ofSeverity .error
    warnings := ← ofSeverity .warning
  }

private def propGoal (name : String) : List String :=
  [s!"distill theorem {name}", "  Let P and Q be propositions.", "  Suppose that P ∨ Q.",
   "  Then Q ∨ P.", "proof"]

private def expect (cond : Bool) (msg : String) : CommandElabM Unit :=
  unless cond do throwError msg

private def statuses (o : Outcome) : Array VerificationStatus :=
  o.inspection.declarations.map (·.verification.status)

-- Each unfinished form: exactly one warning, on the right line, and never verified.
run_cmd do
  let env ← getEnv
  let remains := "the goal Q ∨ P remains."
  let forms : List (String × List String × Nat × String) := [
    ("empty proof", [], 6, s!"This proof does not finish: {remains}"),
    ("open split", ["  Since P ∨ Q, we consider two cases.", "  Case P holds.",
      "    Since P, Q ∨ P."], 8, s!"This proof does not finish: {remains}"),
    ("empty last case", ["  Since P ∨ Q, we consider two cases.", "  Case P holds.",
      "    Since P, Q ∨ P.", "  Case Q holds."], 10, s!"This case does not finish: {remains}"),
    ("empty first case", ["  Since P ∨ Q, we consider two cases.", "  Case P holds.",
      "  Case Q holds.", "    Since Q, Q ∨ P."], 8, s!"This case does not finish: {remains}"),
    ("bare goal", ["  We show that Q ∨ P."], 7, s!"This proof does not finish: {remains}"),
    ("omitted", ["  Proof omitted."], 7, "This proof is omitted.")]
  for (tag, body, line, text) in forms do
    let o ← run env (propGoal "unfinished form" ++ body)
    expect o.errors.isEmpty s!"[{tag}] unexpected errors: {o.errors}"
    expect (o.warnings == [(line, text)]) s!"[{tag}] wrong warnings: {o.warnings}"
    expect (statuses o == #[.partial_]) s!"[{tag}] wrong status: {repr (statuses o)}"

-- An empty example is still reported, and at its own position.
run_cmd do
  let o ← run (← getEnv) ["distill example", "  Let P be a proposition.", "  Then P ∨ ¬P.", "proof",
    "", "distill theorem ok", "  Let P be a proposition.", "  Suppose that P.", "  Then P.", "proof",
    "  Since P, P."]
  expect (statuses o == #[.partial_, .verified]) s!"empty example: {repr (statuses o)}"
  let starts := o.inspection.declarations.map (·.span.startLine)
  expect (starts == #[1, 6]) s!"empty example: wrong positions {starts}"

-- A proof that uses an unfinished theorem is not verified either.
run_cmd do
  let o ← run (← getEnv) (propGoal "unfinished base" ++
    ["", "theorem uses_base (P Q : Prop) (h : P ∨ Q) : Q ∨ P :=", "  unfinished_base P Q h"])
  expect (statuses o == #[.partial_, .partial_]) s!"dependent proof: {repr (statuses o)}"

-- Mistakes stay errors, without an extra warning about the goal they leave open.
run_cmd do
  let mistakes : List (String × List String) := [
    ("unproved claim", ["  Since P ∨ Q, we consider two cases.", "  Case P holds.",
      "    Since P, Q.", "  Case Q holds.", "    Since Q, Q ∨ P."]),
    ("unknown fact", ["  Since Q ∨ Q, we consider two cases."]),
    ("wrong count", ["  Since P ∨ Q, we consider three cases."]),
    ("wrong goal", ["  We show that P."]),
    ("stray indent", ["  Since P ∨ Q, P ∨ Q.", "    Since P ∨ Q, P ∨ Q."]),
    ("gibberish", ["  Blah blah ( blah."])]
  for (tag, body) in mistakes do
    let o ← run (← getEnv) (propGoal "mistake" ++ body)
    expect (o.errors.length == 1 && o.warnings.isEmpty)
      s!"[{tag}] expected one error: {o.errors} / {o.warnings}"
    expect (statuses o == #[.error]) s!"[{tag}] wrong status: {repr (statuses o)}"

-- Compound disjunctions: Lean → English → Lean verifies, and the English is stable.
run_cmd do
  let env ← getEnv
  let proofs : List (String × List String × String) := [
    ("three cases", ["theorem t (P Q R : Prop) (h : P ∨ Q ∨ R) : R ∨ Q ∨ P := by",
      "  rcases h with hP | hQ | hR", "  · exact Or.inr (Or.inr hP)", "  · exact Or.inr (Or.inl hQ)",
      "  · exact Or.inl hR"], "Since P ∨ Q ∨ R, we consider three cases."),
    ("left nested", ["theorem t (P Q R : Prop) (h : (P ∨ Q) ∨ R) : R ∨ Q ∨ P := by",
      "  rcases h with (hP | hQ) | hR", "  · exact Or.inr (Or.inr hP)",
      "  · exact Or.inr (Or.inl hQ)", "  · exact Or.inl hR"],
      "Since (P ∨ Q) ∨ R, we consider three cases."),
    ("conjunction", ["theorem t (P Q R : Prop) (h : P ∧ Q ∨ R) : Q ∨ R := by",
      "  rcases h with ⟨hP, hQ⟩ | hR", "  · exact Or.inl hQ", "  · exact Or.inr hR"],
      "Case P and Q hold."),
    ("sets", ["theorem t {α : Type} {A B C : Set α} : (A ∩ B) ∪ C ⊆ B ∪ C := by", "  intro x hx",
      "  rcases hx with ⟨hA, hB⟩ | hC", "  · exact Or.inl hB", "  · exact Or.inr hC"],
      "Case x ∈ A and x ∈ B hold.")]
  for (tag, lean, phrase) in proofs do
    let first ← run env lean
    expect (statuses first == #[.verified]) s!"[{tag}] Lean proof: {first.errors}"
    let english := (first.inspection.declarations[0]!.fullEnglish?).getD ""
    expect ((english.splitOn phrase).length > 1) s!"[{tag}] missing '{phrase}' in:\n{english}"
    let second ← run env (english.splitOn "\n")
    expect (statuses second == #[.verified] && second.warnings.isEmpty)
      s!"[{tag}] English does not verify: {second.errors} {second.warnings}\n{english}"
    expect (second.inspection.declarations[0]!.fullEnglish? == some english)
      s!"[{tag}] English is not stable"
    -- The Lean recorded for the English steps must compile on its own.
    let d := second.inspection.declarations[0]!
    let body := (d.steps.toList.filterMap (·.leanSource?)).flatMap (·.splitOn "\n")
    let header := ((d.leanHeader?.getD "").splitOn "\n").filter (!·.startsWith "@[distill_name")
    let third ← run env (header ++ body.map ("  " ++ ·))
    expect (third.errors.isEmpty) s!"[{tag}] generated Lean fails: {third.errors}\n{body}"

-- A pattern English cannot restate stays an honest opaque step.
run_cmd do
  let o ← run (← getEnv) ["theorem t (P : Nat → Prop) (R : Prop) (h : (∃ n, P n) ∨ R) :",
    "    R ∨ ∃ n, P n := by", "  rcases h with ⟨n, hn⟩ | hR", "  · exact Or.inr ⟨n, hn⟩",
    "  · exact Or.inl hR"]
  let steps := o.inspection.declarations[0]!.steps
  expect (steps[0]!.kind == .opaque) s!"existential case must be opaque, got {repr steps[0]!.kind}"

-- Symbols resolve through instances to the definition the reader knows.
run_cmd do
  let o ← run (← getEnv) ["distill theorem symbols", "  Let A, B, and C be sets.",
    "  Suppose that C ⊆ A ∩ B.", "  Then for every x, if x ∈ C then x ∉ A \\ B.", "proof",
    "  Proof omitted."]
  let meanings := o.inspection.mathSpans.flatMap fun sp => sp.symbols.map fun r =>
    let atom := o.inspection.symbolAtoms[r.atom]!
    (r.symbol, atom.leanName?.getD (atom.leanSignature?.getD ""))
  for expected in [("⊆", "Distill.Set.Subset"), ("∩", "Distill.Set.Intersection"),
      ("\\", "Distill.Set.Diff"), ("∉", "Membership.mem"), ("A", "A : Set α"), ("x", "x : α")] do
    expect (meanings.contains expected) s!"missing {expected} in {meanings}"
  let latex := o.inspection.mathSpans.map (·.latex)
  expect (latex.contains "x \\notin A \\setminus B") s!"∉ not rendered: {latex}"

-- The Lean view shows the same explicit and implicit arguments the theorem really has.
run_cmd do
  let o ← run (← getEnv) (propGoal "signature" ++ ["  Proof omitted."])
  let header := (o.inspection.declarations[0]!.leanHeader?).getD ""
  expect ((header.splitOn "theorem signature (P Q : Prop) (h").length > 1) s!"signature: {header}"

-- Numerals render as numbers.
run_cmd do
  let o ← run (← getEnv) ["theorem t (n : Nat) (h : n + 2 ≤ 12) : n + 2 ≤ 12 := h"]
  expect ((o.inspection.mathSpans.map (·.latex)).contains "n + 2 \\le 12")
    s!"numerals: {o.inspection.mathSpans.map (·.latex)}"

run_cmd logInfo "UNFINISHED PROOFS, COMPOUND CASES & SYMBOLS SUITE PASSED"

end Distill.Tests.UnfinishedProofs
