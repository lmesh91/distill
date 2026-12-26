import Distill

/-!
# Unfinished proofs, compound cases, and formula symbols

- Unfinished work is one warning where it happens and never verifies; mistakes stay errors.
- Compound disjunctions read the same in both directions, or fall back to an opaque step.
- Formula symbols resolve to the definition they stand for.
- Titles can use any word, and statements say which type they are about.
-/

namespace Distill.Tests.UnfinishedProofs

open Lean Elab Command Distill Distill.Core

private structure Outcome where
  inspection : DocumentInspection
  errors : List (Nat × String)
  warnings : List (Nat × String)

private def run (env : Environment) (lines : List String) : IO Outcome := do
  let src := String.intercalate "\n" ("open Distill Distill.English" :: lines)
  let cs := { Command.mkState env {} (Elab.async.set {} true) with infoState := { enabled := true } }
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
  let remains := "it is left to show that 'Q' or 'P'."
  let forms : List (String × List String × Nat × String) := [
    ("empty proof", [], 6, s!"This proof is not finished: {remains}"),
    ("open split", ["  Since P ∨ Q, we consider two cases.", "  Case P holds.",
      "    Since P, Q ∨ P."], 8, s!"This proof is not finished: {remains}"),
    ("empty last case", ["  Since P ∨ Q, we consider two cases.", "  Case P holds.",
      "    Since P, Q ∨ P.", "  Case Q holds."], 10, s!"This case is not finished: {remains}"),
    ("empty first case", ["  Since P ∨ Q, we consider two cases.", "  Case P holds.",
      "  Case Q holds.", "    Since Q, Q ∨ P."], 8, s!"This case is not finished: {remains}"),
    ("bare goal", ["  We show that Q ∨ P."], 7, s!"This proof is not finished: {remains}"),
    ("omitted", ["  Proof omitted."], 7, "This proof is omitted.")]
  for (tag, body, line, text) in forms do
    let o ← run env (propGoal "unfinished form" ++ body)
    expect o.errors.isEmpty s!"[{tag}] unexpected errors: {o.errors}"
    expect (o.warnings == [(line, text)]) s!"[{tag}] wrong warnings: {o.warnings}"
    expect (statuses o == #[.partial_]) s!"[{tag}] wrong status: {repr (statuses o)}"

-- Cases that nobody knows to be all of them: what is needed is asked for where it is needed.
run_cmd do
  let o ← run (← getEnv) (propGoal "asked" ++ ["  Since Q ∨ Q, we consider two cases.",
    "  Case Q holds.", "    Since Q, Q ∨ P.", "  Case Q holds.", "    Since Q, Q ∨ P."])
  expect o.errors.isEmpty s!"asked: unexpected errors {o.errors}"
  expect (o.warnings.length == 1 && o.warnings.all fun (line, text) =>
    line == 7 && text.startsWith "This step needs a proof that Q ∨ Q.") s!"asked: {o.warnings}"
  expect (statuses o == #[.partial_]) s!"asked: wrong status {repr (statuses o)}"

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
    ("unknown fact", ["  Since Q ∨ Q, we have P."]),
    ("wrong count", ["  Since P ∨ Q, we consider three cases."]),
    ("wrong goal", ["  We show that 1 = 1."]),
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
      "  · exact Or.inl hR"], "Since P or Q or R, we consider three cases."),
    ("left nested", ["theorem t (P Q R : Prop) (h : (P ∨ Q) ∨ R) : R ∨ Q ∨ P := by",
      "  rcases h with (hP | hQ) | hR", "  · exact Or.inr (Or.inr hP)",
      "  · exact Or.inr (Or.inl hQ)", "  · exact Or.inl hR"],
      "Since (P ∨ Q) ∨ R, we consider three cases."),
    ("conjunction", ["theorem t (P Q R : Prop) (h : P ∧ Q ∨ R) : Q ∨ R := by",
      "  rcases h with ⟨hP, hQ⟩ | hR", "  · exact Or.inl hQ", "  · exact Or.inr hR"],
      "In the case where P and Q:"),
    ("sets", ["theorem t {α : Type} {A B C : Set α} : (A ∩ B) ∪ C ⊆ B ∪ C := by", "  intro x hx",
      "  rcases hx with ⟨hA, hB⟩ | hC", "  · exact Or.inl hB", "  · exact Or.inr hC"],
      "In the case where x ∈ A and x ∈ B:"),
    ("one object", ["theorem t (A B : Set Nat) (P : Prop) (h : (∃ x, x ∈ A ∧ x ∈ B) ∨ P) :",
      "    P ∨ ∃ x, x ∈ B := by", "  rcases h with ⟨x, hA, hB⟩ | hP", "  · exact Or.inr ⟨x, hB⟩",
      "  · exact Or.inl hP"], "Case x ∈ A and x ∈ B hold for some x."),
    ("two objects", ["theorem t (A B : Set Nat) (P : Prop) (h : P ∨ ∃ x y, x ∈ A ∧ y ∈ B) :",
      "    P ∨ ∃ y, y ∈ B := by", "  rcases h with hP | ⟨x, y, hA, hB⟩", "  · exact Or.inl hP",
      "  · exact Or.inr ⟨y, hB⟩"], "Case x ∈ A and y ∈ B hold for some x and y."),
    ("objects in every case", ["theorem t {A B : Set α} (h : (∃ x, x ∈ A) ∨ ∃ y, y ∈ B) :",
      "    (∃ y, y ∈ B) ∨ ∃ x, x ∈ A := by", "  rcases h with ⟨x, hx⟩ | ⟨y, hy⟩",
      "  · exact Or.inr ⟨x, hx⟩", "  · exact Or.inl ⟨y, hy⟩"], "Case y ∈ B holds for some y.")]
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
    let header := ((d.leanText).splitOn "\n").filter (!·.startsWith "@[distill_name")
    let third ← run env (header ++ body.map ("  " ++ ·))
    expect (third.errors.isEmpty) s!"[{tag}] generated Lean fails: {third.errors}\n{body}"

-- A case that no open case gives is an error at the case.
run_cmd do
  let o ← run (← getEnv) ["distill theorem t", "  Let A be a set.", "  Let P be a proposition.",
    "  Suppose that (∃ x, x ∈ A) ∨ P.", "  Then P ∨ ∃ x, x ∈ A.", "proof",
    "  Since (∃ x, x ∈ A) ∨ P, we consider two cases.", "  Case x ∉ A holds for some x.",
    "    Proof omitted.", "  Case P holds.", "    Therefore, P ∨ ∃ x, x ∈ A."]
  expect (o.errors == [(9, "no open case gives x ∉ A for some x")]) s!"wrong case: {o.errors}"

-- A pattern that goes deeper into a case says everything that the case gives.
run_cmd do
  let o ← run (← getEnv) ["theorem t (P : Nat → Prop) (R : Prop) (h : (∃ n, P n) ∧ R ∨ R) :",
    "    R ∨ ∃ n, P n := by", "  rcases h with ⟨⟨n, hn⟩, _⟩ | hR", "  · exact Or.inr ⟨n, hn⟩",
    "  · exact Or.inl hR"]
  let steps := o.inspection.declarations[0]!.steps.toList.map (·.englishSource?.getD "")
  expect (steps == ["Since (∃ n, P n) ∧ R ∨ R, we consider two cases.", "Case R and P n hold for some n.",
    "In the case where R:"]) s!"a case taken apart deeply says {steps}"

-- A statement about sets of one particular type says so, and a number can end a sentence.
run_cmd do
  let env ← getEnv
  for (lean, phrase) in [
      ("theorem t (A : Set Nat) (h : 2 ∈ A) : ∃ n, n ∈ A ∧ n = 2 := ⟨2, h, rfl⟩", "Let A be a set of natural numbers."),
      ("theorem t {β : Type} (A : Set β) (x : β) (h : x ∈ A) : x ∈ A := h", "Let A be a set of elements of β."),
      ("theorem t {β : Type} (A : Set β) : A ⊆ A := fun _ h => h", "Let A be a set."),
      ("theorem t (A B : Set (Set α)) (h : A ⊆ B) : A ⊆ B := h", "Let A and B be sets of ")] do
    let english := ((← run env [lean]).inspection.declarations[0]!.fullEnglish?).getD ""
    expect ((english.splitOn phrase).length > 1) s!"missing '{phrase}' in:\n{english}"
    let again ← run env (english.splitOn "\n")
    expect (statuses again == #[.verified]) s!"does not verify: {again.errors}\n{english}"

-- A hole that Lean gave up on in a statement is an error, never a crash.
run_cmd do
  let o ← run (← getEnv) ["theorem t (q : Prop) (h : (∃ x, True) ∨ q) : q := by", "  exact h.elim id id",
    "example (h : ∃ x, True) : True := trivial"]
  expect (!o.errors.isEmpty && !(statuses o).contains .verified) s!"lost holes: {repr (statuses o)}"

-- A title can use any word, and be cited.
run_cmd do
  let env ← getEnv
  for (title, name) in [("the end of an open set", "the_end_of_an_open_set"), ("open", "open_"),
      ("Hölder's 2nd inequality where try meets catch",
        "hlders_2nd_inequality_where_try_meets_catch"), ("2nd", "thm_2nd"),
      ("closed-open sets", "closed_open_sets"), ("Let it be a proof", "let_it_be_a_proof")] do
    let theoremNamed (title : String) := [s!"distill theorem {title}", "  Let A be a set.",
      "  Then A ⊆ A.", "proof"]
    let proof := ["  Let x ∈ A.", "  Therefore, x ∈ A."]
    let o ← run env <| theoremNamed title ++ proof ++ theoremNamed "citing" ++
      [s!"  By {title}, A ⊆ A."]
    expect (statuses o == #[.verified, .verified]) s!"title '{title}': {o.errors}"
    let d := o.inspection.declarations[0]!
    expect (d.declName == name) s!"title '{title}' gives {d.declName}"
    -- The title survives a trip through Lean.
    let header := (d.leanText).splitOn "\n"
    let body := (d.steps.toList.filterMap (·.leanSource?)).flatMap (·.splitOn "\n")
    let lean ← run env (header ++ body.map ("  " ++ ·))
    let english := (lean.inspection.declarations[0]?.bind (·.fullEnglish?)).getD ""
    expect (english.startsWith s!"distill theorem {title}\n") s!"title '{title}' became:\n{english}"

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
  let header := (o.inspection.declarations[0]!.leanText)
  expect ((header.splitOn "theorem signature (P Q : Prop) (h").length > 1) s!"signature: {header}"

-- Numerals render as numbers.
run_cmd do
  let o ← run (← getEnv) ["theorem t (n : Nat) (h : n + 2 ≤ 12) : n + 2 ≤ 12 := h"]
  expect ((o.inspection.mathSpans.map (·.latex)).contains "n + 2 \\le 12")
    s!"numerals: {o.inspection.mathSpans.map (·.latex)}"

run_cmd logInfo "UNFINISHED PROOFS, COMPOUND CASES & SYMBOLS SUITE PASSED"

end Distill.Tests.UnfinishedProofs
