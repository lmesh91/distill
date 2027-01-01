import Tests.CodeViewLib

/-!
# Every document that was once misunderstood

Reviewers have found documents that Distill accepted although they say something else, or that said something else in
Lean. They stay here as they were found, whatever the code looks like that they were found in. A document goes the whole
way: Lean checks it, the Lean that is written for it is checked by itself, and what both say is compared.
-/

namespace Distill.Tests.Counterexamples

open Lean Elab Command Distill Distill.Core

/-- What has to happen to a document. -/
private inductive Outcome where
  /-- It is accepted, and its Lean says the same. `fact` is true of it, and has to be true of its Lean. -/
  | same (fact : String := "")
  /-- It is not accepted, and the author reads this. -/
  | refused (because : String)

private def header := "import Distill\nopen Distill Distill.Set Distill.English\nset_option linter.unusedVariables false\n"

private def inspect (source : String) : CommandElabM (DocumentInspection × MessageLog) := do
  let source := (source.dropPrefix "import Distill\n").toString
  let cs := { Command.mkState (← getEnv) {} (Elab.async.set {} true) with infoState := { enabled := true } }
  let input := Parser.mkInputContext source "document.lean"
  let checked ← IO.processCommandsIncrementally input {} cs none
  let commands := CheckedCommand.allFrom input.fileMap checked.initialSnap
  return ((← ({} : TranslatedDocument).update commands (first? := cs.env)).inspection, checked.commandState.messages)

private def errorsOf (messages : MessageLog) : IO (List String) :=
  messages.toList.filterMapM fun m => do if m.severity == .error then return some (← m.data.toString) else return none

/-- The whole document in Lean, as Code view shows it, or nothing if a part of it has none. -/
private def leanOf? (doc : DocumentInspection) : Option String := do
  let parts ← doc.declarations.toList.mapM fun d => do
    let first ← d.leanHeader?
    let steps := d.steps.toList.filterMap (·.leanSource?) |>.flatMap (·.splitOn "\n") |>.map ("  " ++ ·)
    return "\n".intercalate (first.source :: steps)
  return header ++ "\n\n".intercalate parts

private def problem? (source : String) (expected : Outcome) : CommandElabM (Option String) := do
  let (doc, messages) ← inspect (header ++ source)
  let errors ← errorsOf messages
  match expected with
  | .refused because =>
    if doc.isVerified then return some "is accepted"
    if !(because.isEmpty || errors.any fun e => (e.splitOn because).length > 1) then return some s!"has other errors: {errors}"
    return none
  | .same fact =>
    if !doc.isVerified then return some s!"is not accepted: {errors}"
    let some lean := leanOf? doc | return some "has no Lean"
    let (lean', messages) ← inspect lean
    unless (← errorsOf messages).isEmpty do return some s!"has Lean that does not check: {lean}\n{← errorsOf messages}"
    for (d, d') in doc.declarations.zip lean'.declarations do
      if d.meaning?.isNone || d.meaning? != d'.meaning? then return some s!"is another one in Lean: {lean}"
    if fact.isEmpty then return none
    for text in [header ++ source, lean] do
      let (_, messages) ← inspect (text ++ "\n" ++ fact)
      unless (← errorsOf messages).isEmpty do return some s!"loses\n{fact}\nin\n{text}\n{← errorsOf messages}"
    return none

private def atVariable := "a definition says what f is at a variable"
private def late := "This comes after the conclusion"

private def documents : List (String × Outcome × String) := [
  /- A quantifier that nobody wrote: `k` is fixed. With it, 0 = 1 follows. -/
  ("shifted function", .refused atVariable,
    "distill theorem demo\n  Let k be a natural number.\n  Define f : Nat → Nat by f(n + k) = n for all n.\n  Then f 0 = 0.\nproof\n  We have that f (0 + 0) = 0.\n  Therefore, f 0 = 0."),
  ("shifted function in other words", .refused atVariable,
    "distill theorem demo\n  Let k be a natural number.\n  Let f : Nat → Nat be the function given by f(n + k) = n for every n.\n  Then f 0 = 0.\nproof\n  Proof omitted."),
  ("shifted function without a quantifier", .refused atVariable,
    "distill theorem demo\n  Let k be a natural number.\n  Define f : Nat → Nat by f(n + k) = n.\n  Then False.\nproof\n  grind"),
  ("function of a known number", .refused "stands for something already",
    "distill theorem demo\n  Let k be a natural number.\n  Define f : Nat → Nat by f(k) = 0.\n  Then f 0 = 0.\nproof\n  Proof omitted."),
  ("function of one variable twice", .refused "is there twice",
    "distill theorem demo\n  Define f : Nat → Nat → Nat by f n n = n.\n  Then f 0 1 = 0.\nproof\n  Proof omitted."),
  ("function that is supposed", .refused "",
    "distill theorem demo\n  Let k be a natural number.\n  Let f be a function from Nat to Nat.\n  Suppose that for every natural number n, f (n + k) = n.\n  Then f 0 = 0.\nproof\n  We have that f (0 + 0) = 0.\n  Therefore, f 0 = 0."),
  ("function", .same "example : ∀ (k : Nat) (f : Nat → Nat), (∀ n, f n = n + k) → f 0 = k := demo",
    "distill theorem demo\n  Let k be a natural number.\n  Define f : Nat → Nat by f(n) = n + k for all n.\n  Then f 0 = k.\nproof\n  By arithmetic, f 0 = k."),
  ("function of itself", .refused "uses f to define it",
    "distill theorem demo\n  Define f : Nat → Nat by f(n) = f(n) + 1.\n  Then False.\nproof\n  Proof omitted."),
  ("function of itself in a proof", .refused "uses f to define it",
    "distill theorem demo\n  Then True.\nproof\n  Define f : Nat → Nat by f(n) = f(n) + 1.\n  trivial"),
  ("equation that is about no function", .refused "say what f is for any argument",
    "distill theorem demo\n  Define f : Nat → Nat by n = n + 1.\n  Then False.\nproof\n  Proof omitted."),
  /- One name for two things. -/
  ("name introduced twice", .refused "stands for two things",
    "distill theorem demo\n  Let n be an integer.\n  Let n be a natural number.\n  Then n ≥ 0.\nproof\n  By arithmetic, n ≥ 0."),
  ("name taken again by a quantifier", .refused "stands for two things",
    "distill theorem demo\n  Let n be a natural number.\n  Suppose that for every natural number n, n = 0.\n  Then n = 0.\nproof\n  Proof omitted."),
  /- Assumptions after the conclusion, in every form. -/
  ("late object with a condition", .refused late,
    "distill theorem demo\n  Then x > 0.\n  Let x > 0 be a natural number.\nproof\n  Therefore, x > 0."),
  ("late impossible object", .refused late,
    "distill theorem demo\n  Then False.\n  Let n < 0 be a natural number.\nproof\n  omega"),
  ("late function", .refused late,
    "distill theorem demo\n  Then f 0 = 1.\n  Let f : Nat → Nat be the function given by f(n) = n + 1.\nproof\n  grind"),
  ("late assumption", .refused late, "distill theorem demo\n  Then False.\n  Suppose that False.\nproof\n  assumption"),
  ("two conclusions", .refused "one conclusion", "distill theorem demo\n  Then True.\n  Then False.\nproof\n  trivial"),
  /- Parts of a definition that were left out. -/
  ("type of a value", .refused "cannot be said about these objects",
    "distill def poly\n  Let n be a natural number.\n  : String\n  We define poly n to be n + 1."),
  ("integer value", .same "example : poly 0 = -5 := by decide",
    "distill def poly\n  Let n be a natural number.\n  : Int\n  We define poly n to be n - 5."),
  ("claim in a definition", .refused "does not define anything",
    "distill def poly\n  Let n be a natural number.\n  Then False.\n  We define poly n to be n + 1."),
  ("type of a property", .refused "says already",
    "distill def small\n  Let n be a natural number.\n  : String\n  We define small n to mean that n < 5."),
  /- Definitions that became others in Lean. -/
  ("definition about integers", .same "example : ¬ Pred 0 := by unfold Pred; decide",
    "distill def Pred\n  Let n be a natural number.\n  We define Pred n to mean that (1 : Int) - 2 = 0."),
  ("definition partly about integers", .same "example : ¬ Pred 0 := by unfold Pred; decide",
    "distill def Pred\n  Let n be a natural number.\n  We define Pred n to mean that n = n and (1 : Int) - 2 = 0."),
  ("two spaces in a text", .same "example : spacecount = 4 := rfl", "distill def spacecount : Nat := \"a  b\".length"),
  ("lines in a text", .same "example : lines.length = 6 := by decide", "distill def lines : String := \"a\n   b\""),
  /- Statements that became others in Lean. -/
  ("integers beside a natural number", .same "example : ∀ n : Nat, n = n ∧ (1 : Int) - 2 ≠ 0 := demo",
    "distill theorem demo\n  Let n be a natural number.\n  Then n = n and (1 : Int) - 2 ≠ 0.\nproof\n  exact ⟨rfl, by decide⟩"),
  ("integers without variables", .same "example : (0 : Int) = 0 := demo",
    "distill theorem demo\n  Then (0 : Int) = 0.\nproof\n  rfl")]

run_cmd do
  let mut wrong := #[]
  for (name, expected, source) in documents do
    if let some problem ← problem? source expected then wrong := wrong.push s!"[{name}] {problem}"
  unless wrong.isEmpty do throwError "{"\n\n".intercalate wrong.toList}"

end Distill.Tests.Counterexamples
