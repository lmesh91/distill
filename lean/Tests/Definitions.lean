import Tests.Reasons

/-!
# Definitions in English

The sentences that define something, and Lean definitions said with them. What Distill writes for a
Lean definition must define the same thing.
-/

open Lean Meta Elab Command Distill Distill.Core Distill.English

namespace Distill.Tests.Definitions

/-! ## Read from English -/

distill def doubled
  Let n be an integer.
  We say that n is doubled if there exists k such that n = 2 * k.
example : doubled = fun n => ∃ k, n = 2 * k := rfl

distill def goes into
  Let a and b be integers.
  We say that a goes into b if and only if there exists c such that b = a * c.
example : goes_into = fun a b => ∃ c, b = a * c := rfl

distill def triple of
  Let n be a natural number.
  We define the triple of n to be 3 * n.
example : triple_of = fun n => 3 * n := rfl

distill def cube
  Let n be a natural number.
  We define cube n to be n * n * n.
example : cube = fun n => n * n * n := rfl

distill def one letter
  Let n be a natural number.
  We define h n to be n + 1.
example : h = fun n => n + 1 := rfl

distill def Big
  Let n be a natural number.
  We define Big n to mean that n > 100 and n ≠ 200.
example : Big = fun n => n > 100 ∧ n ≠ 200 := rfl

distill def factorial
  We define a function fact from Nat to Nat by fact 0 = 1 and fact (n + 1) = (n + 1) * fact n.
example : fact 5 = 120 := rfl

distill def subcollection
  Let B be a set.
  A subcollection of B is a set A such that A ⊆ B.
example {α : Type} (A B : Set α) : subcollection B A = (A ⊆ B) := rfl

distill phrase
  Let a and b be natural numbers.
  We say that a and b are friends if a + b = 10.

distill noun
  Let m be a natural number.
  A bound of m is a natural number n such that n > m.

-- The words can be used from then on.
distill theorem doubled numbers
  Let m be an integer.
  Suppose that m is doubled.
  Then 2 goes into m.
proof
  Therefore, 2 goes into m by the definition of doubled and the definition of goes into.

distill example
  Let a and b be natural numbers.
  Suppose that a and b are friends.
  Then b + a = 10.
proof
  Therefore, b + a = 10 by arithmetic.

distill example
  Let B be a set.
  Let A be a subcollection of B.
  Then A ⊆ B.
proof
  Therefore, A ⊆ B by the definition of subcollection.

distill example
  Let n be a bound of 3.
  Then triple_of 2 = 6.
proof
  Therefore, triple_of 2 = 6 by the definition of triple of.

/-! ## Mistakes -/

/-- error: name one object, as in 'a set A such that A ⊆ B' -/
#guard_msgs in
distill def nothing
  Let B be a set.
  A nothing of B is a set such that B ⊆ B.

/-- error: nothing says what 'm' is. Start with a line such as 'Let m be an integer.' -/
#guard_msgs in
distill def unknown word
  Let n be a natural number.
  We say that n is funny modulo m if n > 1.

/-! ## Said in English, and read again -/

/-- Lean definitions, with what is said about each. -/
def samples : List (String × String) := [
  ("@[distill_adjective \"twofold\"]\ndef Twofold (n : Int) : Prop := ∃ k, n = 2 * k",
   "  Let n be an integer.\n  We say that n is twofold if there exists an integer k such that n = 2 * k."),
  ("def Odd' (n : Int) : Prop := ∃ k, n = 2 * k + 1",
   "  Let n be an integer.\n  We define Odd' n to mean that there exists an integer k such that n = 2 * k + 1."),
  ("@[distill_phrase \"{a} splits {b}\"]\ndef Splits (a b : Int) : Prop := ∃ c, b = a * c",
   "  Let a and b be integers.\n  We say that a splits b if there exists an integer c such that b = a * c."),
  ("@[distill_operation \"tesseract of {n}\"]\ndef tess (n : Nat) : Nat := n ^ 4",
   "  Let n be a natural number.\n  We define the tesseract of n to be n ^ 4."),
  ("def fib : Nat → Nat\n  | 0 => 0\n  | 1 => 1\n  | n + 2 => fib n + fib (n + 1)",
   "  We define a function fib from Nat to Nat by fib 0 = 0, fib 1 = 1, and fib (n + 2) = fib n + fib (n + 1)."),
  ("def Apart {α : Type} (A B : Set α) : Prop := A ∩ B = ∅",
   "  Let A and B be sets.\n  We define Apart A B to mean that A ∩ B = ∅."),
  ("def UpperBound (S : Set Nat) (m : Nat) : Prop := ∀ x, x ∈ S → x ≤ m",
   "  Let S be a set of natural numbers.\n  Let m be a natural number.\n  \
     We define UpperBound S m to mean that for every x ∈ S, x ≤ m."),
  -- The order of the parameters is kept.
  ("def mixed (a : Nat) (b : Int) (c : Nat) : Int := a + b + c",
   "  Let a be a natural number.\n  Let b be an integer.\n  Let c be a natural number.\n  \
     We define mixed a b c to be a + b + c."),
  ("def swap' {α β : Type} (p : α × β) : β × α := (p.2, p.1)",
   "  Let p be an element of α × β.\n  We define swap' p to be (p.snd, p.fst).")]

set_option Elab.async false in
#eval show CommandElabM Unit from do
  for (lean, expected) in samples do
    let doc ← Reasons.inspect s!"open Distill\n{lean}"
    let some d := doc.declarations[0]? | throwError "nothing to say about {lean}"
    let english := d.fullEnglish?.getD ""
    unless ("\n".intercalate ((english.splitOn "\n").drop 1)) == expected do
      throwError "{lean}\n\nis said as\n\n{english}"
    -- Two things in one file cannot have the same name.
    let lean := "\n".intercalate ((lean.splitOn "\n").filter (!·.startsWith "@["))
    -- Reading it gives the same definition, up to the names of types and universes.
    let source := s!"open Distill Distill.English\nnamespace A\n{lean}\nend A\nnamespace B\n{english}\nend B\n\
      example : @A.{d.declName} = @B.{d.declName} := by\n  first | rfl | (funext n; fun_induction A.{d.declName} n <;> simp_all [B.{d.declName}])"
    let state ← liftIO <| IO.processCommands (Parser.mkInputContext source "definition.lean") {}
      (Command.mkState (← getEnv) {} {})
    for m in state.commandState.messages.toList do
      if m.severity == .error then throwError "{english}\n\nis not the same as\n\n{lean}\n\n{m.data}"

-- What the sentences do not say is shown as Lean.
set_option Elab.async false in
#eval show CommandElabM Unit from do
  for lean in ["def implicit {n : Nat} (m : Nat) : Prop := n = m", "def five : Int := 5"] do
    let doc ← Reasons.inspect s!"open Distill\n{lean}"
    let english := (doc.declarations[0]?.bind (·.fullEnglish?)).getD ""
    if (english.splitOn "We ").length > 1 then throwError "{lean}\n\nis not\n\n{english}"

-- The title, and the sentences of a command that only gives words.
set_option Elab.async false in
#eval show CommandElabM Unit from do
  for (lean, title, first) in [
      ("@[distill_noun \"upper bound of {S}\"] def Bound (S : Set Nat) (m : Nat) : Prop := ∀ x, x ∈ S → x ≤ m",
        "upper bound", "distill def Bound"),
      ("@[distill_name upper bound] def upper_bound (S : Set Nat) (m : Nat) : Prop := ∀ x, x ∈ S → x ≤ m",
        "upper bound", "distill def upper bound"),
      ("@[distill_name doubling] def twice (n : Nat) : Nat := n + n", "doubling", "distill def doubling"),
      -- The words that are explained do not explain themselves.
      ("distill phrase \"{a} and {b} are equally even\" (a b : Nat) := 2 ∣ a + b", "equally even",
        "distill phrase\n  Let a and b be natural numbers.\n  We say that a and b are equally even if 2 ∣ a + b."),
      ("distill adjective \"inhabited\" (A : Set α) := ∃ x, x ∈ A", "inhabited", "distill phrase"),
      ("distill operation \"double of {n}\" (n : Nat) := n + n", "double", "distill phrase")] do
    let doc ← Reasons.inspect s!"open Distill Distill.English\n{lean}"
    let some d := doc.declarations[0]? | throwError "nothing to say about {lean}"
    let english := d.fullEnglish?.getD ""
    unless d.title? == some title && (english ++ "\n").startsWith s!"{first}\n" do
      throwError "{lean}\n\nis called {d.title?} and said as\n\n{english}"
    if (english.splitOn "attribute").length > 1 then throwError "{english}\n\nhas Lean in it"
    let state ← liftIO <| IO.processCommands (Parser.mkInputContext s!"open Distill Distill.English\n{english}" "words.lean") {}
      (Command.mkState (← getEnv) {} {})
    for m in state.commandState.messages.toList do
      if m.severity == .error then throwError "{english}\n\n{m.data}"

end Distill.Tests.Definitions
