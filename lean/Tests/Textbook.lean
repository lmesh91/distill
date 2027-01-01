import Tests.Reasons

/-!
# Definitions from textbooks

`tests/textbook/definitions.md` is the test. What follows here is what has to stay true when a definition is written in another way, and
what may not be accepted.
-/

namespace Distill.Tests.Textbook

open Lean Elab Command Distill Distill.Core

private def header := "import Distill\nopen Distill Distill.Set Distill.English\nset_option linter.unusedVariables false\n"

/-- The errors and the warnings of a file. -/
private def problemsOf (source : String) : CommandElabM (List String) := do
  let input := Parser.mkInputContext ((header ++ source).dropPrefix "import Distill\n").toString "textbook.lean"
  let state := { Command.mkState (← getEnv) {} (Elab.async.set {} true) with infoState := { enabled := true } }
  let s ← IO.processCommands input {} state
  s.commandState.messages.toList.filterMapM fun m => do
    if m.severity == .information then return none
    return some (← m.data.toString)

private def has (text words : String) : Bool := (text.splitOn words).length > 1

private def report (wrong : Array String) : CommandElabM Unit :=
  unless wrong.isEmpty do throwError "{"\n\n".intercalate wrong.toList}"

/-! ## The page -/

private structure Section where
  title : String
  text : String
  lean? : Option String
  /-- What a reader does next: a theorem in English that uses the words and symbols of the definition. -/
  use? : Option String

/-- Each heading with the block that has its definition. What is written around the blocks is for people. A line that goes on is one line. -/
private def sectionsOf (page : String) : Except String (List Section) :=
  ((("\n" ++ page).splitOn "\n## ").drop 1).mapM fun part => do
    let (title, rest) := match part.splitOn "\n" with | t :: rest => (t, "\n".intercalate rest) | [] => ("", "")
    -- Every second piece is a block.
    let blocks := (rest.splitOn "```").zipIdx.filterMap fun (b, i) => if i % 2 == 1 then some b else none
    let block (kind : String) := (blocks.find? (·.startsWith (kind ++ "\n"))).map fun b => (b.dropPrefix (kind ++ "\n")).toString
    let some text := block "text" | throw s!"'{title}' has no block that begins with ```text"
    let lines := (text.splitOn "\n").filter (·.trimAscii.toString != "")
    let whole := lines.foldl (init := []) fun found line =>
      if line.startsWith " " && !found.isEmpty then found.dropLast ++ [found.getLast! ++ " " ++ line.trimAscii.toString] else found ++ [line]
    return { title, text := "\n".intercalate (s!"distill def {title.decapitalize}" :: whole.map ("  " ++ ·)) ++ "\n", lean? := block "lean", use? := block "distill" }

run_cmd do
  let page ← IO.FS.readFile "../tests/textbook/definitions.md"
  let mut wrong := #[]
  let mut read : Nat := 0
  for s in ← ofExcept (sectionsOf page) do
    match s.lean? with
    | some lean =>
      read := read + 1
      let problems ← problemsOf (s.text ++ "\n" ++ lean)
      unless problems.isEmpty do wrong := wrong.push s!"[{s.title}] {problems}\n{s.text}"
      match s.use? with
      | some use =>
        let problems ← problemsOf (s.text ++ "\n" ++ use)
        unless problems.isEmpty do wrong := wrong.push s!"[{s.title}] cannot be used: {problems}\n{use}"
      | none => wrong := wrong.push s!"[{s.title}] needs a theorem in English that uses it"
    | none => if (← problemsOf s.text).isEmpty then wrong := wrong.push s!"[{s.title}] is read now. Say below it what follows from it."
  report wrong
  if read < 7 then throwError "only {read} definitions were found"

/-! ## Other ways to write a field

Each of them says that 0 and 1 are different, and then no field has one element. -/

private def field (elements first : String) : String := s!"distill def field
  A field is a set K with binary operations + and * and {elements} 0 and 1 such that for all a, b, c ∈ K:
{first}  Addition.
  - (a + b) + c = a + (b + c).
  - a + b = b + a.
  - a + 0 = a.
  - There exists x ∈ K such that a + x = 0.
  Multiplication.
  - (a * b) * c = a * (b * c).
  - a * b = b * a.
  - a * 1 = a.
  - If a ≠ 0, then there exists x ∈ K such that a * x = 1.
  Distributivity.
  - a * (b + c) = a * b + a * c.
"

private def oneElement (distinct : String) : String := s!"@[instance_reducible] def oneElement : Field Unit where
  toAdd := ⟨fun _ _ => ()⟩
  toMul := ⟨fun _ _ => ()⟩
  toZero := ⟨()⟩
  toOne := ⟨()⟩
{distinct}  fieldAddition1 := by intros; rfl
  fieldAddition2 := by intros; rfl
  fieldAddition3 := by intros; rfl
  fieldAddition4 := by intro; exact ⟨(), rfl⟩
  fieldMultiplication1 := by intros; rfl
  fieldMultiplication2 := by intros; rfl
  fieldMultiplication3 := by intros; rfl
  fieldMultiplication4 := by intros; exact ⟨(), rfl⟩
  fieldDistributivity1 := by intros; rfl
"

run_cmd do
  let mut wrong := #[]
  for (elements, first, law) in [("distinct elements", "", "fieldDistinct"), ("elements", "  - (0 : K) ≠ 1.\n", "fieldLaw1"),
      ("elements", "  - 0 ≠ 1.\n", "fieldLaw1"), ("elements", "  - 1 ≠ 0.\n", "fieldLaw1"), ("elements", "  - ¬ (0 = 1).\n", "fieldLaw1")] do
    let source := field elements first
    let distinct := if has first "1 ≠ 0" then "1 ≠ (0 : K)" else "(0 : K) ≠ 1"
    let problems ← problemsOf (source ++ s!"example [Field K] : {distinct} := Field.{law}\n")
    unless problems.isEmpty do wrong := wrong.push s!"{elements}\n{first}{problems}"
    if (← problemsOf (source ++ oneElement s!"  {law} := by decide\n")).isEmpty then
      wrong := wrong.push s!"{elements}\n{first}allows a field with one element"
  -- And without that there is one. Otherwise nothing above would show anything.
  let problems ← problemsOf (field "elements" "" ++ oneElement "")
  unless problems.isEmpty do wrong := wrong.push s!"one element is not enough for the other laws: {problems}"
  report wrong

/-! ## What is understood is what is declared

`(1 : Int) - 2 = 0` is false, and Lean prints it as `1 - 2 = 0`, which is true of natural numbers. It has to be about integers wherever a
definition can have a claim, and so has everything else that is printed in fewer words than it has. -/

private def places : List (String × String × String) := [
  ("an assumption of a definition", "distill def it
  Let n be a natural number.
  Suppose that CLAIM.
  We define it n to be n.", "example : it = fun (n : Nat) (_ : CLAIM) => n := rfl"),
  ("a property", "distill def it
  Let n be a natural number.
  We define it n to mean that CLAIM.", "example : it 0 = (CLAIM) := rfl"),
  ("a law of a set", "distill def thing
  A thing is a set K with an element 0 such that:
  - CLAIM.", "example [Thing K] : CLAIM := Thing.thingLaw1 K"),
  ("a condition", "distill def thing
  A thing consists of an integer x such that CLAIM.", "example (i : Thing) : CLAIM := i.law"),
  ("one of several conditions", "distill def thing
  A thing consists of an integer x such that:
  - x = x.
  - CLAIM.", "example (i : Thing) : CLAIM := i.law2"),
  ("a relation", "structure P where
  x : Int
distill instance
  Let p and q be elements of P.
  We define p ≤ q to mean that CLAIM.", "example (p q : P) : (p ≤ q) = (CLAIM) := rfl")]

run_cmd do
  let mut wrong := #[]
  for (place, source, use) in places do
    for (claim, other) in [("(1 : Int) - 2 = 0", "(1 : Nat) - 2 = 0"), ("(1 : Rat) / 2 = 0", "(1 : Nat) / 2 = 0"),
        ("(5 : Fin 5) = 0", "(5 : Nat) = 0")] do
      let made := source.replace "CLAIM" claim ++ "\n"
      let problems ← problemsOf (made ++ use.replace "CLAIM" claim ++ "\n")
      unless problems.isEmpty do wrong := wrong.push s!"[{place}] {claim}: {problems}"
      if (← problemsOf (made ++ use.replace "CLAIM" other ++ "\n")).isEmpty then wrong := wrong.push s!"[{place}] {claim} became {other}"
  report wrong

/-! ## What is refused -/

private def refused : List (String × String × String) := [
  ("a line that nothing would use", "cannot depend on anything", "distill def phantom
  Suppose that False.
  A phantom is a set K with a relation ≤ such that for all a ∈ K:
  - a ≤ a."),
  ("an operation as a relation", "is an operation", "distill def thing
  A thing is a set K with a relation + such that for all a, b ∈ K:
  - a + b = b + a."),
  ("a relation as an operation", "is a relation", "distill def thing
  A thing is a set K with a binary operation ≤ such that for all a ∈ K:
  - a ≤ a."),
  ("a symbol twice", "there twice", "distill def thing
  A thing is a set K with binary operations + and + such that for all a, b ∈ K:
  - a + b = b + a."),
  ("laws about another set", "about elements of 'K'", "distill def thing
  A thing is a set K with a relation ≤ such that for all a ∈ G:
  - a ≤ a."),
  ("an object that nothing introduces", "nothing says", "distill def numbers
  The numbers are defined inductively by the following rules:
  - If n is a number, then node(n, m) is a number."),
  ("an object that is left out", "every object of this rule", "distill def numbers
  The numbers are defined inductively by the following rules:
  - If n and m are numbers, then node(n) is a number."),
  ("the only others", "has to be the same", "distill def trees
  The trees are defined inductively by the following rules:
  - Leaf is a tree.
  These are the only bushes.")]

run_cmd do
  let mut wrong := #[]
  for (what, because, source) in refused do
    let problems ← problemsOf (source ++ "\n")
    unless problems.any (has · because) do wrong := wrong.push s!"[{what}] {problems}"
  report wrong

/-! ## Written from Lean

The names are those of Lean, and no reader sees them. -/

private def fromLean : List (String × String) := [
  ("class Ring' (R : Type u) extends Add R, Mul R, Zero R, One R where
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  add_zero : ∀ a : R, a + 0 = a
  exists_neg : ∀ a : R, ∃ b : R, a + b = 0",
"distill def ring'
  A ring' is a set R with binary operations + and * and elements 0 and 1 such that for all a, b, c ∈ R:
  - (a + b) + c = a + (b + c).
  - a + b = b + a.
  - a + 0 = a.
  - There exists b ∈ R such that a + b = 0."),
  ("class OrderedSet (P : Type u) extends LE P where
  refl : ∀ a : P, a ≤ a
  trans : ∀ a b c : P, a ≤ b → b ≤ c → a ≤ c",
"distill def ordered set
  An ordered set is a set P with a relation ≤ such that for all a, b, c ∈ P:
  - a ≤ a.
  - If a ≤ b and b ≤ c, then a ≤ c."),
  -- The operations are given, and the class says what they do.
  ("class IsRing (R : Type u) [Add R] [Mul R] [Zero R] [One R] : Prop where
  add_comm : ∀ a b : R, a + b = b + a
  mul_add : ∀ a b c : R, a * (b + c) = a * b + a * c
  distinct : (0 : R) ≠ 1",
"distill def ring
  A ring is a set R with binary operations + and * and elements 0 and 1 such that for all a, b, c ∈ R:
  - a + b = b + a.
  - a * (b + c) = a * b + a * c.
  - 0 ≠ 1."),
  ("class IsBoolean (R : Type u) [Add R] [Mul R] [Zero R] [One R] : Prop where
  zero_ne_one : (0 : R) ≠ 1
  mul_self : ∀ a : R, a * a = a",
"distill def boolean
  A boolean is a set R with binary operations + and * and distinct elements 0 and 1 such that for all a ∈ R:
  - a * a = a."),
  -- As Mathlib builds a field. What it begins with has words, or its name is one.
  ("class Ring (R : Type u) extends Add R, Mul R, Zero R, One R where
  add_comm : ∀ a b : R, a + b = b + a
class CommRing (R : Type u) extends Ring R where
  mul_comm : ∀ a b : R, a * b = b * a",
"distill def comm ring
  A comm ring is a ring R such that for all a, b ∈ R:
  - a * b = b * a."),
  ("class Ring (R : Type u) extends Add R, Mul R, Zero R, One R where
  add_comm : ∀ a b : R, a + b = b + a
class DivisionRing (K : Type u) extends Ring K, Inv K where
  mul_inv : ∀ a : K, a ≠ 0 → a * a⁻¹ = 1",
"distill def division ring
  A division ring is a ring K with a unary operation ⁻¹ such that for all a ∈ K:
  - If a ≠ 0, then a * a⁻¹ = 1."),
  ("class Ring (R : Type u) extends Add R, Mul R, Zero R, One R where
  add_comm : ∀ a b : R, a + b = b + a
class CommRing (R : Type u) extends Ring R where
  mul_comm : ∀ a b : R, a * b = b * a
class DivisionRing (K : Type u) extends Ring K, Inv K where
  mul_inv : ∀ a : K, a ≠ 0 → a * a⁻¹ = 1
class Field (K : Type u) extends CommRing K, DivisionRing K",
"distill def field
  A field is a comm ring K that is also a division ring."),
  ("structure Interval where\n  lo : Int\n  hi : Int\n  ordered : lo ≤ hi",
    "distill def interval\n  An interval consists of integers lo and hi such that lo ≤ hi."),
  ("structure Point where\n  x : Int\n  n : Nat", "distill def point\n  A point consists of an integer x and a natural number n."),
  ("inductive Expression where\n  | zero\n  | sum (a b : Expression)\n  | power (a : Expression) (n : Int)",
"distill def expressions
  The expressions are defined inductively by the following rules:
  - Zero is an expression.
  - If a and b are expressions, then sum(a, b) is an expression.
  - If a is an expression and n is an integer, then power(a, n) is an expression.
  These are the only expressions.")]

run_cmd do
  let mut wrong := #[]
  for (lean, expected) in fromLean do
    let doc ← Reasons.inspect s!"open Distill\n{lean}"
    let some d := doc.declarations.back? | throwError "nothing to say about {lean}"
    let english := d.fullEnglish?.getD ""
    let isExact := d.englishHeader?.any (· matches .exact ..)
    if english != expected || !isExact then wrong := wrong.push s!"{lean}\n\nis said as\n\n{english}\n({if isExact then "the same" else "not the same"})"
  unless wrong.isEmpty do throwError "{"\n\n".intercalate wrong.toList}"

/-! ## Several declarations that are one definition

A class of operations, the instances that give them their symbols, and the laws. The reader sees one definition, and reading it has to
declare all of them again, each as it was. -/

private def operations := "class RingOps (R : Type u) where
  add : R → R → R
  mul : R → R → R
  zero : R"

private def symbols := "instance [RingOps R] : Add R := ⟨RingOps.add⟩
instance [RingOps R] : Mul R := ⟨RingOps.mul⟩
instance [RingOps R] : Zero R := ⟨RingOps.zero⟩"

private def laws := "class Ring' (R : Type u) extends RingOps R where
  add_comm : ∀ a b : R, a + b = b + a
  mul_add : ∀ a b c : R, a * (b + c) = a * b + a * c
  add_zero : ∀ a : R, a + 0 = a"

private def lawsOnly := laws.replace "Ring' (R : Type u) extends RingOps R where" "Ring' (R : Type u) [RingOps R] : Prop where"

private def oneDefinition := "distill def ring'
  A ring' is a set R with binary operations + and * and an element 0 such that for all a, b, c ∈ R:
  - a + b = b + a.
  - a * (b + c) = a * b + a * c.
  - a + 0 = a."

/-- The definitions that a reader sees. -/
private def definitionsOf (parts : List String) : CommandElabM (Array InteractiveDecl) :=
  return (← Reasons.inspect ("open Distill\n" ++ "\n".intercalate parts)).declarations

run_cmd do
  let mut wrong := #[]
  for parts in [[operations, symbols, laws], [operations, symbols, lawsOnly],
      [operations, symbols.replace "instance [RingOps R] : Mul" "instance mulOfRing [RingOps R] : Mul" |>.replace
        "instance [RingOps R] : Add" "instance addOfRing [RingOps R] : Add" |>.replace
        "instance [RingOps R] : Zero" "instance zeroOfRing [RingOps R] : Zero", laws]] do
    let source := "\n".intercalate parts
    let #[d] ← definitionsOf parts | do wrong := wrong.push s!"not one definition:\n{source}"; continue
    let isExact := d.englishHeader?.any (· matches .exact ..)
    unless d.fullEnglish? == some oneDefinition && isExact do wrong := wrong.push s!"{source}\nis said as\n{d.fullEnglish?}"
    unless d.span.startLine == 1 && d.span.endLine == 1 + (source.splitOn "\n").length - 1 do wrong := wrong.push s!"{repr d.span} is not all of it"
    -- And back: the English takes the place of all of them, and its Lean is all of them.
    let english := s!"{d.leanDetails?.getD ""}\n{oneDefinition}\n"
    let uses := "example [Ring' R] (a b : R) : a + b = b + a := Ring'.add_comm a b\nexample [RingOps R] : Mul R := inferInstance\n"
    let uses := if parts.contains lawsOnly then uses.replace "[Ring' R]" "[RingOps R] [Ring' R]" else uses
    let problems ← problemsOf (english ++ uses)
    unless problems.isEmpty do wrong := wrong.push s!"{english}\n{problems}"
    let again ← Reasons.inspect ("open Distill Distill.English\n" ++ english)
    let #[e] := again.declarations | do wrong := wrong.push s!"{again.declarations.map (·.declName)} are seen in\n{english}"; continue
    let some lean := e.leanHeader? | do wrong := wrong.push s!"no Lean for\n{english}"; continue
    unless has lean.source "class RingOps" && has lean.source "Add R" && has lean.source "class Ring'" do wrong := wrong.push lean.source
    let problems ← problemsOf (lean.source ++ "\n" ++ uses)
    unless problems.isEmpty do wrong := wrong.push s!"{lean.source}\n{problems}"
  -- If something about them is different, a reader has to see it.
  for (what, parts) in [
      ("a comment", [operations, "-- This is important.", symbols, laws]),
      ("documentation", [operations, "/-- The sum -/", symbols, laws]),
      ("an attribute", ["@[ext] " ++ operations, symbols, laws]),
      ("another operation", [operations ++ "\n  one : R", symbols, laws]),
      ("no symbol for one of them", [operations, "\n".intercalate ((symbols.splitOn "\n").take 2), laws.replace "0" "RingOps.zero"]),
      ("a symbol for something else", [operations, symbols.replace "⟨RingOps.mul⟩" "⟨fun a b => RingOps.mul b a⟩", laws]),
      ("symbols that change places", [operations, (symbols.replace "RingOps.mul⟩" "RingOps.x⟩" |>.replace "RingOps.add⟩" "RingOps.mul⟩" |>.replace
        "RingOps.x⟩" "RingOps.add⟩"), laws]),
      ("a default", [operations.replace "zero : R" "zero : R\n  two : R := zero", symbols, laws]),
      ("a priority", [operations, symbols.replace "instance [RingOps R] : Zero" "instance (priority := low) [RingOps R] : Zero", laws]),
      ("a comment in a line of its own class", [operations.replace "add : R → R → R" "add : R → R → R -- the sum", symbols, laws]),
      ("a comment inside an instance", [operations, symbols.replace ":= ⟨RingOps.mul⟩" ":= /- the product -/ ⟨RingOps.mul⟩", laws]),
      ("a theorem that names the operations", [operations, symbols, laws, "theorem o [RingOps R] (a : R) : a = a := rfl"]),
      ("another class with the same operations", [operations, symbols, laws, "class Other (R : Type u) extends RingOps R where\n  c : ∀ a : R, a = a"]),
      ("one of the operations by its name", [operations, symbols, laws, "example [Ring' R] (a b : R) : RingOps.add a b = a + b := rfl"]),
      ("something between them", [operations, "example : 1 = 1 := rfl", symbols, laws]),
      ("a class about something else", [operations, symbols, "class Other (R : Type u) extends Add R where\n  add_comm : ∀ a b : R, a + b = b + a"])] do
    let seen ← definitionsOf parts
    unless seen.any (·.declName == "RingOps") || seen.any (·.englishText == oneDefinition.replace "+ and *" "* and +") do
      wrong := wrong.push s!"{what} is not seen: {seen.map (·.englishText)}"
  unless wrong.isEmpty do throwError "{"\n\n".intercalate wrong.toList}"

end Distill.Tests.Textbook
