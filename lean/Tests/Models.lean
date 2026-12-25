import Distill

/-!
# Models

Whether Lean says what the English says cannot be found out by reading the Lean again: a mistake that was made before the first expression
is in both. So this asks what a mathematician would ask. Which sets are there that satisfy the definition? The empty set, a set with one
element, and the field with two elements, where 2 = 0, tell a definition from most of the ones that look like it.

Each definition has a model that it must have, or one that it must not have, for what the English says.
-/

namespace Distill.Tests.Models

open Lean Elab Command Distill Distill.English

private def errorsOf (source : String) : CommandElabM (Array String) := do
  let source := "open Distill Distill.English\nset_option linter.unusedVariables false\n" ++ source
  let result ← IO.processCommands (Parser.mkInputContext source "models.lean") {} (Command.mkState (← getEnv) {} {})
  result.commandState.messages.toArray.filter (·.severity == .error) |>.mapM (·.data.toString)

private def report (wrong : Array String) : CommandElabM Unit :=
  unless wrong.isEmpty do throwError "{"\n\n".intercalate wrong.toList}"

/-! ## The field with two elements -/

private def field (law : String) := s!"distill def special field
  A special field is a set K with binary operations + and * and distinct elements 0 and 1 such that for all a, b, c ∈ K:
{law}  - (a + b) + c = a + (b + c).
  - a + b = b + a.
  - a + 0 = a.
  - There exists x ∈ K such that a + x = 0.
  - (a * b) * c = a * (b * c).
  - a * b = b * a.
  - a * 1 = a.
  - If a ≠ 0, then there exists x ∈ K such that a * x = 1.
  - a * (b + c) = a * b + a * c.
"

/-- `Fin 2` with `count` laws after the one that says that 0 and 1 are different -/
private def twoElements (count : Nat) : String :=
  let laws := (List.range count).map fun i => s!"  specialFieldLaw{i + 1} := by decide\n"
  "@[instance_reducible] def two : SpecialField (Fin 2) where
  toAdd := ⟨fun a b => a + b⟩
  toMul := ⟨fun a b => a * b⟩
  toZero := ⟨0⟩
  toOne := ⟨1⟩
  specialFieldDistinct := by decide
" ++ String.join laws

run_cmd do
  let mut wrong := #[]
  -- It is a field.
  let errors ← errorsOf (field "" ++ twoElements 9)
  unless errors.isEmpty do wrong := wrong.push s!"the field with two elements is no field: {errors}"
  -- In it, 1 + 1 = 0.
  for law in ["  - 1 + 1 ≠ 0.\n", "  - (1 + 1) + (1 + 1) ≠ 1 + 1.\n", "  - 0 ≠ 1 + 1.\n", "  - a + a = 0 only if a = 0.\n"] do
    if (← errorsOf (field law ++ twoElements 10)).isEmpty then wrong := wrong.push s!"has a model with two elements: {law}"
  for law in ["  - 1 + 1 = 0.\n", "  - a + a = 0.\n"] do
    let errors ← errorsOf (field law ++ twoElements 10)
    unless errors.isEmpty do wrong := wrong.push s!"has no model with two elements: {law}{errors}"
  -- Nobody has said what 2 is.
  for law in ["  - 2 + 2 ≠ 2.\n", "  - 2 ≠ 0.\n", "  - 1 ≠ 2.\n", "  - 5 < 7.\n"] do
    if (← errorsOf (field law)).isEmpty then wrong := wrong.push s!"is read: {law}"
  -- And if somebody does say it
  let errors ← errorsOf (field "  - (2 : Nat) + 2 ≠ 2.\n" ++ twoElements 10)
  unless errors.isEmpty do wrong := wrong.push s!"a law about natural numbers: {errors}"
  report wrong

/-! ## The same in theorems and proofs -/

run_cmd do
  let ring := "distill def ring
  A ring is a set R with binary operations + and * and elements 0 and 1 such that for all a, b ∈ R:
  - a + b = b + a.
"
  let mut wrong := #[]
  for (statement, isRead) in [("Then 0 + 1 = 1 + 0.", true), ("Then 2 + 2 ≠ 2.", false), ("Suppose that 2 = 1.\n  Then 0 = 1.", false),
      ("Then 1 = 2 or 1 ≠ 2.", false), ("Then (2 : Nat) = 2.", true), ("Let n be a natural number.\n  Then n + 2 = 2 + n.", true)] do
    let errors ← errorsOf (ring ++ s!"distill theorem t\n  Let R be a ring.\n  {statement}\nproof\n  Proof omitted.\n")
    unless errors.isEmpty == isRead do wrong := wrong.push s!"{statement}: {errors}"
  -- What was read is about the ring.
  let errors ← errorsOf (ring ++ "distill theorem t
  Let R be a ring.
  Then 0 + 1 = 1 + 0.
proof
  By the definition of ring, 0 + 1 = 1 + 0.
example (R : Type) [Ring R] : (0 : R) + 1 = 1 + 0 := t R
")
  unless errors.isEmpty do wrong := wrong.push s!"not about the ring: {errors}"
  if (← errorsOf (ring ++ "example (R : Type) [Ring R] (a : R) : a = a := by\n  We have 2 + 2 ≠ 2.\n  Then a = a.\n")).isEmpty then
    wrong := wrong.push "read in a proof"
  report wrong

/-! ## The same in every kind of sentence

Lean finishes "if P, then Q" before the sentence around it, and with that it chooses the numbers. A review found that everything here was
about natural numbers, and that "If 1 + 1 = 0, then 0 = 1" was a verified theorem about rings. -/

private def around : List String := ["_", "If a = 0, then _", "If _, then a = a", "Either _ or a = a", "a = a whenever _", "_ implies a = a",
  "a = a if _", "For every b ∈ R, _", "There exists b ∈ R such that b = a and _", "a = a and _", "a = a or _",
  "for every natural number n, _", "_ or a = a", "It is not true that _", "_ if and only if a = a"]

private def ring := "distill def ring
  A ring is a set R with binary operations + and * and elements 0 and 1 and relations ∣ and < such that for all a, b ∈ R:
  - a + b = b + a.
"

run_cmd do
  let mut wrong := #[]
  let decapitalized (s : String) (claim : String) := s.replace "_" claim
  for context in around do
    -- In `Fin 2`, where `∣` and `<` never hold, and in `Nat`, these are different.
    for claim in ["1 + 1 = 0", "0 < 1", "1 divides 0", "0 + 1 = 1"] do
      let said := decapitalized context claim
      let source := ring ++ s!"distill theorem t\n  Let R be a ring.\n  Let a ∈ R.\n  Then {said.decapitalize}.\nproof\n  Proof omitted.\n
open Lean Elab Command in
run_cmd do
  let some info := (← getEnv).find? `t | throwError \"no theorem\"
  if (info.type.find? fun e => e.isAppOf ``OfNat.ofNat && (e.getAppArgs[0]?.any (·.isConstOf ``Nat))).isSome then throwError \"natural numbers\"
"
      let errors ← errorsOf source
      unless errors.isEmpty do wrong := wrong.push s!"{said}: {errors}"
    let said := decapitalized context "2 + 2 ≠ 2"
    if (← errorsOf (ring ++ s!"distill theorem t\n  Let R be a ring.\n  Let a ∈ R.\n  Then {said.decapitalize}.\nproof\n  Proof omitted.\n")).isEmpty then
      wrong := wrong.push s!"read: {said}"
    if (← errorsOf (ring ++ s!"distill theorem t\n  Let R be a ring.\n  Let a ∈ R.\n  Suppose that {said.decapitalize}.\n  Then a = a.\nproof\n  Proof omitted.\n")).isEmpty then
      wrong := wrong.push s!"assumed: {said}"
    let law := said.replace "∈ R" "∈ K"
    if (← errorsOf (field s!"  - {law}.\n")).isEmpty then wrong := wrong.push s!"a law: {law}"
  report wrong

/-! ## Where the set comes from

The next review found that a set can be introduced in the sentence itself. There is no `R` around "For every ring R, 1 + 1 ≠ 0", and
that was a verified theorem about natural numbers. So what a numeral can be about is decided where the numeral is. -/

run_cmd do
  let mut wrong := #[]
  let after := "
open Lean Elab Command in
run_cmd do
  let some info := (← getEnv).find? `t | throwError \"no theorem\"
  if (info.type.find? fun e => e.isAppOf ``OfNat.ofNat && (e.getAppArgs[0]?.any (·.isConstOf ``Nat))).isSome then throwError \"natural numbers\"
"
  let about (lines : List String) := ring ++ "distill theorem t\n" ++ String.join (lines.map (s!"  {·}\n")) ++ "proof\n  Proof omitted.\n"
  -- These are about the ring.
  for lines in [["For every ring R, 1 + 1 ≠ 0."], ["For all rings R, 1 + 1 ≠ 0."], ["For every ring R, if 1 + 1 = 0, then 0 = 1."],
      ["For every ring R, 0 is not equal to 1 + 1."], ["Let P be a proposition.", "Suppose that if 1 + 1 ≠ 0, then P for every ring R.", "Then P."],
      ["For every ring R, 1 divides 0."], ["For every ring R, either 1 = 0 or 1 ≠ 0."]] do
    let errors ← errorsOf (about lines ++ after)
    -- Another reading is no mistake, if it asks.
    unless errors.isEmpty || errors.any (fun e => (e.splitOn "does not say which number").length > 1) do wrong := wrong.push s!"{lines}: {errors}"
  -- Nobody can know what these are about.
  for lines in [["Let R be a ring.", "Then for every ring S, 1 + 1 ≠ 0."], ["Let R be a ring.", "Suppose that 1 + 1 ≠ 0.", "Then for every ring S, 1 + 1 ≠ 0."],
      ["Let R and S be rings.", "Then 1 + 1 ≠ 0."], ["For every ring R, for every ring S, 1 = 1."], ["For every ring R, 2 ≠ 0."]] do
    let errors ← errorsOf (about lines)
    unless errors.any (fun e => (e.splitOn "does not say which number").length > 1) do wrong := wrong.push s!"nobody is asked: {lines}: {errors}"
  -- In a proof, too, and for a name that is given to something
  let steps (lines : List String) := ring ++ "distill theorem t\n  Let R be a ring.\n  Let a ∈ R.\n  Then a = a.\nproof\n" ++ String.join (lines.map (s!"  {·}\n"))
  for lines in [["Let x = 1 + 1.", "Then x ≠ 0.", "Then a = a."], ["Then 1 + 1 ≠ 0.", "Then a = a."], ["Letting x = 1 + 1, x ≠ 0.", "Then a = a."]] do
    if (← errorsOf (steps lines)).isEmpty then wrong := wrong.push s!"proved: {lines}"
  -- A kind of numbers that the file has defined, but not all of the numerals
  let bits := "distill def bits\n  The bits are defined inductively by the following rules:\n  - 0 is a bit.\n  - If n is a bit, then S(n) is a bit.\n"
  for claim in ["0 ≠ 1", "0 + 0 = 0 and 0 ≠ 1", "0 < 1"] do
    if (← errorsOf (bits ++ s!"distill theorem t\n  Then {claim}.\nproof\n  Then {claim}.\n")).isEmpty then wrong := wrong.push s!"after bits: {claim}"
  -- Numbers are still numbers.
  for claim in ["2 + 2 = 4", "there exists a natural number n such that n = 3", "for every integer n, n + 0 = n"] do
    let errors ← errorsOf (ring ++ s!"distill theorem t\n  Then {claim}.\nproof\n  Proof omitted.\n")
    unless errors.isEmpty do wrong := wrong.push s!"numbers: {claim}: {errors}"
  report wrong

/-! ## An exponent is a natural number

Nobody has to say that. The base is still a number of the ring. -/

run_cmd do
  let powers := "class Fld (K : Type u) extends Add K, Mul K, Zero K, One K, Pow K Nat where\n  c : ∀ a b : K, a + b = b + a\n"
  let mut wrong := #[]
  for claim in ["a ^ 1 = a ^ 1", "if a = 0, then a ^ 2 = a * a", "1 ^ 2 = 1", "(1 + 1) ^ 2 = 1 + 1"] do
    let errors ← errorsOf (powers ++ s!"distill theorem t\n  Let K be a fld.\n  Let a ∈ K.\n  Then {claim}.\nproof\n  Proof omitted.\n
open Lean Elab Command in
run_cmd do
  let some info := (← getEnv).find? `t | throwError \"no theorem\"
  let isBase (e : Expr) := e.isAppOf ``HPow.hPow && (e.getAppArgs[0]?.any (·.isConstOf ``Nat))
  if (info.type.find? isBase).isSome then throwError \"natural numbers\"
")
    unless errors.isEmpty do wrong := wrong.push s!"{claim}: {errors}"
  report wrong

/-! ## What a name and a symbol stand for -/

run_cmd do
  let mut wrong := #[]
  for (what, source) in [
      ("a letter that is an element", "distill def thing\n  A thing is a set M with a binary operation * and an element e such that for all a, e ∈ M:\n  - e * a = a.\n"),
      ("a law that takes the element", "distill def thing\n  A thing is a set M with a binary operation * and an element e such that for all a ∈ M:\n  - There exists e ∈ M such that a * e = a.\n"),
      ("a letter twice", "distill def thing\n  A thing is a set M with a binary operation * such that for all a, a ∈ M:\n  - a * a = a.\n"),
      ("a letter that is the set", "distill def thing\n  A thing is a set M with a binary operation * such that for all M ∈ M:\n  - M * M = M.\n"),
      ("a member that is taken", "distill def thing\n  A thing consists of integers a and b such that there exists an integer a such that a = b.\n"),
      ("a word that is taken", "distill def integer\n  An integer is a set K with a binary operation + such that for all a ∈ K:\n  - a + a = a.\n"),
      ("a word that is taken", "distill def set\n  A set is a set K with a binary operation + such that for all a ∈ K:\n  - a + a = a.\n"),
      ("numbers of no kind", "distill def thing\n  A thing consists of integers a and b such that for all x, x + 0 = x.\n")] do
    if (← errorsOf source).isEmpty then wrong := wrong.push s!"{what}: {source}"
  let orders := "distill def poset\n  A poset is a set P with a relation ≤ such that for all a ∈ P:\n  - a ≤ a.
distill def spot\n  A spot is a set P with a relation ≤ such that for all a, b ∈ P:\n  - If a ≤ b, then b ≤ a.\n"
  if (← errorsOf (orders ++ "distill theorem t\n  Let P be a poset.\n  Let a, b ∈ P.\n  Suppose that a ≤ b.\n  Suppose that P is a spot.\n  Then b ≤ a.\nproof\n  Proof omitted.\n")).isEmpty then
    wrong := wrong.push "two meanings of ≤"
  let bands (symbol : String) := s!"distill def left band\n  A left band is a set P with a binary operation {symbol} such that for all a, b ∈ P:\n  - a {symbol} b = a.
distill def commutative band\n  A commutative band is a set P with a binary operation {symbol} such that for all a, b ∈ P:\n  - a {symbol} b = b {symbol} a.
distill theorem t\n  Let P be a left band.\n  Suppose that P is a commutative band.\n  Let a, b ∈ P.\n  Then a {symbol} b = b {symbol} a.\nproof\n  Proof omitted.\n"
  for symbol in ["*", "∩", "∪", "\\", "<", "++"] do
    let relation (s : String) := if symbol == "<" then (s.replace "binary operation" "relation").replace "a < b = a" "a < b" |>.replace "a < b = b < a" "if a < b, then b < a" else s
    let errors ← errorsOf (relation (bands symbol))
    unless errors.any fun e => (e.splitOn "two meanings").length > 1 do wrong := wrong.push s!"two meanings of {symbol}: {errors}"
  for name in ["Int", "Nat", "Bool"] do
    if (← errorsOf (orders ++ s!"distill theorem t\n  Suppose that {name} is a poset.\n  Then 1 = 1.\nproof\n  Proof omitted.\n")).isEmpty then
      wrong := wrong.push s!"another {name}"
  -- Two definitions that know nothing of each other
  let errors ← errorsOf "distill def adder\n  An adder is a set G with a binary operation + such that for all a, b ∈ G:\n  - a + b = b + a.
distill def multiplier\n  A multiplier is a set G with a binary operation * such that for all a, b ∈ G:\n  - a * b = b * a.
distill def near ring\n  A near ring is an adder R that is also a multiplier.
distill theorem t\n  Let R be a near ring.\n  Let a, b ∈ R.\n  Then a * b = b * a and a + b = b + a.\nproof\n  Proof omitted.\n"
  unless errors.isEmpty do wrong := wrong.push s!"both: {errors}"
  for right in ["Then for all x ∈ P, x ≤ x.", "Then for every x ∈ P, there exists y ∈ P such that x ≤ y."] do
    let errors ← errorsOf (orders ++ s!"distill theorem t\n  Let P be a poset.\n  {right}\nproof\n  Proof omitted.\n")
    unless errors.isEmpty do wrong := wrong.push s!"{right}: {errors}"
  report wrong

/-! ## The second meaning is inside a sentence, or in a definition -/

run_cmd do
  let mut wrong := #[]
  let head := "class Semi (M : Type) extends Mul M where
  assoc : ∀ a b c : M, a * b * c = a * (b * c)
class Comm (M : Type) extends Mul M where
  comm : ∀ a b : M, a * b = b * a
attribute [distill_name semigroup] Semi
attribute [distill_name magma] Comm
"
  let ask (text : String) := errorsOf (head ++ text)
  for text in ["distill theorem t\n  Let P be a semigroup.\n  Then ∀ [Comm P] (a b : P), a * b = b * a.\nproof\n  Proof omitted.",
      "distill theorem t\n  Let P be a semigroup.\n  Then there exists x : Comm P such that for every a : P, a * a = a.\nproof\n  Proof omitted.",
      "distill def central (P : Type) [Semi P] [Comm P] (a : P) : Prop := ∀ b : P, a * b = b * a",
      "distill def later (P : Type) [Semi P] : Prop := ∀ [Comm P] (a : P), a * a = a",
      -- Wherever it is: in what an assumption says, in a value, in what a function is given, and without a usual symbol
      "distill def inside (P : Type) [Semi P] : Prop := ∀ (_ : ∀ [Comm P] (a : P), a * a = a), True",
      "distill def value (P : Type) [Semi P] : Prop := let q : Prop := ∀ [Comm P] (a : P), a * a = a; q",
      "distill def given (P : Type) [Semi P] : Prop := (fun q : Prop => q) (∀ [Comm P] (a : P), a * a = a)",
      "distill def functions (P : Type) [Semi P] : Prop := (fun _ : Unit => ∀ [Comm P] (a : P), a * a = a) ()"] do
    let errors ← ask text
    unless errors.any fun e => (e.splitOn "two meanings of '*'").length > 1 do wrong := wrong.push s!"{text}\n{errors}"
  for text in ["distill def central (P : Type) [Semi P] (a : P) : Prop := ∀ b : P, a * b = b * a",
      "distill theorem t\n  Let P be a semigroup.\n  Let Q be a magma.\n  Then P = P.\nproof\n  trivial"] do
    let errors ← ask text
    unless errors.isEmpty do wrong := wrong.push s!"{text}\n{errors}"
  report wrong

/-! ## The value of a definition

In a ring with two elements, 1 + 1 = 0. So a definition of 1 + 1 in a ring is about the ring. -/

run_cmd do
  let mut wrong := #[]
  let ring := "distill def ring\n  A ring is a set R with binary operations + and * and elements 0 and 1 such that for all a ∈ R:\n  - a * 1 = a.\n"
  let value (v : String) := s!"distill def two of\n  Let R be a ring.\n  We define the two of R to be {v}.\n"
  for v in ["1 + 1", "1", "(1 + 1) * (1 + 1)"] do
    let errors ← errorsOf (ring ++ value v ++ "noncomputable example [Ring R] : R := two_of R\n")
    unless errors.isEmpty do wrong := wrong.push s!"{v}: {errors}"
  for v in ["2", "1 + 2", "1 - 1"] do
    if (← errorsOf (ring ++ value v)).isEmpty then wrong := wrong.push s!"nobody is asked: {v}"
  report wrong

/-! ## Numbers of the author's own

However they get their numerals, "2 + 2 = 4" can be about them. -/

run_cmd do
  let mut wrong := #[]
  let own := "inductive Z5 | mk (n : Nat)\ninstance : Add Z5 := ⟨fun a _ => a⟩\n"
  let claim (c : String) := s!"distill theorem t\n  {c}\nproof\n  Proof omitted.\n"
  let isAbout (type : String) := "run_cmd do
  let some info := (← Lean.getEnv).find? `t | throwError \"there is no t\"
  unless (info.type.find? (·.isConstOf `" ++ type ++ ")).isSome do throwError \"it is about other numbers\"\n"
  for (kind, how, c) in [("Z5", own ++ "instance {n : Nat} : OfNat Z5 n := ⟨.mk n⟩\n", "2 + 2 = 4."), ("Z5", own ++ "instance : One Z5 := ⟨.mk 1⟩\n", "1 + 1 = 1."),
      ("Bits", "def Bits : Type := List Bool\ninstance : Zero Bits := ⟨[]⟩\n", "0 = 0."), ("Nat", "abbrev Size := Nat\n", "1 + 1 = 2."),
      ("Nat", "structure Point where\n  x : Nat\n", "1 + 1 = 2.")] do
    let errors ← errorsOf (how ++ claim c ++ isAbout kind)
    unless errors.isEmpty do wrong := wrong.push s!"{how}{c}\n{errors}"
  -- If nobody can tell, then the author is asked.
  let ring := "distill def ring\n  A ring is a set R with binary operations + and * and elements 0 and 1 such that for all a ∈ R:\n  - a * 1 = a.\n"
  for source in ["distill def oddity\n  An oddity is a set K with a binary operation * and an element 1 such that for all a ∈ K:\n  - a * 1 = a.\n  - 1 &&& 1 = 0.\n",
      ring ++ claim "Let R be a ring.\n  Then 1 + 1 = 0 or 0.5 = 0.5.", ring ++ claim "Let R be a ring.\n  Then 1 <<< 1 = 2."] do
    let errors ← errorsOf source
    unless errors.any fun e => (e.splitOn "does not say which number").length > 1 do wrong := wrong.push s!"nobody is asked: {source}{errors}"
  report wrong

/-! ## The empty set -/

private def sample (law : String) := s!"distill def sample
  A sample is a set K with a relation ≤ such that for all a, b ∈ K:
  - {law}
"

private def empty := "@[instance_reducible] def nothing : Sample Empty where
  toLE := ⟨fun a _ => a.elim⟩
  sampleLaw1 := by intro a; exact a.elim
"

run_cmd do
  let mut wrong := #[]
  for law in ["There exists c ∈ K such that c ≤ c.", "a ≤ a.", "There exists c ∈ K such that a ≤ c.", "There exist c, d ∈ K such that c ≤ d."] do
    let errors ← errorsOf (sample law ++ empty)
    unless errors.isEmpty do wrong := wrong.push s!"for all a, b ∈ K: {law}\nholds in the empty set: {errors}"
  -- With an element, "for all a" makes no difference.
  let errors ← errorsOf "distill def pointed
  A pointed is a set K with an element 0 and a relation ≤ such that for all a, b ∈ K:
  - 0 ≤ 0.
example [Pointed K] : (0 : K) ≤ 0 := Pointed.pointedLaw1
"
  unless errors.isEmpty do wrong := wrong.push s!"quantified without need: {errors}"
  report wrong

/-! ## A relation that Lean could take for something else, and a letter that nobody introduced -/

run_cmd do
  let mut wrong := #[]
  let errors ← errorsOf "distill def tolerance\n  A tolerance is a set P with a relation ≈ such that for all a, b ∈ P:\n  - a ≈ a.\n  - If a ≈ b, then b ≈ a.
distill theorem t\n  Let P be a tolerance.\n  Let a, b ∈ P.\n  Suppose that a ≈ b.\n  Then b ≈ a.\nproof\n  By the definition of tolerance, b ≈ a.
example (P : Type) [Tolerance P] (a : P) : a ≈ a := Tolerance.toleranceLaw1 a\n"
  unless errors.isEmpty do wrong := wrong.push s!"≈: {errors}"
  let errors ← errorsOf "distill def two\n  A two is a set G with a binary operation * such that for all a ∈ G:\n  - a * a = a.
distill theorem t\n  Let G be a two.\n  Suppose that for all a ∈ G, a * a = b.\n  Then G = G.\nproof\n  Proof omitted.\n"
  unless errors.contains "nothing above says what 'b' is" do wrong := wrong.push s!"b: {errors}"
  report wrong

/-! ## A word that is not known is no variable

"The empty set is unique" was read as ∅ = unique, for any set of that name, and with that as an assumption it was proved. -/

run_cmd do
  let mut wrong := #[]
  for (lines, word) in [("The empty set is unique.", "unique"), ("The empty set is infinite.", "infinite"), ("Equinumerosity is an equivalence relation.", "Equinumerosity"),
      ("Suppose the empty set is unique.\n  Then the empty set is unique.", "unique"), 
      ("Let n be an integer.\n  Suppose that n = answer.\n  Then n = n.", "answer"), ("Then for all sets A of integers, A ∩ nothing = nothing.", "nothing")] do
    let errors ← errorsOf s!"distill theorem t\n  {lines}\nproof\n  This holds by assumption.\n"
    unless errors.contains s!"nothing above says what '{word}' is. If it is a word, this sentence cannot be read" do wrong := wrong.push s!"{lines}\n{errors}"
  let errors ← errorsOf "distill theorem t\n  Let A be a set.\n  Then A = everything.\nproof\n  This holds by assumption.\n"
  unless errors == #["nothing above says what 'everything' is"] do wrong := wrong.push s!"everything: {errors}"
  if (← errorsOf "distill def big\n  Let n be an integer.\n  We say that n is big if n > threshold.\n").isEmpty then wrong := wrong.push "in a definition"
  -- Letters, and names that somebody has introduced
  for lines in ["Suppose that A ⊆ B.\n  Then A ∩ B = A.", "Let foo be an integer.\n  Then foo = foo.", "Let a and b be integers.\n  Then ab = ba.",
      "Then for all sets First, First ∩ First = First.", "Suppose that x₁ ∈ A' and A' ⊆ B₂.\n  Then x₁ ∈ B₂."] do
    let errors ← errorsOf s!"distill theorem t\n  {lines}\nproof\n  Proof omitted.\n"
    unless errors.isEmpty do wrong := wrong.push s!"{lines}\n{errors}"
  report wrong

/-! ## A full stop is missing

Then the `-` of the next line would be a minus: "a ≤ b - a ≥ 0". Whatever that would mean, the author is told where the full stop belongs. -/

run_cmd do
  let mut wrong := #[]
  let two := "distill def two\n  A two is a set G with binary operations * and - and a relation ≤ such that for all a, b ∈ G:\n"
  for source in [two ++ "  - a * b = b\n  - a * a = a.\n", two ++ "  - a * a = a.\n  - a ≤ a\n  - If a ≤ b, then b ≤ a.\n", two ++ "  - a ≤ b\n  - There exists c ∈ G such that a ≤ c.\n",
      two ++ "  - If a ≤ b, then b ≤ a\n  - a ≤ a.\n", two ++ "  - a ≤ a.\n  - a * b = b\n", two ++ "  - a * b\n    = b -- a comment.\n  - a ≤ a.\n",
      "distill def interval\n  An interval consists of integers a and b such that:\n  - a ≤ b\n  - a ≥ 0.\n",
      "distill def tree\n  The trees are defined inductively by the following rules:\n  - Leaf is a tree\n  - If l is a tree, then node(l) is a tree.\n"] do
    let errors ← errorsOf source
    unless errors == #["expected a full stop at the end of this line"] do wrong := wrong.push s!"{source}{errors}"
  -- A formula can go on in the next line.
  for source in [two ++ "  - a * b\n      - a = b.\n  - a - b = b.\n", two ++ "  - a * b\n    = b. -- a comment\n  - a ≤ a.\n"] do
    let errors ← errorsOf source
    unless errors.isEmpty do wrong := wrong.push s!"{source}{errors}"
  report wrong

/-! ## A law is a claim -/

run_cmd do
  let mut wrong := #[]
  for law in ["K.", "Nat.", "a.", "0.", "a + a.", "If K, then a = 0.", "a = 0 or K."] do
    let source := s!"distill def suspect\n  A suspect is a set K with a binary operation + and an element 0 such that for all a ∈ K:\n  - {law}\n"
    if (← errorsOf source).isEmpty then wrong := wrong.push s!"a law: {law}"
  for statement in ["Suppose that Nat.\n  Then P or not P.", "Suppose that n.\n  Then n = n.", "Then Nat.", "Then n."] do
    let source := s!"distill theorem t\n  Let P be a proposition.\n  Let n be a natural number.\n  {statement}\nproof\n  Proof omitted.\n"
    if (← errorsOf source).isEmpty then wrong := wrong.push s!"a statement: {statement}"
  for source in ["distill def thing\n  A thing consists of an integer n such that Nat.\n",
      "distill def thing\n  A thing consists of an integer n such that:\n  - n.\n"] do
    if (← errorsOf source).isEmpty then wrong := wrong.push s!"a member: {source}"
  report wrong

end Distill.Tests.Models
