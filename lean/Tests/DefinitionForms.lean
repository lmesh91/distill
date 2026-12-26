import Tests.CodeViewLib

/-!
# How a definition can be put

Textbooks say one thing in many ways: with the laws in a list or in a sentence, with bullets or numbers, with names for the laws. Each way has to be
the definition that the plain one is. What only looks like one of them is refused.
-/

namespace Distill.Tests.DefinitionForms

open Lean Elab Command Distill

private def outcome (source : String) (name : Name) : CommandElabM (List String × Option Expr) := do
  let source := "open Distill Distill.Set Distill.English\nset_option linter.unusedVariables false\n" ++ source
  let s ← liftIO <| IO.processCommands (Parser.mkInputContext source "definitions.lean") {} (Command.mkState (← getEnv) {} {})
  let errors ← s.commandState.messages.toList.filter (·.severity != .information) |>.mapM (·.data.toString)
  let env := s.commandState.env
  let what? := (env.find? name).map fun info => if isStructure env name then (env.find? (getStructureCtor env name).name).get!.type else info.value?.getD info.type
  return (errors, what?)

/-- The same definition for every text, and Lean says the same about it. -/
private def areSame (name : Name) (before : String) (texts : List String) : CommandElabM Unit := do
  let mut first? : Option Expr := none
  for text in texts do
    let (errors, what?) ← outcome (before ++ text) name
    let some what := what? | throwError "there is no definition: {text}\n{errors}"
    unless errors.isEmpty do throwError "{text}\n{errors}"
    match first? with
    | none => first? := some what
    | some first => unless first == what do throwError "{text}\nis another definition:\n{what}\ninstead of\n{first}"

private def magma (set laws : String) := s!"distill def magma\n  A magma is a set G {set} such that {laws}\n"
private def star := "with a binary operation *"

run_cmd areSame `Magma "" <|
  [star, "together with a binary operation *", "with a binary operation * on G", "together with a binary operation * on G"].map (
      magma · "for all a, b ∈ G:\n  - a * b = b * a.") ++
    ["for all a, b in G:\n  - a * b = b * a.", "for every a, b ∈ G:\n  - a * b = b * a.", "for all a, b ∈ G:\n  1. a * b = b * a.", "for all a, b ∈ G:\n  (1) a * b = b * a.",
      "for all a, b ∈ G:\n  (i) a * b = b * a.", "for all a, b ∈ G:\n  1) a * b = b * a.", ":\n  - For all a, b ∈ G, a * b = b * a.",
      "for all a, b ∈ G, a * b = b * a.", "a * b = b * a for all a, b ∈ G."].map (magma star)

private def two (laws : String) := magma "with two binary operations + and *" s!"for all a, b ∈ G:\n{laws}"

run_cmd areSame `Magma "" [two "  1. a * b = b * a.\n  2. a + b = b + a.", two "  - a * b = b * a.\n  - a + b = b + a.",
  "distill def magma\n  A magma is a set G with binary operations + and * such that for all a, b ∈ G:\n  (a) a * b = b * a.\n  (b) a + b = b + a.\n"]

-- The names of laws are names in Lean.
run_cmd do
  let (errors, _) ← outcome (magma star "for all a, b ∈ G:\n  - Commutativity: a * b = b * a.\n  2. (Idempotent law) a * a = a.\n  - For all c ∈ G, a * c = c * a." ++
    "example [Magma G] (a b : G) : a * b = b * a := Magma.magmaCommutativity a b
example [Magma G] (a : G) : a * a = a := Magma.magmaIdempotentLaw a\n") `Magma
  unless errors.isEmpty do throwError "{errors}"

private def even (text : String) := s!"distill def even\n  {text}\n"

run_cmd areSame `even "" (["Let n be an integer.\n  We say that n is even if there exists an integer k such that n = 2 * k.",
  "An integer n is even if there exists an integer k such that n = 2 * k.", "An integer n is called even if there exists an integer k such that n = 2 * k.",
  "We say that an integer n is even if there exists an integer k such that n = 2 * k."].map even)

private def abelian (text : String) := s!"distill def abelian\n  {text}\n"

run_cmd areSame `abelian (magma star "for all a ∈ G, a * a = a.") (["Let G be a magma.\n  We say that G is abelian if for all a, b ∈ G, a * b = b * a.",
  "A magma G is called abelian if for all a, b ∈ G, a * b = b * a.", "A magma G is abelian if a * b = b * a for all a, b ∈ G."].map abelian)

-- The words say which `a` and `b`, and these say which `G`.
run_cmd do
  let (errors, _) ← outcome (magma star "for all a ∈ G, a * a = a." ++ "distill def commute\n  Let G be a magma.\n  Let a, b ∈ G.\n  We say that a and b commute if a * b = b * a.
distill theorem t\n  Let G be a magma.\n  Let a ∈ G.\n  Then a and a commute.\nproof\n  Hence a and a commute by the definition of commute.
distill def homomorphism\n  Let G and H be magmas.\n  Let f be a function from G to H.\n  We say that f is a homomorphism if for all a, b ∈ G, f(a * b) = f(a) * f(b).
example [Magma G] (a b : G) : commute a b ↔ a * b = b * a := Iff.rfl\n") `commute
  unless errors.isEmpty do throwError "{errors}"

run_cmd do
  let mut wrong := #[]
  for (text, message) in [
      ("distill def magma\n  A magma is a set G with two binary operations * such that for all a, b ∈ G, a * b = b * a.\n", "this says 'two', and the number of symbols is 1"),
      ("distill def magma\n  A magma is a set G with a binary operation * on H such that for all a, b ∈ G, a * b = b * a.\n", "the set of this definition is 'G'"),
      (magma star "for all a, b ∈ G:\n  1. a * b = b * a\n  2. a * a = a.", "expected a full stop at the end of this line")] do
    let (errors, _) ← outcome text `Magma
    unless errors == [message] do wrong := wrong.push s!"{text}\n{errors}"
  unless wrong.isEmpty do throwError ("\n".intercalate wrong.toList)

-- What stands before a law is its name, and never a part of what it says.
run_cmd do
  for title in ["Unless a is one", "(unless a is one)", "If a is one", "Except for one", "Only sometimes", "When a ≠ b", "Not", "No law", "Never", "For some a", "a ≠ b", "blorp",
      "(blorp)", "Commutativity unless a is one"] do
    let (errors, what?) ← outcome (magma star s!"for all a, b ∈ G:\n  - {title}: a * b = b * a.") `Magma
    if errors.isEmpty then throwError "'{title}' is taken for the name of a law: {what?}"
  for title in ["Commutativity", "(Commutative law)", "Associativity of multiplication", "(Existence of inverses)", "The identity law"] do
    let (errors, _) ← outcome (magma star s!"for all a, b ∈ G:\n  - {title}{if title.startsWith "(" then "" else ":"} a * b = b * a.") `Magma
    unless errors.isEmpty do throwError "'{title}' is no name for a law: {errors}"

run_cmd do
  let (errors, _) ← outcome (even "A positive integer n is even if there exists an integer k such that n = 2 * k.") `even
  unless errors.length == 1 && errors.all fun e => (e.splitOn "put the rest after 'if'").length > 1 do throwError "{errors}"
  let (errors, _) ← outcome (even "An integer n is Not even if n = 1.") `even
  unless errors.any fun e => (e.splitOn "Leave out 'not'").length > 1 do throwError "{errors}"
  let (errors, _) ← outcome (even "An integer n is not even if n = 1.") `even
  unless errors.any fun e => (e.splitOn "Leave out 'not'").length > 1 do throwError "{errors}"

-- Which numbers a definition is about is asked as in a theorem.
run_cmd do
  let lower (value : String) := s!"distill def lower\n  Let n be an integer.\n  We define the lower set of n to be {value}.\n"
  for text in [lower "{m | m < 1}", "distill def lonely\n  An integer n is lonely if for all m, if m < 1, then m = 0.\n",
      "distill def lonely\n  Let n be an integer.\n  We say that n is lonely if there is no m such that m < 0.\n"] do
    let (errors, _) ← outcome text `lower
    unless errors.any fun e => (e.splitOn "Nothing says what kind of number m is").length > 1 do throwError "{text}\n{errors}"
  let (errors, what?) ← outcome (lower "{m : Int | m < 1}") `Lower
  unless errors.isEmpty do throwError "{what?}\n{errors}"

-- Also if nothing in it has a name.
run_cmd do
  let object (value : String) := s!"distill def thing\n  Let n be an integer.\n  We define the thing of n to be {value}.\n"
  for (value, isSaid) in [("{1, 2}", false), ("100", false), ("-3", false), ("{{1}, {2, 3}}", false), ("{(1 : ℤ), 2}", true), ("{n, 1}", true), ("n + 1", true),
      ("{{n}, {1, 2}}", true)] do
    let (errors, _) ← outcome (object value) `thing
    unless (errors.any fun e => (e.splitOn "Nothing says what kind of numbers these are").length > 1) != isSaid do throwError "{value}: {errors}"

-- The name of what a rule makes. "Nothing is a tree" makes nothing.
run_cmd do
  let tree (rule : String) := s!"distill def tree\n  The trees are defined inductively by the following rules:\n  - {rule} is a tree.\n  - If l and r are trees, then node(l, r) is a tree.\n"
  for name in ["Leaf", "The empty tree", "0", "One"] do
    let (errors, _) ← outcome (tree name) `Tree
    unless errors.isEmpty do throwError "{name}: {errors}"
  for name in ["Nothing", "Nobody", "Something", "Neither", "An integer", "An Integer", "A number", "A leaf", "A tree", "A function", "A variable", "No leaf", "Every leaf", "The nothing"] do
    let (errors, _) ← outcome (tree name) `Tree
    if errors.isEmpty then throwError "'{name}' is taken for a name"

end Distill.Tests.DefinitionForms
