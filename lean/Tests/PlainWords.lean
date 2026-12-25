import Tests.Reasons

/-!
# What a beginner reads after a likely mistake

The first definition that a student writes will forget something. What is said then has to be about the text: which symbol the first
sentence does not mention, and not which instance Lean did not find. Every case here gave a message of Lean once.
-/

namespace Distill.Tests.PlainWords

open Lean Elab Command Distill Distill.Core

/-- What only somebody who knows Lean understands -/
private def ofLean : List String := ["synthesize", "?m.", "?u.", "_root_", "Type mismatch", "type mismatch", "metavariable", "set_option", "HMul", "HAdd",
  "HPow", "OfNat", "Type ", "Sort", "instance", "Application", "elaborat", "polymorphic", "numerals", "identifier", "fully qualified", "autoImplicit"]

private def messagesOf (source : String) : CommandElabM (List String) := do
  let header := "open Distill Distill.Set Distill.English\n"
  let s ← IO.processCommands (Parser.mkInputContext (header ++ source) "t.lean") {} (Command.mkState (← getEnv) {} (Elab.async.set {} true))
  (s.commandState.messages.toList.filter (·.severity == .error)).mapM (·.toString)

private def definition (first : String) (laws : List String) : String :=
  "distill def thing\n  A thing is a set R with " ++ first ++ " such that for all a, b ∈ R:\n" ++ String.join (laws.map (s!"  - {·}.\n"))

private def rules (name : String) (rules : List String) : String :=
  s!"distill def {name}s\n  The {name}s are defined inductively by the following rules:\n" ++ String.join (rules.map (s!"  - {·}.\n"))

private def ring := "distill def ring\n  A ring is a set R with binary operations + and * and elements 0 and 1 such that for all a, b ∈ R:\n  - a + b = b + a.\n"

private def theorem_ (lines : List String) : String :=
  "distill theorem t\n" ++ String.join (lines.map (s!"  {·}\n")) ++ "proof\n  Proof omitted.\n"

/-- What is wrong, the text, and words that have to be in the message -/
private def mistakes : List (String × String × List String) := [
  ("no 0", definition "a binary operation +" ["a + 0 = a"], ["no '0'", "an element 0", "first sentence"]),
  ("no 0 on both sides", definition "a binary operation +" ["0 + 0 = 0"], ["'0'"]),
  ("no *", definition "a binary operation +" ["a * b = b * a"], ["no '*'", "a binary operation *"]),
  ("no * and no 1", definition "a binary operation +" ["a * 1 = a"], ["'*'", "'1'"]),
  ("no ≤", definition "a binary operation +" ["a ≤ b"], ["no '≤'", "a relation ≤"]),
  ("no -a", definition "a binary operation + and a binary operation - and an element 0" ["a + (-a) = 0"], ["no '-'", "a unary operation -"]),
  ("no divisibility", definition "a binary operation *" ["a ∣ a * b"], ["no '∣'"]),
  ("a missing symbol inside a condition", definition "a relation ≤" ["If a ≤ b, then a * b = a"], ["no '*'"]),
  ("∘", definition "a binary operation ∘" ["a ∘ b = b ∘ a"], ["'∘'", "another symbol"]),
  ("another title", "distill def order\n  A preorder is a set K with a relation ≤ such that for all a ∈ K:\n  - a ≤ a.\n", ["title", "order"]),
  ("a letter that nobody introduced", definition "a binary operation *" ["a * x = a"], ["x"]),
  ("2 in a ring", ring ++ theorem_ ["Let R be a ring.", "Then 1 + 1 = 2."], ["2"]),
  ("a set as a claim", ring ++ theorem_ ["Let R be a ring.", "Then R."], ["say something about it"]),
  ("divides", ring ++ theorem_ ["Let R be a ring.", "Let a be an element of R.", "Then a divides 0."], ["no '∣'"]),
  ("no field and a formula", theorem_ ["Let K be a field.", "Let a be an element of K.", "Then a + 0 = a."], ["field"]),
  ("no field", theorem_ ["Let K be a field.", "Then K = K."], ["field"]),
  ("an operation that a structure does not have", "distill def poset\n  A poset is a set P with a relation ≤ such that for all a ∈ P:\n  - a ≤ a.\n" ++
    theorem_ ["Let P be a poset.", "Let a be an element of P.", "Then a + a = a."], ["does not make sense"]),
  ("two rules with one name", rules "tree" ["Leaf is a tree"] ++ rules "shrub" ["Leaf is a shrub"], ["Leaf", "something else"]),
  ("a rule that is called as something of Lean", rules "shape" ["Point is a shape", "If a is a shape, then id(a) is a shape"], ["id", "something else"])]

run_cmd do
  let mut wrong := #[]
  for (what, source, words) in mistakes do
    let messages ← messagesOf source
    if messages.isEmpty then wrong := wrong.push s!"{what}: nothing is said"
    -- What is said once is enough.
    if messages.length > 1 then wrong := wrong.push s!"{what} is said {messages.length} times: {messages}"
    let text := "\n".intercalate messages
    for w in words do unless (text.splitOn w).length > 1 do wrong := wrong.push s!"{what}: nothing about \"{w}\" in {text}"
    for w in ofLean do if (text.splitOn w).length > 1 then wrong := wrong.push s!"{what}: \"{w}\" in {text}"
  unless wrong.isEmpty do throwError ("\n\n".intercalate wrong.toList)

end Distill.Tests.PlainWords
