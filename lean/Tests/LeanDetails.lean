import Distill

/-!
# What English does not say about a declaration

Documentation, attributes, implicit arguments and the names of assumptions matter to whoever uses a theorem in Lean.
If English takes the place of its statement, `leanDetails?` keeps them, and the declaration stays the same for Lean.
-/

namespace Distill.Tests.LeanDetails

open Lean Meta Elab Command Distill Distill.Core

private def run (src : String) : CommandElabM (Environment × DocumentInspection × List String) := do
  let cs := { Command.mkState (← getEnv) {} (Elab.async.set {} true) with infoState := { enabled := true } }
  let s ← IO.processCommands (Parser.mkInputContext ("open Distill Distill.Set Distill.English\nnamespace Foo\n" ++ src) "details.lean") {} cs
  let errors ← (s.commandState.messages.toList.filter (·.severity == .error)).mapM (·.toString)
  return (s.commandState.env, ← inspectTreesWithMessages s.commandState.infoState.trees.toArray s.commandState.messages, errors)

/-- A declaration, its proof as steps, and what else has to go on working after it. -/
private def theorems : List (String × String × String) := [
  ("@[simp] theorem aa (n : Nat) : n + 0 = n := by", "simp", "example (n : Nat) : n + 0 = n := aa n"),
  ("/-- Author documentation. -/\n@[simp] theorem aa (n : Nat) : n + 0 = n := by", "simp", ""),
  ("theorem aa {n : Nat} : n = n := by", "rfl", "example : 1 = 1 := aa"),
  ("theorem aa (P : Prop) (myProof : P) : P := by", "exact myProof", "example : True := aa (myProof := trivial) (P := True)"),
  ("theorem aa {a b c : Nat} (first : a = b) (second : b = c) : a = c := by", "exact first.trans second",
    "example : 1 = 1 := aa (second := rfl) (first := (rfl : 1 = 1))"),
  ("protected theorem aa' (n : Nat) : n = n := by", "rfl", "example : 1 = 1 := Foo.aa' 1"),
  ("/-- 𝒜 -/ @[simp, grind →] protected theorem Bar.someName {A B : Set Nat} (sub : A ⊆ B) (x : Nat) (hx : x ∈ A) : x ∈ B := by",
    "exact sub _ hx", "example (A : Set Nat) (x : Nat) (h : x ∈ A) : x ∈ A := Foo.Bar.someName (fun _ h => h) x h"),
  ("@[distill_name a title of its own] theorem short_name {n : Nat} (big : n > 3) : n > 2 := by", "omega",
    "example : 4 > 2 := short_name (big := by decide)")]

run_cmd do
  for (header, proof, use) in theorems do
    let (env, doc, errors) ← run (header ++ "\n  " ++ proof ++ "\n" ++ use)
    unless errors.isEmpty do throwError "{header}\n{errors}"
    let some d := doc.declarations[0]? | throwError "nothing in {header}"
    -- As an edit of the statement in Document view leaves it.
    let english : String := (d.leanDetails?.elim "" (fun t : String => t ++ "\n")) ++ d.englishText
    let (env', doc', errors') ← run s!"{english}\nproof\n  {proof}\n{use}"
    unless errors'.isEmpty do throwError "{english}\n{errors'}"
    let some d' := doc'.declarations[0]? | throwError "nothing in {english}"
    unless d.declName == d'.declName && d.meaning? == d'.meaning? do throwError "{english}\nis another theorem than {header}"
    let name := d.declName.toName
    let (some a, some b) := (env.find? name, env'.find? name) | throwError "{name} is not there"
    let rec binders : Expr → List (Name × BinderInfo)
      | .forallE x _ b i => (x, i) :: binders b
      | _ => []
    unless binders a.type == binders b.type do throwError "{english}\nhas the variables {repr (binders b.type)}\nand not {repr (binders a.type)}"
    let doc? (env : Environment) := findDocString? env name
    unless (← doc? env) == (← doc? env') do throwError "{english}\nhas lost its documentation"
    let isSimp (env : Environment) := (simpExtension.getState env).lemmaNames.contains (.decl name)
    unless isSimp env == isSimp env' && isProtected env name == isProtected env' name do throwError "{english}\nhas lost an attribute"
    -- And the Lean that is written for the English has them, too.
    let lean := d'.leanText
    let (env'', _, errors'') ← run s!"{lean}\n  {proof}\n{use}"
    unless errors''.isEmpty do throwError "{lean}\n{errors''}"
    let some c := env''.find? name | throwError "{name} is not in\n{lean}"
    unless binders a.type == binders c.type && (← doc? env) == (← doc? env'') && isSimp env == isSimp env'' do
      throwError "the Lean for it is\n{lean}"

-- A comment that somebody wrote in the statement goes above the English that takes its place. At a field or a rule, it goes above the line of that.
run_cmd do
  for (source, comments) in [
      ("theorem aa (n : Nat) /- one -/ (h : n = 1) : n = 1 := by -- after it\n  exact h", ["/- one -/"]),
      ("theorem aa (n : Nat) -- one\n    (h : n = 1) : -- \"two\"\n    n = 1 := by\n  -- in the proof\n  exact h", ["-- one", "-- \"two\""]),
      ("theorem aa (n : Nat) /- one\n two /- three -/ -/ : \"-- no\" = \"-- no\" := by\n  rfl", ["/- one\n two /- three -/ -/"]),
      ("def aa (n : Nat) : Nat := -- one\n  n * n -- after it\n-- below\n", ["-- one"]),
      ("class Aa (M : Type u) extends Mul M where\n  -- one\n  comm : ∀ a b : M, a * b = b * a /- two -/\n  idem : ∀ a : M, a * a = a", ["-- one", "/- two -/"]),
      ("structure Aa where\n  a : Int -- one\n  b : Int\n  le : a ≤ b", ["-- one"]),
      ("class Aa (R : Type u) where\n  add : R → R → R\n  -- one\n  zero : R", ["-- one"]),
      ("class Aa (R : Type u) where\n  add : R → R → R\n  zero : /- one -/ R", ["/- one -/"]),
      ("inductive Aa where\n  | leaf -- one\n  | node (l r : Aa)", ["-- one"])] do
    let (_, doc, errors) ← run source
    unless errors.isEmpty do throwError "{source}\n{errors}"
    let some d := doc.declarations[0]? | throwError "nothing in {source}"
    let above := d.leanDetails?.getD ""
    -- `zero : R` is a line of its own in English, too.
    let inside := (d.fullEnglish?.getD "").splitOn "\n"
    let mut others := []
    for comment in comments do
      let some i := inside.findIdx? (·.trimAscii.toString == comment) | others := others ++ [comment]; continue
      let next := ((inside.drop i).find? fun line => !["--", "/-"].any (line.trimAscii.toString.startsWith ·)).getD "" |>.trimAscii.toString
      let member := if comment == "/- two -/" then ["comm :"] else ["a :", "zero :", "comm :", "| leaf"]
      unless member.any (next.startsWith ·) && !(above.splitOn comment).length > 1 do throwError "{source}\nhas it at the wrong place\n{inside}\n{above}"
    if others.isEmpty then continue
    let comments := others
    unless above.startsWith ("\n".intercalate comments) do throwError "{source}\nhas above it\n{above}"
    if (above.splitOn "below").length > 1 || (above.splitOn "after it").length > 1 || (above.splitOn "in the proof").length > 1 || (above.splitOn "-- no").length > 1 then
      throwError "{source}\ntakes something else for its comment:\n{above}"

-- An assumption is found by what it says, wherever it is now, and what is gone does no harm.
run_cmd do
  let (_, _, errors) ← run "@[distill_signature two {a : Nat} (h2 : b = c) (h1 : a = b) (gone : a = 7)] distill theorem names
  Let a, b, c, and d be natural numbers.
  Suppose that d = 0.
  Suppose that a = b and b = c.
  Then a = c.
proof
  exact h1.trans h2
example : 1 = 1 := two 1 1 0 rfl rfl rfl"
  unless errors.isEmpty do throwError "{errors}"

end Distill.Tests.LeanDetails
