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
