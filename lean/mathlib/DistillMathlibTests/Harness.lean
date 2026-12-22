import DistillMathlib

/-!
# The test command itself

`explain in` is only worth something if it notices English that is wrong.
-/

open Distill.English
open Lean Meta Elab Command DistillMathlib

def statement : CommandElabM Expr := liftTermElabM do
  Term.elabTermAndSynthesize (← `(∀ {α : Type*} (A B : Set α), A ⊆ B → B ⊆ A → A = B)) none

def expect (english : String) (expected : Option String) : CommandElabM Unit := do
  let result ← readBack? english (← statement)
  let agrees := match result, expected with
    | none, none => true
    | some r, some e => (r.splitOn e).length > 1
    | _, _ => false
  unless agrees do throwError "expected {repr expected}, got {repr result}"

/-- The same statement, with its variables and assumptions in another order. -/
def good := "distill theorem both ways
  Let B and A be sets.
  Suppose that B ⊆ A and A ⊆ B.
  Then A = B.
proof
  Since A ⊆ B and B ⊆ A, A = B by extensionality."

def proofOfGood := "Since A ⊆ B and B ⊆ A, A = B by extensionality."

run_cmd do
  expect good none
  -- Another assumption. This still gives the original, for C = B, but it is not what it says.
  let longer := "Let A, B, and C be sets.\n  Suppose that A ⊆ C."
  expect (good.replace "Let B and A be sets." longer) (some "something else")
  -- Another conclusion
  let other := (good.replace "Then A = B." "Then B ⊆ A.").replace proofOfGood "Therefore, B ⊆ A."
  expect other (some "something else")
  -- An unfinished proof, which is only a warning in Distill
  expect (good.replace proofOfGood "Proof omitted.") (some "not complete")
  -- A wrong proof
  expect (good.replace "B ⊆ A and A ⊆ B" "B ⊆ A") (some "error")
