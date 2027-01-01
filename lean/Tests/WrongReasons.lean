import Tests.CodeViewLib

/-!
# Wrong uses of the short ways to say something

"By injectivity of f", "Symmetric: …", "both sides are 0", "and is therefore odd" and "the same argument applies" leave
something to the reader. Each of these proofs uses one of them for something that is false, that is not there, or that
another fact shows, and has to be told so. The message has to be on a line of the proof.
-/

namespace Distill.Tests.WrongReasons

open Lean Elab Command Distill

private def header := "open Distill Distill.Set Distill.English
notation \"ℤ\" => Int
notation \"ℕ\" => Nat
set_option linter.unusedVariables false
def Even (n : Int) : Prop := ∃ k, n = 2 * k
def Odd (n : Int) : Prop := ∃ k, n = 2 * k + 1
def Reflexive (R : α → α → Prop) : Prop := ∀ x, R x x
def Symmetric (R : α → α → Prop) : Prop := ∀ x y, R x y → R y x
def Transitive (R : α → α → Prop) : Prop := ∀ x y z, R x y → R y z → R x z
def Bijective (f : α → β) : Prop := Function.Injective f ∧ Function.Surjective f
distill adjective Even \"even\"
distill adjective Odd \"odd\"
distill adjective Reflexive \"reflexive\"
distill adjective Symmetric \"symmetric\"
distill adjective Transitive \"transitive\"
distill adjective Bijective \"bijective\"
"

private def rejects (name proof why : String) : CommandElabM Unit := do
  let state := { Command.mkState (← getEnv) {} (Elab.async.set {} true) with infoState := { enabled := true } }
  let s ← liftIO <| IO.processCommands (Parser.mkInputContext (header ++ proof) "wrong.lean") {} state
  let first := (header.splitOn "\n").length + 1
  let found ← liftIO <| s.commandState.messages.toList.filterMapM fun m => do
    if m.severity == .information || m.pos.line < first then return none
    return some (← m.toString)
  unless found.any fun m => (m.splitOn why).length > 1 do throwError "[{name}] should say '{why}': {found}"

run_cmd do
  rejects "the injectivity of another function" "theorem t (f g : ℤ → ℤ) (a b : ℤ) (hf : Function.Injective f) (hg : Function.Injective g) (h : f a = f b) : a = b := by
  By injectivity of g, a = b." "is not needed"
  rejects "something else by injectivity" "theorem t (f : ℤ → ℤ) (a b c : ℤ) (hf : Function.Injective f) (h : f a = f b) : a = c := by
  By injectivity of f, a = c." "cannot see that this follows"
  rejects "surjective is not injective" "theorem t (f : ℤ → ℤ) (a b : ℤ) (hf : Function.Surjective f) (h : f a = f b) : a = b := by
  By injectivity of f, a = b." "nothing here says that f is injective"
  rejects "a part that is not there" "theorem t (R : ℤ → ℤ → Prop) (hR : ∀ x y, R x y ↔ x ≤ y) : Reflexive R ∧ Transitive R := by
  Reflexive: Let x ∈ ℤ. Then x ≤ x, so R x x.
  Symmetric: Let x, y ∈ ℤ with R x y. Then y ≤ x." "no part left"
  rejects "a part twice" "theorem t (R : ℤ → ℤ → Prop) (hR : ∀ x y, R x y ↔ x ≤ y) : Reflexive R ∧ Transitive R := by
  Reflexive: Let x ∈ ℤ. Then x ≤ x, so R x x.
  Reflexive: Let x ∈ ℤ. Then x ≤ x, so R x x." "no part left"
  rejects "a part that is false" "theorem t (R : ℤ → ℤ → Prop) (hR : ∀ x y, R x y ↔ x ≤ y) : Reflexive R ∧ Symmetric R := by
  Reflexive: Let x ∈ ℤ. Then x ≤ x, so R x x.
  Symmetric: Let x, y ∈ ℤ with R x y. Then x ≤ y, so y ≤ x. Thus R y x." "cannot see that this follows"
  rejects "a part that is not finished" "theorem t (R : ℤ → ℤ → Prop) (hR : ∀ x y, R x y ↔ x ≤ y) : Reflexive R ∧ Transitive R := by
  Reflexive: Let x ∈ ℤ.
  Transitive: Let x, y, z ∈ ℤ with R x y and R y z. Then x ≤ y and y ≤ z, so x ≤ z. Thus R x z." "left to show that 'R x x'"
  rejects "sides that are something else" "theorem t (n : ℤ) (h : n = 0) : n + 1 = 1 - n := by
  Both sides are 0." "cannot see that this follows"
  rejects "sides that are not the same" "theorem t (n : ℤ) (h : n = 0) : n + 1 = n * n := by
  Since n = 0, both sides are 1." "cannot see that 'n * n = 1' follows"
  rejects "no sides" "theorem t (n : ℤ) (h : Even n) : Even n := by
  Both sides are 0." "there is nothing here that this could be about"
  rejects "one side" "theorem t (n : ℤ) (h : n = 0) : n + 1 = 1 - n := by
  The left side is 2." "cannot see that this follows"
  rejects "an object that does not work" "theorem t : ∃ n : ℤ, n + 3 = 2 * n ∧ ∀ m : ℤ, m + 3 = 2 * m → m = n := by
  First, n = 4 works.
  To prove uniqueness, suppose m + 3 = 2 * m. Then m = 3." "needs a proof that 'n + 3 = 2 * n'"
  rejects "not unique" "theorem t : ∃ n : ℤ, n * n = 4 ∧ ∀ m : ℤ, m * m = 4 → m = n := by
  First, n = 2 works.
  To prove uniqueness, suppose m * m = 4. Then m = 2." "cannot see that this follows"
  rejects "uniqueness of something else" "theorem t : ∃ n : ℤ, n + 3 = 2 * n ∧ ∀ m : ℤ, m + 3 = 2 * m → m = n := by
  First, n = 3 works.
  To prove uniqueness, suppose m + 4 = 2 * m. Then m = 4." "m"
  rejects "uniqueness that is only claimed" "theorem t : ∃ n : ℤ, n * n = 4 ∧ 0 ≤ n ∧ ∀ m : ℤ, m * m = 4 → 0 ≤ m → m = n := by
  First, n = 2 works." "needs a proof"
  rejects "the last subject has another property" "theorem t (n : ℤ) (h : Odd n) : Odd (n * n) := by
  Then n = 2 * k + 1 for some integer k.
  Then n * n = 2 * (2 * k * k + 2 * k) + 1 and is therefore even." "cannot see that this follows"
  rejects "the subject of the claim and not of the reason" "theorem t (n m : ℤ) (h : Odd n) (k : Even m) : Odd (n * n) := by
  Since m is even, n is odd and is therefore even." "cannot see that this follows"
  rejects "the same argument for what is false" "theorem t (A B C : Set α) (h : A ⊆ C) : A ∪ B ⊆ C := by
  Let x ∈ A ∪ B. Then x ∈ A or x ∈ B.
  If x ∈ A, then x ∈ C.
  The same argument applies if x ∈ B." "needs a proof that 'x ∈ C'"
  rejects "the same argument as nothing" "theorem t (A B C : Set α) (h : A ⊆ C) (k : B ⊆ C) : A ∪ B ⊆ C := by
  Let x ∈ A ∪ B. Then x ∈ A or x ∈ B.
  The same argument applies if x ∈ B." "there is no case left"
  rejects "the same argument for no case" "theorem t (A B C : Set α) (h : A ⊆ C) (k : B ⊆ C) : A ∪ B ⊆ C := by
  Let x ∈ A ∪ B. Then x ∈ A or x ∈ B.
  If x ∈ A, then x ∈ C.
  The same argument applies if x ∈ C." "there is no case left"

end Distill.Tests.WrongReasons
