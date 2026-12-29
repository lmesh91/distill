import Distill

/-!
# Moves that can need more than the writer said

Naming an object that exists, contradiction, contraposition, cases, induction, and "without loss of
generality". Each proof here is read and checked, the Lean that Code view shows for it checks by
itself, and so does the English that Distill writes for it. A step that is wrong, or that needs
something Distill cannot prove, is reported where it is.
-/

namespace Distill.Tests.AskingMoves

open Lean Elab Command Distill Distill.Core

private structure Outcome where
  inspection : DocumentInspection
  /-- The errors and warnings, with their lines. The theorem starts at line 1. -/
  problems : List (Nat × String)

private def run (src : String) (opened := "Distill Distill.English") : CommandElabM Outcome := do
  let input := Parser.mkInputContext s!"open {opened} set_option linter.unusedVariables false\n{src}" "moves.lean"
  let start := { Command.mkState (← getEnv) {} (Elab.async.set {} true) with infoState := { enabled := true } }
  let s := (← IO.processCommands input {} start).commandState
  let problems ← s.messages.toList.filter (·.severity != .information) |>.mapM fun m =>
    return (m.pos.line - 1, (← m.data.toString).trimAscii.toString)
  return { problems, inspection := ← inspectTreesWithMessages s.infoState.trees.toArray s.messages }

/-- What Code view shows. -/
private def leanView (d : InteractiveDecl) : String :=
  let lines := d.steps.toList.filterMap (·.leanSource?) |>.flatMap fun s =>
    (s.splitOn "\n").map ("  " ++ ·)
  let header := (d.leanText).replace "@[distill_name " "-- @[distill_name "
  "\n".intercalate (header :: lines)

/-- The proof checks, and so do the Lean and the English that Distill writes for it. The Lean has
all of `contains` in it. The English of a statement whose last variable comes after an assumption says
"for every" about it, so its proof cannot be compared: `inEnglish := false`. -/
private def accept (name src : String) (contains : List String := []) (inEnglish := true) :
    CommandElabM Unit := do
  let o ← run src
  unless o.problems.isEmpty do throwError "[{name}] {o.problems}\n{src}"
  let some d := o.inspection.declarations[0]? | throwError "[{name}] has no declaration"
  unless d.verification.status == .verified do throwError "[{name}] is {repr d.verification.status}"
  let lean := leanView d
  let again ← run lean "Distill"
  unless again.problems.isEmpty do throwError "[{name}] the Lean view: {again.problems}\n{lean}"
  for part in contains do
    unless lean.contains part do throwError "[{name}] the Lean view has no '{part}':\n{lean}"
  unless inEnglish do return ()
  let english := d.fullEnglish?.getD ""
  let again ← run english
  unless again.problems.isEmpty do throwError "[{name}] in English: {again.problems}\n{english}\n{lean}"

/-- The proof has exactly one problem, at `line`, and the message starts with `message`. -/
private def reject (name src : String) (line : Nat) (message : String) : CommandElabM Unit := do
  let { problems, .. } ← run src
  match problems.filter (·.2 != "declaration uses `sorry`") with
  | [(l, m)] =>
    unless l == line && m.startsWith message do throwError "[{name}] line {l}: {m}"
  | _ => throwError "[{name}] {problems}"

/-! ## Objects that exist -/

run_cmd do
  accept "an element of a set" "theorem t {α : Type} (A B : Set α) (h : ∃ x, x ∈ A ∧ x ∈ B) : ∃ x, x ∈ B := by
  Choose x ∈ A such that x ∈ B.
  We claim that x = x works." ["have ⟨x, hxA, hxB⟩ := h"]
  accept "an even number" "theorem t (n : Nat) (h : ∃ k, n = 2 * k) : ∃ m, n = 2 * m := by
  Since ∃ k, n = 2 * k, we can choose k such that n = 2 * k.
  Take m = k.
  Therefore, n = 2 * m." ["have ⟨k,", "let m : Nat := k"]
  accept "after a claim" "theorem t {α : Type} (P Q : α → Prop) (h : ∀ x, P x → Q x) (k : ∃ x, P x) : ∃ y, Q y := by
  Let a be such an element.
  Since P a, we have that Q a.
  Take y = a.
  Therefore, Q y."
  accept "shown below" "theorem t (P : Nat → Prop) (h : P 7) : ∃ n, P n := by
  Choose m such that P m.
    Take m = 7.
    Therefore, P m.
  We claim that n = m works." ["obtain ⟨m,"]
  accept "the smallest" "theorem t : ∃ n : Nat, n + 2 = 5 := by
  We claim that n = 3 works."

run_cmd do
  accept "a claim that names" "theorem t {α : Type} (A B : Set α) (h : A ⊆ B) (k : ∃ x, x ∈ A) : ∃ x, x ∈ B := by
  Then there exists y such that y ∈ A.
  Since A ⊆ B and y ∈ A, we have that y ∈ B.
  Therefore, there exists x such that x ∈ B." ["have ⟨y, hyA⟩ := k"]
  accept "a claim used twice" "theorem t {α : Type} (P Q : α → Prop) (a : α) (h : P a) : (∃ x, P x) ∨ (∃ x, Q x) := by
  Then P x for some x.
  Therefore, (∃ x, P x) ∨ (∃ x, Q x)."
  accept "every element" "theorem t {α : Type} (A B : Set α) (h : A ⊆ B) : A ⊆ B := by
  Choose an element x of A.
  Then x ∈ B, since A ⊆ B, as required."

run_cmd do
  reject "nothing exists" "theorem t (P : Nat → Prop) (h : ∀ n, P n) : P 1 := by
  Choose k such that ¬ P k.
  Therefore, P 1." 2 "This step needs a proof that"
  reject "wrong value" "theorem t : ∃ n : Nat, n + 2 = 5 := by
  We claim that n = 4 works." 2 "This step needs a proof that"
  reject "no such goal" "theorem t (P : Prop) (h : P) : P := by
  Take n = 4.
  Therefore, P." 2 "the goal P does not say that something exists"

/-! ## Contradiction and contraposition -/

run_cmd do
  accept "by contradiction" "theorem t (P : Prop) (h : ¬¬P) : P := by
  Suppose, for contradiction, that ¬P.
  This is a contradiction." ["Classical.byContradiction"]
  accept "a negation" "theorem t {α : Type} (A : Set α) (h : A ⊆ ∅) (x : α) : x ∉ A := by
  Assume to the contrary that x ∈ A.
  Since A ⊆ ∅ and x ∈ A, we have that x ∈ ∅.
  This is a contradiction." ["intro hxA"] (inEnglish := false)
  accept "a plain assumption" "theorem t (P Q : Prop) (h : ¬Q → ¬P) : P → Q := by
  Suppose P.
  Assume that ¬Q.
  Since ¬Q → ¬P and ¬Q, we have that ¬P.
  This contradicts the fact that P."
  accept "in other words" "theorem t (P Q : Prop) (h : ¬P → Q) (k : ¬Q) : P := by
  Suppose, for contradiction, that Q.
  This contradicts the fact that ¬Q."
  accept "in other words, shown below" "theorem t (P Q R : Prop) (f : ¬P → R) (h : R → Q) (k : ¬Q) : P := by
  Suppose, for contradiction, that Q.
    Since ¬P, we have that R.
    Since R, Q.
  This contradicts the fact that ¬Q."
  accept "the contrapositive" "theorem t (P Q : Prop) (h : ¬Q → ¬P) : P → Q := by
  We prove the contrapositive.
  Suppose that ¬Q.
  Therefore, ¬P." ["suffices h1 : ¬Q → ¬P from"]
  accept "of negations" "theorem t {α : Type} (A B : Set α) (x : α) (h : A ⊆ B) : x ∉ B → x ∉ A := by
  We prove the contrapositive.
  Suppose that x ∈ A.
  Since A ⊆ B, x ∈ B." ["suffices h1 : x ∈ A → x ∈ B from"]
  accept "of an assumption" "distill theorem t
  Let P and Q be propositions.
  Suppose that ¬Q → ¬P.
  Suppose that P.
  Then Q.
proof
  We prove the contrapositive: if ¬Q, then ¬P.
  Suppose that ¬Q.
  Therefore, ¬P." ["revert"]
  accept "in other words again" "theorem t (P Q R : Prop) (h : ¬Q → R) (k : R → ¬P) : P → Q := by
  We prove the contrapositive: if R, then ¬P.
    We show that ¬Q → ¬P.
      Suppose that ¬Q.
      Since ¬Q → R, we have that R.
      Therefore, ¬P.
    Suppose that P.
    Assume that ¬Q.
    This is a contradiction.
  Suppose that R.
  Therefore, ¬P."

run_cmd do
  reject "no contradiction" "theorem t (P Q : Prop) (h : Q) : P := by
  Suppose, for contradiction, that ¬P.
  This is a contradiction." 3 "This step needs two facts that contradict each other."
  reject "another assumption" "theorem t (P Q : Prop) (h : P) : P := by
  Suppose, for contradiction, that ¬Q.
  This is a contradiction." 2 "This step needs a proof that 'Q' is false."
  reject "which assumption" "theorem t (P Q R : Prop) (h : P) (k : Q) (l : P → R) : R := by
  We prove the contrapositive.
  Therefore, R." 2 "It is not clear which assumption this is about."
  reject "not enough" "theorem t (P Q R : Prop) (l : R → ¬P) : P → Q := by
  We prove the contrapositive: if R, then ¬P.
  Suppose that R.
  Therefore, ¬P." 2 "This step needs a proof that"

/-! ## Cases -/

run_cmd do
  accept "a number" "theorem t (P : Nat → Prop) (n : Nat) (h : P 0) (k : ∀ m, P (m + 1)) : P n := by
  We consider the cases of n.
  Case n = 0:
    Since n = 0 and P 0, P n.
  Case n = m + 1 for some m:
    We have that P (m + 1).
    Since n = m + 1 and P (m + 1), P n." ["cases n with", "rcases"]
  accept "three cases" "theorem t (P Q R S : Prop) (h : P ∨ Q ∨ R) (p : P → S) (q : Q → S) (r : R → S) : S := by
  Since P ∨ Q ∨ R, we consider three cases.
  Case P holds.
    Therefore, S.
  Case Q holds.
    Therefore, S.
  Case R holds.
    Therefore, S."
  accept "seven cases" "theorem t (P : Nat → Prop) (h : P 1 ∨ P 2 ∨ P 3 ∨ P 4 ∨ P 5 ∨ P 6 ∨ P 7) : ∃ n, P n := by
  Since P 1 ∨ P 2 ∨ P 3 ∨ P 4 ∨ P 5 ∨ P 6 ∨ P 7, we consider seven cases.
  Case P 1 holds.
    We claim that n = 1 works.
  Case P 2 holds.
    We claim that n = 2 works.
  Case P 3 holds.
    We claim that n = 3 works.
  Case P 4 holds.
    We claim that n = 4 works.
  Case P 5 holds.
    We claim that n = 5 works.
  Case P 6 holds.
    We claim that n = 6 works.
  Case P 7 holds.
    We claim that n = 7 works."

run_cmd do
  reject "not known to be all" "theorem t (P Q R : Prop) (p : P → R) (q : Q → R) : R := by
  Since P or Q, we consider two cases.
  Case P holds.
    Therefore, R.
  Case Q holds.
    Therefore, R." 2 "This step needs a proof that 'P' or 'Q'."

/-! ## Induction -/

run_cmd do
  accept "with sections" "theorem t (P : Nat → Prop) (z : P 0) (s : ∀ n, P n → P (n + 1)) (n : Nat) : P n := by
  We proceed by induction on n.
  Base case:
    Therefore, P 0.
  Inductive step:
    Suppose that P k.
    Then P (k + 1)." ["induction n with\n    | zero => ?_\n    | succ k ih => ?_"]
    (inEnglish := false)
  accept "in sentences" "theorem t (P : Nat → Prop) (z : P 0) (s : ∀ n, P n → P (n + 1)) : ∀ n, P n := by
  The proof is by induction on n.
  For the base case, P 0.
  Suppose that the claim holds for m.
  By the inductive hypothesis, P m.
  Hence P (m + 1)." ["intro n", "rename Nat => m"]
  accept "indented, and the step first" "theorem t (P : Nat → Prop) (n : Nat) (z : P 0) (s : ∀ n, P n → P (n + 1)) : P n := by
  We prove this by induction on n:
    Inductive step: P (k + 1).
    The base case is clear."
  accept "a list" "theorem t {α : Type} (P : List α → Prop) (l : List α) (z : P []) (s : ∀ x l, P l → P (x :: l)) : P l := by
  We use induction on l.
  Base case: P [].
  Inductive step:
    Since P tail, P (head :: tail)."

run_cmd do
  reject "no more base cases" "theorem t (P : Nat → Prop) (z : P 0) (s : ∀ n, P n → P (n + 1)) (n : Nat) : P n := by
  We proceed by induction on n.
  Base case: P 0.
  Base case: P 0.
  Inductive step: P (k + 1)." 4 "There is no base case left to show."
  reject "a step that does not follow" "theorem t (P : Nat → Prop) (z : P 0) (n : Nat) : P n := by
  We proceed by induction on n.
  Base case: P 0.
  Inductive step: P (k + 1)." 4 "Distill cannot see that this follows"
  reject "on what" "theorem t (m n : Nat) : m + n = n + m := by
  We proceed by induction." 2 "Say what the induction is on"

/-! ## Without loss of generality -/

run_cmd do
  let theorem_ := "theorem t {α : Type} (R S : α → α → Prop) (a b : α) (total : ∀ x y, ¬R x y → R y x) (symm : ∀ x y, S x y → S y x) (h : ∀ x y, R x y → S x y) : S a b := by
"
  accept "shown below" (theorem_ ++ "  Without loss of generality, suppose that R a b.
    Then R b a.
    Applying this claim to b and a gives S b a.
    Hence S a b.
  Therefore, S a b.") ["suffices", "intro a b"]
  accept "known already" "theorem t {α : Type} (P : α → Prop) (h : ∃ x, P x) (k : (∃ x, P x) → False) : False := by
  Choose a such that P a.
  Since ∃ x, P x, we have a contradiction."
  reject "not shown" ("theorem t {α : Type} (R S : α → α → Prop) (a b : α) (total : ∀ x y, ¬R x y → R y x) (h : ∀ x y, R x y → S x y) : S a b := by
" ++ "  We may assume, without loss of generality, that R a b.
  Therefore, S a b.") 2 "This step needs a proof that 'S a b', given that"
  reject "about nothing" "theorem t (P Q : Prop) (h : Q) : Q := by
  Without loss of generality, suppose that P.
  Therefore, Q." 2 "This is not about any object"

end Distill.Tests.AskingMoves
