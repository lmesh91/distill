import Distill.Course

/-!
# Proofs about concepts that Distill has no words for

Nothing here is registered with Distill, and some of the tactics have no explanation of their own. The structure of each proof is said all the same, and the names of Lean
only stand where the concept itself is meant.
-/

open Lean Elab Command Distill Distill.Core

namespace Distill.Tests.WordsAroundConcepts

structure Widget (α : Type) where
  size : α → Nat
  mark : α → Prop

def Widget.Tame {α : Type} (w : Widget α) : Prop := ∀ x, w.mark x → 0 < w.size x

inductive Linked {α : Type} (w : Widget α) : α → α → Prop
  | base (x : α) : w.mark x → Linked w x x
  | step (x y z : α) : Linked w x y → w.size y ≤ w.size z → Linked w x z

axiom Linked.left_marked {α : Type} {w : Widget α} {x y : α} (h : Linked w x y) : w.mark x
axiom Linked.size_le {α : Type} {w : Widget α} {x y : α} (h : Linked w x y) : w.size x ≤ w.size y

/-- The sentences of a proof, with two spaces for each level, without what is only shown when it is opened -/
private partial def sentences (step : InteractiveStep) (depth : Nat := 0) : List String :=
  let here := (step.englishSource?.getD "").splitOn "\n" |>.head!
  let inside := step.children.toList.flatMap (sentences · (depth + 1))
  (if here.isEmpty then [] else ["".pushn ' ' (2 * depth) ++ here]) ++ inside

private def stepsOf (code : String) : CommandElabM (Array InteractiveStep) := do
  let state := { Command.mkState (← getEnv) {} (Elab.async.set {} false) with infoState := { enabled := true } }
  let s ← liftIO <| IO.processCommands (Parser.mkInputContext ("open Distill.Tests.WordsAroundConcepts\n" ++ code) "widgets") {} state
  if s.commandState.messages.hasErrors then throwError "{← s.commandState.messages.toList.mapM (·.data.toString)}"
  let doc ← liftTermElabM <| inspectTreesWithMessages s.commandState.infoState.trees.toArray s.commandState.messages
  let some d := doc.declarations.back? | throwError "nothing is found in {code}"
  return d.steps

/-- The first sentence, as it is on the page -/
private def shownOf (code : String) : CommandElabM String := return String.join ((← stepsOf code)[0]!.text.toList.map (·.plain))

private def says (code : String) (wanted : List String) : CommandElabM Unit := do
  let found := (← stepsOf code).toList.flatMap sentences
  let lines (ls : List String) := "\n".intercalate ls
  unless found == wanted do throwError "{code}\n\nis\n\n{lines found}\n\nand not\n\n{lines wanted}"

set_option Elab.async false in
run_cmd do
  says "theorem t {α : Type} (w : Widget α) (hw : w.Tame) (x y : α) (h : Linked w x y) : 0 < w.size y := by
  have hx := h.left_marked
  have hs := hw x hx
  exact Nat.lt_of_lt_of_le hs h.size_le" [
    "Because Linked w x y, we have that w.mark x by Distill.Tests.WordsAroundConcepts.Linked.left_marked.",
    "Because w.Tame and w.mark x, we have that 0 < w.size x.", "We show that 0 < w.size y.",
    "  Because Linked w x y, we have that w.size x ≤ w.size y by Distill.Tests.WordsAroundConcepts.Linked.size_le.",
    "  Since 0 < w.size x and w.size x ≤ w.size y, 0 < w.size y."]
  -- Lean's own rule for the same object in two types, which nobody writes in English
  says "theorem t {α β : Type} (a : α) (b : β) (h : HEq a b) : HEq b a := HEq.rec (HEq.refl a) h" ["Since a ≍ b, b ≍ a."]
  says "theorem t (a : Prop) (ha : a) : a = True := eq_true ha" ["By eq_true, since a, a = True."]
  -- Two goals are left, and the theorem that leaves them is named.
  says "theorem t (m n : Nat) (P : Int → Prop) (hp : ∀ z, P z) : P (Int.subNatNat m n) := by
  apply Int.subNatNat_elim m n (fun m n i => P i)
  · intro i j
    exact hp _
  · intro i j
    exact hp _" [
    "We prove both parts.",
    "First, we show that for all natural numbers i and y, P i.",
    "  Let i and j be natural numbers.",
    "  Since P z for every z, P i.",
    "Next, we show that for all natural numbers i and y, P (Int.negSucc i).",
    "  Let i and j be natural numbers.",
    "  Since P z for every z, P (Int.negSucc i)."]
  let shown ← shownOf "theorem t (m n : Nat) (P : Int → Prop) (hp : ∀ z, P z) : P (Int.subNatNat m n) := by
  apply Int.subNatNat_elim m n (fun m n i => P i)
  · intro i j
    exact hp _
  · intro i j
    exact hp _"
  unless shown.startsWith "By Int.subNatNat_elim, it suffices to show (1) " do throwError shown
  -- The goal stays, and there is something new to know.
  says "theorem t (a b c d : Nat) (h : (a, b) = (c, d)) : a = c := by
  injection h with h1 h2" [
    "Since (a, b) = (c, d), a = c."]
  says "theorem t (a b : Nat) (xs ys : List Nat) (h : a :: xs = b :: ys) : ys = xs := by
  injection h with h1 h2
  exact h2.symm" ["Because a :: xs = b :: ys, we have that a = b and xs = ys.", "Since xs = ys, ys = xs."]
  says "theorem t (w : Widget Nat) (h : w = ⟨fun _ => 1, fun _ => True⟩) (k : ∀ x, w.size x = 1 → w.mark x) : w.mark 3 := by
  have := congrArg Widget.size h
  simp only at this
  apply k
  rw [this]" [
    "Because w = { size := fun x => 1, mark := fun x => True }, we have that w.size = fun x => 1.",
    "Because w.size = fun x => 1, we have that w.size = fun x => 1.",
    "Since for every x, if w.size x = 1 then w.mark x, it suffices to show that w.size 3 = 1.",
    "Since w.size = fun x => 1, w.size 3 = 1."]
  -- Arithmetic looks at every fact. That there is such a number says nothing beside the number itself.
  says "theorem t (m n : Int) (hm : ∃ a, m = 3 * a) (hn : ∃ b, n = 3 * b) : ∃ c, m + n = 3 * c := by
  obtain ⟨a, ha⟩ := id hm
  obtain ⟨b, hb⟩ := id hn
  exact ⟨a + b, by omega⟩" ["Since there exists an integer y such that m = 3 * y, we can choose a such that m = 3 * a.",
    "Since there exists an integer y such that n = 3 * y, we can choose b such that n = 3 * b.", "Take c = a + b.",
    "Since m = 3 * a and n = 3 * b, m + n = 3 * (a + b) by arithmetic."]
  says "theorem t (a b c d : Nat) (p : Nat → Prop) (h : (a, b) = (c, d)) : p a → p c := by
  injection h with h1 h2
  intro k
  rw [← h1]
  exact k" ["Because (a, b) = (c, d), we have that a = c and b = d.",
    "Suppose that p a.",
    "Since a = c, it suffices to show that p a.",
    "Therefore, p a."]
  -- What is left is no fact, and nobody knows this `m`.
  says "theorem t (p : Nat → Prop) (h0 : p 0) (hs : ∀ n, p n → p (n + 1)) (n : Nat) : p n := by
  refine Nat.rec h0 (fun m ih => ?_) n
  exact hs m ih" ["This step is proved in Lean (by refine); no English explanation is available. Goal before: p n. Goal after: p m.succ.",
    "Since p m, and for every y, if p y then p (y + 1), p m.succ."]
  -- All of an existence statement has to be there for it to be left out.
  says "theorem t (p q : Nat → Prop) (r : Prop) (g : p 3 → (∃ x, p x ∧ q x) → r) (hq : q 3) (hp : p 3) (ex : ∃ x, p x ∧ q x) : r := by exact g hp ex" ["Since p 3, and if p 3, then if there exists a natural number x such that p x and q x, then r, and there exists a natural number x such that p x and q x, r."]
  -- Nothing else says that i < n here, or that there is anything in α.
  says "theorem t (m i n : Nat) (h : m = 2 * i) (e : ∃ _ : i < n, m = 2 * i) : i < n := by simp_all" ["Since m = 2 * i, and there exists x : i < n such that m = 2 * i, i < n by simplification.",
    "  By Iff.of_eq, since m = 2 * i, and there exists x : i < n such that m = 2 * i, i < n."]
  says "theorem t (α : Type) (p : Nat → Prop) (r : Prop) (hp : p 3) (e : ∃ (n : Nat) (_ : α), p n) (g : p 3 → (∃ (n : Nat) (_ : α), p n) → r) : r := by exact g hp e" ["Since p 3, and there exists a natural number n such that there exists x : α such that p n, and if p 3, then if there exists a natural number n such that there exists x : α such that p n, then r, r."]
  -- Nobody can look up a private theorem, and without it the reason would be incomplete.
  says "private theorem hidden (a b : Prop) (h : a) (k : a → b) : b := k h
theorem t (a b : Prop) (h : a) (k : a → b) : b = True := eq_true (hidden a b h k)" ["This step is proved in Lean (by term); no English explanation is available. Goal before: b = True (closed)."]
  -- This uses the theorem itself, and without the induction that it stands for, it would be circular.
  says "theorem t (n : Nat) : 0 + n = n := by
  cases n with
  | zero => rfl
  | succ m => exact congrArg Nat.succ (t m)" [
    "We consider two cases for n.",
    "In the case where n = 0:",
    "  Therefore, 0 + 0 = 0.",
    "Case n = m + 1 holds for some m.",
    "  This step is proved in Lean (by exact); no English explanation is available. Goal before: 0 + (m + 1) = m + 1 (closed)."]

end Distill.Tests.WordsAroundConcepts
