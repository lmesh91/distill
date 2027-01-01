import Tests.Methods

/-!
# What is one step

A claim is one sentence if its proof only rearranges what is known, and the proof is its detail: this is what Distill looks for by itself when it reads such a sentence. A claim
or an object of the author inside of it is an idea, and then the proof is told.
-/

open Lean Elab Command Distill.Core

namespace Distill.Tests.OneStep

open Methods

set_option Elab.async false in
#eval show CommandElabM Unit from do
  explains "theorem t {α : Type} (A B : Set α) (x : α) (h : x ∈ A) (h1 : ¬x ∈ A \\ B) : x ∈ B := by
  have hB : x ∈ B := by
    dsimp only [Membership.mem, SDiff.sdiff, Distill.Set.Diff] at h1 ⊢
    simp only [not_and, Classical.not_not] at h1
    exact h1 h
  exact hB" ["?"]
  -- `k + m` is an idea.
  explains "theorem t (m n : Int) (hm : Even m) (hn : Even n) : Even (m + n) := by
  have h : ∃ c, m + n = 2 * c := by
    obtain ⟨a, ha⟩ := hm
    obtain ⟨b, hb⟩ := hn
    exact ⟨a + b, by omega⟩
  exact h" ["?"]
  -- The same with a claim of the author inside
  explains "theorem t (a b c : Int) (h : a = b) (k : b = c) (p : Prop) (hp : p) : p ∧ a = c := by
  have h1 : p ∧ a = c := by
    have h2 : a = c := by omega
    exact ⟨hp, h2⟩
  exact h1" ["?"]
  -- Objects from a fact: one sentence, though Lean has two lines
  explains "theorem t (m n : Int) (hm : Odd m) (hn : Odd n) : Even (m + n) := by
  have h1 : ∃ a b, m = 2 * a + 1 ∧ n = 2 * b + 1 := by
    obtain ⟨k, h⟩ := hm
    obtain ⟨k1, h1⟩ := hn
    exact ⟨k, k1, h, h1⟩
  have ⟨a, b, hm_eq, hn_eq⟩ := h1
  exact ⟨a + b + 1, by omega⟩" ["?"]
  -- A calculation says what it shows.
  explains "theorem t (x y z a b : Int) (h5 : x - y = 3 * a) (h6 : y - z = 3 * b) : 3 ∣ x - z := by
  have h7 : x - z = 3 * (a + b) := calc
    x - z = 3 * a + 3 * b := by omega
    _ = 3 * (a + b) := by omega
  exact ⟨a + b, h7⟩" ["?"]
  explains "theorem t (a : Int) : ∃ c, c = 3 * a + 4 := by
  obtain ⟨b, hb⟩ : ∃ b, b = 3 * a + 4 := ⟨_, rfl⟩
  exact ⟨b, hb⟩" ["?"]
  -- What a tactic needs to get ready is no step, and both facts are in the reason.
  explains "theorem t (a b : Int) (ha : Even a) (h3 : a.gcd b = 1) (h5 : Even b) : False := by
  simp only [Distill.Even] at ha h5
  simp only [Distill.exists_eq_mul] at ha h5
  have : ¬((2 : Int) ∣ a ∧ (2 : Int) ∣ b) := Distill.not_dvd_both h3 2 (by decide)
  omega" ["?"]
  -- Beside its parts, nobody has to be told that they exist. What is only in the whole is said.
  explains "theorem t (n : Int) (h : ∃ q r, n = 2 * q + r ∧ 0 ≤ r ∧ r < 2) : True := by
  obtain ⟨q, r, h1, h2⟩ := id h
  have h3 : r = 0 ∨ r = 1 := by
    obtain ⟨_, _, h6, _⟩ := h
    omega
  trivial" ["?"]

end Distill.Tests.OneStep
