import Distill.Course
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
  exact hB" [
    "Because x ∈ A and x ∉ A \\ B, we have that x ∈ B.", "Therefore, x ∈ B."]
  -- `k + m` is an idea.
  explains "theorem t (m n : Int) (hm : Even m) (hn : Even n) : Even (m + n) := by
  have h : ∃ c, m + n = 2 * c := by
    obtain ⟨a, ha⟩ := hm
    obtain ⟨b, hb⟩ := hn
    exact ⟨a + b, by omega⟩
  exact h" ["We show that there exists an integer c such that m + n = 2 * c.", "  Since m is even, we can choose a such that m = 2 * a.",
    "  Since n is even, we can choose b such that n = 2 * b.", "  Take c = a + b.", "  Since m = 2 * a and n = 2 * b, m + n = 2 * (a + b) by arithmetic.",
    "Therefore, m + n is even."]
  -- It is one under a name, too. (Distill reads "Let c = a + b" as the choice of c already, so the sentence after it is one too many: #284.)
  explains "theorem t (m n : Int) (hm : Even m) (hn : Even n) : Even (m + n) := by
  have h : ∃ c, m + n = 2 * c := by
    obtain ⟨a, ha⟩ := hm
    obtain ⟨b, hb⟩ := hn
    let c := a + b
    exact ⟨c, by omega⟩
  exact h" ["We show that there exists an integer c such that m + n = 2 * c.", "  Since m is even, we can choose a such that m = 2 * a.",
    "  Since n is even, we can choose b such that n = 2 * b.", "  Let c = a + b.", "  Take c = c.",
    "  Since m = 2 * a and n = 2 * b, m + n = 2 * c by arithmetic.", "Therefore, m + n is even."] (readsBack := false)
  -- The same with a claim of the author inside
  explains "theorem t (a b c : Int) (h : a = b) (k : b = c) (p : Prop) (hp : p) : p ∧ a = c := by
  have h1 : p ∧ a = c := by
    have h2 : a = c := by omega
    exact ⟨hp, h2⟩
  exact h1" ["We show that p and a = c.",
    "  Because a = b and b = c, we have that a = c by arithmetic.", "  Therefore, p and a = c.", "Therefore, p and a = c."]
  -- However it is written
  explains "theorem t (a b c : Int) (h : a = b) (k : b = c) (p : Prop) (hp : p) : p ∧ a = c := by
  have h1 : p ∧ a = c := by
    have  h2\n      : a = c := by omega
    exact ⟨hp, h2⟩
  exact h1" ["We show that p and a = c.",
    "  Because a = b and b = c, we have that a = c by arithmetic.", "  Therefore, p and a = c.", "Therefore, p and a = c."]
  -- Objects from a fact: one sentence, though Lean has two lines
  explains "theorem t (m n : Int) (hm : Odd m) (hn : Odd n) : Even (m + n) := by
  have h1 : ∃ a b, m = 2 * a + 1 ∧ n = 2 * b + 1 := by
    obtain ⟨k, h⟩ := hm
    obtain ⟨k1, h1⟩ := hn
    exact ⟨k, k1, h, h1⟩
  have ⟨a, b, hm_eq, hn_eq⟩ := h1
  exact ⟨a + b + 1, by omega⟩" [
    "Since m and n are odd, we can choose a and b such that m = 2 * a + 1 and n = 2 * b + 1.",
    "  Since m is odd, we can choose k such that m = 2 * k + 1.",
    "  Since n is odd, we can choose k1 such that n = 2 * k1 + 1.",
    "  Take a = k.",
    "  Take b = k1.",
    "  Therefore, m = 2 * k + 1 and n = 2 * k1 + 1.",
    "We show that m + n is even.",
    "  Because m = 2 * a + 1 and n = 2 * b + 1, we have that m + n = 2 * (a + b + 1) by arithmetic.",
    "  Since m + n = 2 * (a + b + 1), m + n is even by the definition of even."]
  -- `have` without a type gives a name to what is known, and is no claim.
  explains "theorem t (R : Int → Int → Prop) (h1 : ∀ a b, R a b ↔ 3 ∣ a - b) (x y : Int) (h2 : R x y) : ∃ a, x - y = 3 * a := by
  have h4 : ∃ a, x - y = 3 * a := by
    have h := (h1 _ _).1 h2
    have ⟨c, h5⟩ := h
    exact ⟨c, h5⟩
  exact h4" [
    "Because R x y, and for every a and b, R a b if and only if 3 ∣ a - b, we have that there exists an integer a such that x - y = 3 * a.",
    "  Because R x y, and for every a and b, R a b if and only if 3 ∣ a - b, we have that 3 ∣ x - y.",
    "  Since 3 ∣ x - y, we can choose c such that x - y = 3 * c.", "  Take a = c.", "  Therefore, x - y = 3 * c.",
    "Therefore, there exists an integer a such that x - y = 3 * a."]
  explains "theorem t (p q r s : Prop) (h : p) (f : p → q) (g : q → r) (hs : s) : s ∧ r := by
  have h1 : r := by
    have a := f h
    exact g a
  exact ⟨hs, h1⟩" ["Because p, and if p then q, and if q then r, we have that r.", "  Because p, and if p then q, we have that q.",
    "  Since q, and if q then r, r.", "Therefore, s and r."]
  -- A name for a part of what the reader has just seen is no detail. (That only q is needed is #279.)
  explains "theorem t (p q r s : Prop) (h : p ∧ q) (g : q → r) (hs : s) : s ∧ r := by
  have h1 : r := by
    have k := h.2
    exact g k
  exact ⟨hs, h1⟩" ["Because q, and if q then r, we have that r.", "Therefore, s and r."] (readsBack := false)
  -- A calculation says what it shows.
  explains "theorem t (x y z a b : Int) (h5 : x - y = 3 * a) (h6 : y - z = 3 * b) : 3 ∣ x - z := by
  have h7 : x - z = 3 * (a + b) := calc
    x - z = 3 * a + 3 * b := by omega
    _ = 3 * (a + b) := by omega
  exact ⟨a + b, h7⟩" [
    "We have x - z = 3 * a + 3 * b (by arithmetic, since x - y = 3 * a and y - z = 3 * b) = 3 * (a + b) (by arithmetic).",
    "  Since x - y = 3 * a and y - z = 3 * b, x - z = 3 * a + 3 * b by arithmetic.", "  By arithmetic, 3 * a + 3 * b = 3 * (a + b).",
    "Since x - z = 3 * (a + b), 3 ∣ x - z."]
  explains "theorem t (a : Int) : 2 ∣ 6 * a + 8 := by
  obtain ⟨b, hb⟩ : ∃ b, b = 3 * a + 4 := ⟨_, rfl⟩
  have h : 6 * a + 8 = 2 * b := by omega
  exact ⟨b, h⟩" ["Let b = 3 * a + 4.", "Because b = 3 * a + 4, we have that 6 * a + 8 = 2 * b by arithmetic.", "Since 6 * a + 8 = 2 * b, 2 ∣ 6 * a + 8."]
  -- What a tactic needs to get ready is no step, and both facts are in the reason.
  explains "theorem t (a b : Int) (ha : Even a) (h3 : a.gcd b = 1) (h5 : Even b) : False := by
  simp only [Distill.Even] at ha h5
  simp only [Distill.exists_eq_mul] at ha h5
  have : ¬((2 : Int) ∣ a ∧ (2 : Int) ∣ b) := Distill.not_dvd_both h3 2 (by decide)
  omega" [
    "Since a and b are even and a and b are coprime, we have a contradiction by divisibility of powers."]
  -- "For every x ∈ A" says nothing if A is empty, so there has to be an object before a step can use it.
  explains "theorem t {α : Type} (A : Set α) (f : α → Int) (c : Int) (h : ∃ x, x ∈ A) (k : ∀ x, f x = c) (j : ∀ x, f x > 0) : c ≥ 1 := by
  have t : c ≥ 1 := by
    obtain ⟨x, _⟩ := h
    have h1 := k x
    have h2 := j x
    omega
  exact t" ["Because there exists x such that x ∈ A, and for every x, f x = c, and for every x, f x > 0, we have that c ≥ 1.",
    "  Choose x ∈ A.", "  Because f y = c for every y, we have that f x = c.", "  Because f y > 0 for every y, we have that f x > 0.",
    "  Since f x = c and f x > 0, c ≥ 1 by arithmetic.", "Therefore, c ≥ 1."] (readsBack := false)
  -- A calculation that needs no fact is there for the reader.
  explains "theorem t (k : Int) : ∃ j, 2 * k + 2 = 2 * j := ⟨k + 1, by omega⟩" ["Take j = k + 1.", "By arithmetic, 2 * k + 2 = 2 * (k + 1)."]
  -- `p` is still there, and what follows is about it. After `⟨x, y, rfl⟩` it is not.
  explains "theorem t {A B C : Set Int} (h : A ⊆ B) : Product A C ⊆ Product B C := by
  intro p hp
  obtain ⟨x, y, e⟩ : ∃ x y, p = (x, y) := ⟨p.1, p.2, rfl⟩
  exact sorry" ["Let p ∈ Product A C.",
    "  By the definition of subset, it suffices to show that for every p ∈ Product A C, p ∈ Product B C.", "Let x and y be such that p = (x, y).", "Proof omitted."] (readsBack := false)
  -- Beside its parts, nobody has to be told that they exist. What is only in the whole is said.
  explains "theorem t (n : Int) (h : ∃ q r, n = 2 * q + r ∧ 0 ≤ r ∧ r < 2) : True := by
  obtain ⟨q, r, h1, h2⟩ := id h
  have h3 : r = 0 ∨ r = 1 := by
    obtain ⟨_, _, h6, _⟩ := h
    omega
  trivial" [
    "Since there exist integers y and z such that n = 2 * y + z and 0 ≤ z and z < 2, we can choose q and r such that n = 2 * q + r and 0 ≤ r and r < 2.",
    "Because 0 ≤ r and r < 2, we have that r = 0 or r = 1.", "  Let w and w' be such that n = 2 * w + w' and 0 ≤ w' and w' < 2.",
    "  Since 0 ≤ r and r < 2, r = 0 or r = 1 by arithmetic.", "Therefore, True."] (readsBack := false)

/-! ## What the sentence has to say

Found in the review of #281: a claim became one step, and the sentence said something else, or less than the proof. -/

/-- These lines are among the steps of the last theorem, in this order, and nothing that contains one of `without`. -/
def saysAmongOthers (lean : String) (lines : List String) (without : List String := []) : CommandElabM Unit := do
  let doc ← Reasons.inspect ("open Distill Distill.Set\n" ++ lean)
  let some d := doc.declarations.back? | throwError "nothing to explain in {lean}"
  let found := withChildren "" d.steps
  unless lines.Sublist found && !without.any fun part => found.any fun line => (line.splitOn part).length > 1 do throwError "{lean}\n\n{"\n".intercalate found}"

set_option Elab.async false in
#eval show CommandElabM Unit from do
  -- What is chosen comes from the fact that says it exists, and not from the last one.
  saysAmongOthers "theorem t (m n : Int) (hm : Even m) (hn : Odd n) (r : Prop) (g : ∀ a b, m = 2 * a → n = 2 * b + 1 → r) : r := by
  have h1 : ∃ a, m = 2 * a := hm
  have h2 : ∃ b, n = 2 * b + 1 := hn
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  exact g a b ha hb" ["Let a be such that m = 2 * a."]
  -- Of two facts that say the same, one stays.
  saysAmongOthers "theorem t (a b : Int) (h1 : a ≤ b ∧ b ≤ a) (h2 : b ≤ a ∧ a ≤ b) : a = b := by
  have h := Int.le_antisymm h1.1 h2.1
  exact h" ["Because a ≤ b and b ≤ a, we have that a = b by Int.le_antisymm."]
  -- A proof that cites a theorem is told, and not put into one sentence.
  saysAmongOthers "theorem big (a b : Int) (h : 0 < a) (k : 0 < b) : 0 < a + b := by omega

theorem t (a b : Int) (h : 0 < a) (k : 0 < b) (p : Prop) (hp : p) : 0 < a + b ∧ p := by
  have h1 : 0 < a + b := by
    have h2 := big a b h k
    exact h2
  exact ⟨h1, hp⟩" ["By big, since 0 < a and 0 < b, 0 < a + b."]
  -- So nobody reads "because a = b" before that is known, and "by big" is not said of the case that it is not about.
  saysAmongOthers "theorem t (a b c : Int) (h : a ≤ b) (k : b ≤ a) (f : Int → Int) (e : a = b → f a = c) (p : Prop) (hp : p) : p ∧ f a = c := by
  have m : f a = c := by
    have n := Int.le_antisymm h k
    exact e n
  exact ⟨hp, m⟩" ["We show that f a = c."] ["Because a = b"]
  saysAmongOthers "theorem big (a b : Int) (h : 0 < a) (k : 0 < b) : 0 < a + b := by omega

theorem t (a b : Int) (h : 0 < a ∨ a = 0) (k : 0 < b) (q : Prop) (hq : q) : q ∧ 0 < a + b := by
  have l : 0 < a + b := by
    rcases h with h | h
    · exact big a b h k
    · rw [h]; omega
  exact ⟨hq, l⟩" ["We show that 0 < a + b.", "  In the case where 0 < a:"]
  -- What the author has only stated is named, whatever it is about.
  saysAmongOthers "axiom magic (p : Prop) : p

theorem t (a : Int) (q : Prop) (hq : q) : q ∧ a = 17 := by
  have h : a = 17 := by
    have k := magic (a = 17)
    exact k
  exact ⟨hq, h⟩" [] ["We have that a = 17."]
  -- Also if only a rewriting step uses it, which does not name it
  saysAmongOthers "axiom ax7 : ∀ (f : Int → Int) x, f x = 7

theorem t (f : Int → Int) (a : Int) (h : f a = a) : a = 7 := by
  simp only [ax7] at h
  omega" [] ["Since f a = 7 and"]
  saysAmongOthers "theorem hf7 (x : Int) : x * 0 = 0 := Int.mul_zero x

theorem t (a b : Int) (h : a * 0 = b) (p : Prop) (hp : p) : p ∧ b = 0 := by
  have k : b = 0 := by
    simp only [hf7] at h
    exact h.symm
  exact ⟨hp, k⟩" [] ["We have that b = 0."]
  -- The details say what each case supposes.
  saysAmongOthers "theorem t {α : Type} (A B C : Set α) (x : α) (h : x ∈ A ∨ x ∈ B) (hA : A ⊆ C) (hB : B ⊆ C) (p : Prop) (hp : p) : p ∧ x ∈ C := by
  have h1 : x ∈ C := by
    rcases h with a | b
    · exact hA x a
    · exact hB x b
  exact ⟨hp, h1⟩" ["  In the case where x ∈ A:", "  In the case where x ∈ B:"]
  -- Cases that are the whole proof are told.
  saysAmongOthers "theorem t {α : Type} (A B C : Set α) : A ∩ (B ∪ C) ⊆ (A ∩ B) ∪ (A ∩ C) := by
  intro x hx
  have h : x ∈ (A ∩ B) ∪ (A ∩ C) := by
    obtain ⟨hA, hBC⟩ := hx
    rcases hBC with hB | hC
    · exact Or.inl ⟨hA, hB⟩
    · exact Or.inr ⟨hA, hC⟩
  exact h" ["We show that x ∈ A ∩ B ∪ A ∩ C."]
  -- That it is 42 is the idea.
  saysAmongOthers "theorem t (r : Prop) (g : (∃ n : Nat, n * n = 1764) → r) : r := by
  have h : ∃ n : Nat, n * n = 1764 := by
    exact ⟨42, rfl⟩
  exact g h" ["  We claim that n = 42 works."]
  saysAmongOthers "theorem t (a b : Rat) (h : a < b) (r : Prop) (g : (∃ c, a < c ∧ c < b) → r) : r := by
  have h1 : ∃ c, a < c ∧ c < b := by
    exact ⟨(a + b) / 2, by grind, by grind⟩
  exact g h1" [] ["Because a < b, we have that there exists"]

/-! ## Without loss of generality

What the steps do decides, and not how they are written: afterwards one fact more is known of objects with the same names. This is the Lean that Distill writes for the
sentence. Distill reads the sentences again, and asks about reasons that the last ones do not need, which `omega` has used (#279). -/

set_option Elab.async false in
#eval show CommandElabM Unit from do
  explains "theorem t (a b : Int) (h1 : 0 < a) (h2 : 0 < b) : ¬a ^ 2 = 2 * b ^ 2 := by
  intro ha2_eq
  have other : (∀ (a b : Int), 0 < a → 0 < b → a ^ 2 = 2 * b ^ 2 → a.gcd b = 1 → False) → ¬a.gcd b = 1 → False := by
    intro general h3
    obtain ⟨d, a', b', hd, rfl, rfl, hcoprime⟩ := Distill.exists_coprime a b (by omega)
    refine general a' b' ?_ ?_ ?_ hcoprime
    · exact Distill.pos_of_mul_pos hd (by assumption)
    · exact Distill.pos_of_mul_pos hd (by assumption)
    · exact Int.eq_of_mul_eq_mul_left (a := d ^ (2)) (Int.ne_of_gt (Int.pow_pos hd)) (by simp only [Int.mul_pow] at *; grobner)
  suffices general : ∀ (a b : Int), 0 < a → 0 < b → a ^ 2 = 2 * b ^ 2 → a.gcd b = 1 → False from Classical.byCases (general a b h1 h2 ha2_eq) (other general)
  clear other a b h1 h2 ha2_eq
  intro a b h1 h2 ha2_eq h3
  have ha2_even : Even (a ^ 2) := ⟨b ^ 2, ha2_eq⟩
  have ha_even : Even a := by
    simp only [Distill.Even, Distill.exists_eq_mul] at ha2_even ⊢
    have : (2 : Int) ∣ a := Distill.dvd_of_dvd_pow 2 (by decide) a 2 (by omega)
    omega
  have ⟨k, ha_eq⟩ : ∃ k, a = 2 * k := ha_even
  have h4 : 4 * k ^ 2 = 2 * b ^ 2 := by grobner
  have hb2_eq : b ^ 2 = 2 * k ^ 2 := by omega
  have h5 : Even (b ^ 2) ∧ Even b := by
    refine ⟨?_, ?_⟩
    · simp only [Distill.Even] at ha2_even ha_even ⊢
      simp only [Distill.exists_eq_mul]
      omega
    · simp only [Distill.Even] at ha2_even ha_even ⊢
      simp only [Distill.exists_eq_mul]
      have : (2 : Int) ∣ b := Distill.dvd_of_dvd_pow 2 (by decide) b 2 (by omega)
      omega
  simp only [Distill.Even] at ha2_even ha_even h5
  simp only [Distill.exists_eq_mul] at ha_even h5
  have : ¬((2 : Int) ∣ a ∧ (2 : Int) ∣ b) := Distill.not_dvd_both h3 2 (by decide)
  omega" [
    "Suppose, for contradiction, that a ^ 2 = 2 * b ^ 2.",
    "Without loss of generality, suppose that a and b are coprime.",
    "  Suppose that for all integers y and z, if 0 < y, then if 0 < z, then if y ^ 2 = 2 * z ^ 2, then y and z are not coprime.",
    "  Suppose, for contradiction, that a and b are not coprime.",
    "  Since 0 < a, we can choose d, a', and b' such that 0 < d, a' and b' are coprime, a = d * a', and b = d * b'.",
    "  We prove all parts.",
    "  First, we show that 0 < a'.",
    "    Since 0 < d and 0 < d * a', 0 < a'.",
    "  Next, we show that 0 < b'.",
    "    Since 0 < d and 0 < d * b', 0 < b'.",
    "  Next, we show that a' ^ 2 = 2 * b' ^ 2.",
    "    We show that d ^ 2 ≠ 0.",
    "      Because 0 < d, we have that 0 < d ^ 2 by Int.pow_pos.",
    "      Since 0 < d ^ 2, d ^ 2 ≠ 0 by Int.ne_of_gt.",
    "    We show that d ^ 2 * a' ^ 2 = d ^ 2 * (2 * b' ^ 2).",
    "      We have that (d * a') ^ 2 = 2 * (d * b') ^ 2 ↔ d ^ 2 * a' ^ 2 = 2 * (d * b') ^ 2 (by Int.mul_pow) ↔ d ^ 2 * a' ^ 2 = 2 * (d ^ 2 * b' ^ 2) (by Int.mul_pow).",
    "      Since d ^ 2 * a' ^ 2 = 2 * (d ^ 2 * b' ^ 2), d ^ 2 * a' ^ 2 = d ^ 2 * (2 * b' ^ 2).",
    "    By Int.eq_of_mul_eq_mul_left, since d ^ 2 ≠ 0 and d ^ 2 * a' ^ 2 = d ^ 2 * (2 * b' ^ 2), a' ^ 2 = 2 * b' ^ 2.",
    "Because a ^ 2 = 2 * b ^ 2, we have that a ^ 2 is even by the definition of even.",
    "Because a ^ 2 is even, we have that a is even by divisibility of powers.",
    "Since a is even, we can choose k such that a = 2 * k.",
    "Because a ^ 2 = 2 * b ^ 2 and a = 2 * k, we have that 4 * k ^ 2 = 2 * b ^ 2 by algebra.",
    "Because 4 * k ^ 2 = 2 * b ^ 2, we have that b ^ 2 = 2 * k ^ 2 by arithmetic.",
    "Because 4 * k ^ 2 = 2 * b ^ 2, we have that b ^ 2 is even and b is even by divisibility of powers.",
    "  We prove both parts.",
    "  First, we show that b ^ 2 is even.",
    "    Since 4 * k ^ 2 = 2 * b ^ 2, b ^ 2 is even by arithmetic.",
    "  Next, we show that b is even.",
    "    Since 4 * k ^ 2 = 2 * b ^ 2, b is even by divisibility of powers.",
    "Since a and b are coprime and a is even, we have a contradiction by divisibility of powers."] (readsBack := false)

set_option Elab.async false in
#eval show CommandElabM Unit from do
  explains "theorem t : ¬∃ a b : Int, 0 < a ∧ 0 < b ∧ a ^ 3 = 2 * b ^ 3 := by
  intro h1
  have ⟨a, ha⟩ := h1
  have ⟨b, ⟨h1, ⟨h2, ha3_eq⟩⟩⟩ := ha
  have nonneg : ∀ (a' b' : Int), 0 < a' → 0 < b' → a' ^ 3 = 2 * b' ^ 3 → 0 ≤ a' + b' := by
    intro a' b' h h3 h4
    omega
  have other : (∀ (a b : Int), 0 < a → 0 < b → a ^ 3 = 2 * b ^ 3 → (∀ (a' b' : Int), 0 < a' → 0 < b' → a' ^ 3 = 2 * b' ^ 3 → a + b ≤ a' + b') → False) → False := by
    intro general
    refine Classical.byContradiction fun contrary => ?_
    have smaller : ∀ (size : Nat) (a : Int) (b : Int), (0 < a) → (0 < b) → (a ^ 3 = 2 * b ^ 3) → (a + b).toNat = size → False := by
      intro size
      induction size using Nat.strongRecOn with
      | _ size smaller =>
        intro a b h1 h2 ha3_eq hsize
        refine contrary (general a b h1 h2 ha3_eq ?_)
        intro a' b' h1' h2' ha3_eq'
        refine Classical.byContradiction fun larger => ?_
        have := nonneg a' b' h1' h2' ha3_eq'
        exact smaller (a' + b').toNat (by omega) a' b' h1' h2' ha3_eq' rfl
    exact smaller _ a b h1 h2 ha3_eq rfl
  refine other ?_
  clear other a b h1 h2 ha3_eq ha nonneg
  intro a b h1 h2 ha3_eq smallest2
  have ha3_even : Even (a ^ 3) := ⟨b ^ 3, ha3_eq⟩
  have ha_even : Even a := by
    simp only [Distill.Even, Distill.exists_eq_mul] at ha3_even ⊢
    have : (2 : Int) ∣ a := Distill.dvd_of_dvd_pow 2 (by decide) a 3 (by omega)
    omega
  have ⟨x, ha_eq⟩ : ∃ x, a = 2 * x := ha_even
  have h3 : 8 * x ^ 3 = 2 * b ^ 3 := by grobner
  have hb3_eq : b ^ 3 = 4 * x ^ 3 := by omega
  have hb3_even : Even (b ^ 3) := ⟨b ^ 3 / 2, by omega⟩
  have hb_even : Even b := by
    simp only [Distill.Even, Distill.exists_eq_mul] at hb3_even ⊢
    have : (2 : Int) ∣ b := Distill.dvd_of_dvd_pow 2 (by decide) b 3 (by omega)
    omega
  have ⟨y, hb_eq⟩ : ∃ y, b = 2 * y := hb_even
  have hx3_eq : x ^ 3 = 2 * y ^ 3 := by grobner
  have h4 : (0 < x ∧ 0 < y ∧ x ^ 3 = 2 * y ^ 3) ∧ x + y < a + b := ⟨⟨by omega, ⟨by omega, hx3_eq⟩⟩, by omega⟩
  exact absurd (smallest2 _ _ h4.left.left h4.left.right.left hx3_eq) (by omega)" [
    "Suppose, for contradiction, that there exist integers a and b such that 0 < a and 0 < b and a ^ 3 = 2 * b ^ 3.",
    "Let a and b be such that 0 < a, 0 < b, and a ^ 3 = 2 * b ^ 3.",
    "Choose a solution (a, b) with a + b minimal.",
    "  We show that for all integers a' and b', if 0 < a', then if 0 < b', then if a' ^ 3 = 2 * b' ^ 3 then 0 ≤ a' + b'.",
    "    Let a' and b' be integers.\nSuppose that 0 < a'.\nSuppose that 0 < b'.\nSuppose that a' ^ 3 = 2 * b' ^ 3.",
    "    Since 0 < a' and 0 < b', 0 ≤ a' + b' by arithmetic.",
    "Because a ^ 3 = 2 * b ^ 3, we have that a ^ 3 is even by the definition of even.",
    "Because a ^ 3 is even, we have that a is even by divisibility of powers.",
    "Since a is even, we can choose x such that a = 2 * x.",
    "Because a ^ 3 = 2 * b ^ 3 and a = 2 * x, we have that 8 * x ^ 3 = 2 * b ^ 3 by algebra.",
    "Because 8 * x ^ 3 = 2 * b ^ 3, we have that b ^ 3 = 4 * x ^ 3 by arithmetic.",
    "Because 8 * x ^ 3 = 2 * b ^ 3, we have that b ^ 3 is even by the definition of even.",
    "  Since 8 * x ^ 3 = 2 * b ^ 3, b ^ 3 = 2 * (b ^ 3 / 2) by arithmetic.",
    "Because b ^ 3 is even, we have that b is even by divisibility of powers.",
    "Since b is even, we can choose y such that b = 2 * y.",
    "Because a ^ 3 = 2 * b ^ 3, a = 2 * x, and b = 2 * y, we have that x ^ 3 = 2 * y ^ 3 by algebra.",
    "Because 0 < a, 0 < b, a = 2 * x, b = 2 * y, and x ^ 3 = 2 * y ^ 3, we have that (0 < x ∧ 0 < y ∧ x ^ 3 = 2 * y ^ 3) ∧ x + y < a + b.",
    "  Since 0 < a and a = 2 * x, 0 < x by arithmetic.",
    "  Since 0 < b and b = 2 * y, 0 < y by arithmetic.",
    "  Since 0 < a, 0 < b, a = 2 * x, and b = 2 * y, x + y < a + b by arithmetic.",
    "This contradicts the fact that for every a' and b', if 0 < a', then if 0 < b', then if a' ^ 3 = 2 * b' ^ 3 then a + b ≤ a' + b' by arithmetic."] (readsBack := false)

/-! An induction, and a number that is the smallest of others, are something else. -/

set_option Elab.async false in
#eval show CommandElabM Unit from do
  saysAmongOthers "theorem t (p : Nat → Prop) (k : ∀ n, (∀ m, m < n → p m) → p n) (n : Nat) : p n := by
  have other : (∀ n, (∀ m, m < n → p m) → p n) → p n := by
    intro h
    exact Nat.strongRecOn n h
  refine other ?_
  clear other n
  intro n ih
  exact k n ih" [] ["loss of generality", "Choose a solution"]
  saysAmongOthers "theorem t (p s : Nat → Prop) (q : Prop) (a : Nat) (h : p a) (g : ∀ a, p a → (∀ x, s x → a ≤ x) → q) (k : ∃ b, p b ∧ ∀ x, s x → b ≤ x) : q := by
  have other : (∀ a, p a → (∀ x, s x → a ≤ x) → q) → q := by
    intro general
    obtain ⟨b, h1, h2⟩ := k
    exact general b h1 h2
  refine other ?_
  clear other a h
  intro a h m
  exact g a h m" [] ["loss of generality", "Choose a solution"]
  saysAmongOthers "theorem t (q s : Nat → Prop) (k : ∀ n, (∀ m, m < n → q m → s m) → q n → s n) (n : Nat) : q n → s n := by
  have other : (∀ n, (∀ m, m < n → q m → s m) → q n → s n) → q n → s n := by
    intro h
    exact Nat.strongRecOn n h
  refine other ?_
  clear other n
  intro n ih
  exact k n ih" [] ["loss of generality"]
  saysAmongOthers "theorem t (p : Nat → Prop) (h0 : p 0) (k : ∀ n, 0 < n ∧ (∀ m, m < n → p m) → p n) (n : Nat) : p n := by
  have other : (∀ n, 0 < n ∧ (∀ m, m < n → p m) → p n) → p n := by
    intro h
    induction n using Nat.strongRecOn with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with z | z
      · subst z; exact h0
      · exact h n ⟨z, ih⟩
  refine other ?_
  clear other n
  intro n ih
  exact k n ih" [] ["loss of generality"]
  saysAmongOthers "theorem t (c : Nat) (p : Nat → Prop) (q : Prop) (a : Nat) (h : p a) (k : ∀ x, p x → c ≤ x) (g : ∀ a, p a → (∀ x, p x → c ≤ x) → q) : q := by
  have other : (∀ a, p a → (∀ x, p x → c ≤ x) → q) → q := by
    intro general
    exact general a h k
  refine other ?_
  clear other a h k
  intro a h k
  exact g a h k" [] ["Choose a solution"]

  -- What the author claims on the way is told, and above all what is not proved.
  saysAmongOthers "theorem t (p : Int → Int → Prop) (sym : ∀ a b, p b a → p a b) (k : ∀ a b, a ≤ b → p a b) (a b : Int) : p a b := by
  have other : (∀ (a b : Int), a ≤ b → p a b) → ¬a ≤ b → p a b := by
    intro general h
    exact sym a b (general b a (by omega))
  have bad : False := by sorry
  clear bad
  suffices general : ∀ (a b : Int), a ≤ b → p a b from Classical.byCases (general a b) (other general)
  clear other a b
  intro a b h
  exact k a b h" ["This is a contradiction.", "  Proof omitted."] ["loss of generality"]
  saysAmongOthers "theorem t (p : Int → Int → Prop) (sym : ∀ a b, p b a → p a b) (k : ∀ a b, a ≤ b → p a b) (a b : Int) : p a b := by
  have other : (∀ (a b : Int), a ≤ b → p a b) → ¬a ≤ b → p a b := by
    intro general h
    exact sym a b (general b a (by omega))
  suffices general : ∀ (a b : Int), a ≤ b → p a b from Classical.byCases (general a b) (other general)
  clear other a b
  intro a b h
  exact k a b h" ["Without loss of generality, suppose that a ≤ b."]
  saysAmongOthers "theorem t (p : Int → Prop) (k : ∀ a, 0 ≤ a → p a) (a : Int) : p a := by
  have bad : False := by sorry
  suffices general : ∀ (a : Int), 0 ≤ a → p a from bad.elim
  clear bad a
  intro a h
  exact k a h" ["This is a contradiction.", "  Proof omitted."] ["loss of generality"]
  saysAmongOthers "theorem t (p : Int → Prop) (k : ∀ a, 0 ≤ a → p a) (s : ∀ a, p (-a) → p a) (a : Int) : p a := by
  have neg : ¬0 ≤ a → 0 ≤ -a := by omega
  have other : (∀ (a : Int), 0 ≤ a → p a) → ¬0 ≤ a → p a := fun general h => s a (general _ (neg h))
  suffices general : ∀ (a : Int), 0 ≤ a → p a from Classical.byCases (general a) (other general)
  clear other neg a
  intro a h
  exact k a h" ["Without loss of generality, suppose that 0 ≤ a.", "  We have that if ¬0 ≤ a then 0 ≤ -a by arithmetic.",
    "  Because for every y, if p (-y) then p y, and if ¬0 ≤ a then 0 ≤ -a, we have that if for every y, if 0 ≤ y then p y, then if ¬0 ≤ a then p a."]
  saysAmongOthers "theorem t (p : Int → Int → Prop) (k : ∀ a b, a ≤ b → p a b) (a b : Int) : p a b := by
  have other : (∀ (a b : Int), a ≤ b → p a b) → ¬a ≤ b → p a b := by sorry
  suffices general : ∀ (a b : Int), a ≤ b → p a b from Classical.byCases (general a b) (other general)
  clear other a b
  intro a b h
  exact k a b h" ["Without loss of generality, suppose that a ≤ b.", "  Proof omitted."]
  saysAmongOthers "theorem t (p : Int → Int → Prop) (k : ∀ a b, a ≤ b → p a b) (sym : ∀ a b, p b a → p a b) (a b : Int) : p a b := by
  have one : (∀ (a b : Int), a ≤ b → p a b) → b < a → p a b := by
    intro general h
    exact sym a b (general b a (by omega))
  have two : (∀ (a b : Int), a ≤ b → p a b) → p 7 3 := by sorry
  suffices general : ∀ (a b : Int), a ≤ b → p a b from Classical.byCases (general a b) (fun h => one general (by omega))
  clear one two a b
  intro a b h
  exact k a b h" ["We have that if for every y and z, if y ≤ z then p y z, then p 7 3.", "  Proof omitted."] ["loss of generality"]

end Distill.Tests.OneStep
