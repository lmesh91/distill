import Tests.KeptTranslationsLib

namespace Distill.Tests.KeptTranslations

/-! ## Edits of a theorem that others use -/

#eval check "a proof becomes unfinished" (three)
  (three (first := "theorem first (a b : Nat) (h : a = b) : b = a := by\n  sorry")) ["first", "middle"]

#eval check "a proof gets an error" (three)
  (three (first := "theorem first (a b : Nat) (h : a = b) : b = a := by\n  exact h"))
  ["first", "middle"]

#eval check "a proof uses another axiom"
  (three (first := "theorem first (a b : Nat) (h : a = b) : b = a := by\n  exact h.symm"))
  (three (first := "theorem first (a b : Nat) (h : a = b) : b = a := by\n  exact (Classical.em (b = a)).elim id fun _ => h.symm"))
  ["first", "middle"]

#eval check "a statement" (three)
  (three (first := "theorem first (a b : Nat) (h : a = b) : b = a ∨ False := by\n  exact .inl h.symm"))
  ["first", "middle"]

#eval check "the name of a variable in a statement" (three)
  (three (first := "theorem first (m n : Nat) (h : m = n) : n = m := by\n  exact h.symm"))
  ["first", "middle"]

#eval check "a comment that explains a theorem" (three)
  (three (first := "/-- Turned around. -/\ntheorem first (a b : Nat) (h : a = b) : b = a := by\n  exact h.symm"))
  ["first", "middle"]

#eval check "sorry is passed on"
  ("theorem one : 1 = 1 := by\n  rfl\ntheorem two : 1 = 1 := by\n  exact one\n" ++
    "theorem three : 1 = 1 := by\n  exact two\ntheorem other : 2 = 2 := by\n  rfl")
  ("theorem one : 1 = 1 := by\n  sorry\ntheorem two : 1 = 1 := by\n  exact one\n" ++
    "theorem three : 1 = 1 := by\n  exact two\ntheorem other : 2 = 2 := by\n  rfl")
  ["one", "two", "three"]

/-- The value of `g` is proved by `rfl`, or not, which decides whether `dsimp` uses it. -/
private def withDsimp (proof : String) : String :=
  s!"def f (n : Nat) : Nat := n\ndef g (n : Nat) : Nat := f n\n\
    theorem g_eq (n : Nat) : g n = f n := {proof}\n\
    theorem user (n : Nat) (h : f n = 3) : g n = 3 := by\n  try dsimp only [g_eq]\n  exact h\n\
    example (n : Nat) (h : f n = 3) : g n = 3 := by\n  try dsimp only [g_eq]\n  exact h"

#eval check "whether dsimp can use a theorem" (withDsimp "rfl")
  (withDsimp "by\n  exact Eq.trans rfl (Eq.refl (f n))") ["g_eq", "user", "_example"]

/-- `last` does not mention `first`, but `simp` can use it there. -/
private def withSimp (statement : String) : String :=
  s!"theorem first (n : Nat) : {statement} := by\n  omega\nattribute [simp] first\n\
    theorem last (n : Nat) : n = n := by\n  rfl"

#eval check "a theorem that gets an attribute later" (withSimp "n + 1 = 1 + n")
  (withSimp "n + 2 = 2 + n") ["first", "last"]

end Distill.Tests.KeptTranslations
