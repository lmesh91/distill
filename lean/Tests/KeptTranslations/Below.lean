import Tests.KeptTranslationsLib

namespace Distill.Tests.KeptTranslations

/-! ## Edits that everything below can depend on -/

#eval check "a definition"
  (three (above := "def size (n : Nat) : Nat := n + 1") (below := "theorem s : size 1 = 2 := by\n  rfl"))
  (three (above := "def size (n : Nat) : Nat := 1 + n") (below := "theorem s : size 1 = 2 := by\n  rfl"))
  ("size" :: everything ++ ["s"])

#eval check "the name of a theorem" (three)
  (three (first := "theorem firs (a b : Nat) (h : a = b) : b = a := by\n  exact h.symm"))
  ("firs" :: ["middle", "last"]) everything

#eval check "a theorem that hides another"
  ("theorem A.first : 1 = 1 := by\n  rfl\nnamespace B\ntheorem u : 1 = 1 := by\n  exact A.first\nend B")
  ("theorem A.first : 1 = 1 := by\n  rfl\nnamespace B\ntheorem A.first : 1 = 1 := by\n  sorry\n" ++
    "theorem u : 1 = 1 := by\n  exact A.first\nend B")
  ["B.A.first", "B.u"] ["B.u"]

end Distill.Tests.KeptTranslations
