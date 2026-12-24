import Tests.KeptTranslationsLib

namespace Distill.Tests.KeptTranslations

/-! ## Edits that change one declaration -/

#eval check "a proof" (three) (three (first :=
  "theorem first (a b : Nat) (h : a = b) : b = a := by\n  have k := h\n\n  exact k.symm")) ["first"]

#eval check "the last proof" (three)
  ((three).replace "  exact ⟨hp, hq⟩" "  constructor\n  · exact hp\n  · exact hq") ["last"]

#eval check "blank lines and comments above" (three) (three (above := "\n-- A comment.\n\n")) []

#eval check "a comment between" (three) (three (between := "\n/- A comment. -/\n")) []

#eval check "comments after a command"
  ("infixl:65 \" ⋆ \" => Nat.add\ndef one : Nat := 1\n" ++ three)
  ("infixl:65 \" ⋆ \" => Nat.add\n-- A comment.\ndef one : Nat := 1 -- Another.\n" ++ three (between := "  -- Another."))
  []

#eval check "a section title" (three) (three (above := "/-! # Title -/\n")) []

#eval check "a new example" (three) (three (between := "example : 1 + 1 = 2 := by rfl\n"))
  ["_example"] []

#eval check "an English proof"
  ("distill theorem swapping\n  Let A and B be sets.\n  Then A ∩ B ⊆ B ∩ A.\nproof\n" ++
    "  Let x ∈ A ∩ B.\n  Therefore, x ∈ B ∩ A (by the definition of intersection).\n" ++ three)
  ("distill theorem swapping\n  Let A and B be sets.\n  Then A ∩ B ⊆ B ∩ A.\nproof\n" ++
    "  Let y ∈ A ∩ B.\n  We have that y ∈ B (by the definition of intersection).\n" ++
    "  Therefore, y ∈ B ∩ A (by the definition of intersection).\n" ++ three)
  ["swapping"]

/-! ## Moving, removing and repeating -/

#eval check "a removed theorem" (three)
  ((three).replace "theorem last (p q : Prop) (hp : p) (hq : q) : p ∧ q := by\n  exact ⟨hp, hq⟩" "") [] ["last"]

#eval check "a removed theorem that is used" (three) (three (first := "")) ["middle", "last"] everything

#eval check "the same text twice" ("section\nvariable (n : Nat)\ntheorem v : 1 = 1 := by\n  rfl\nend\n" ++ three)
  ("section\nend\nsection\nvariable (n : Nat)\ntheorem v : 1 = 1 := by\n  rfl\nend\n" ++ three) ("v" :: everything)

#eval check "a command that starts further right" ("theorem a : 1 = 1 := rfl\ntheorem b : 2 = 2 := by\n    rfl")
  ("theorem a : 1 = 1 := rfl\n  theorem b : 2 = 2 := by\n    rfl") ["b"]

#eval check "nothing at all" (three) (three) []

end Distill.Tests.KeptTranslations
