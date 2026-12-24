import Tests.KeptTranslationsLib

namespace Distill.Tests.KeptTranslations

/-! ## Notation, names and options, which everything below can depend on -/

/-- A theorem that uses a definition with notation of its own. -/
private def withNotation (command : String) (below : String := "") : String :=
  s!"def join (a b : Nat) : Nat := a + b\n{command}\n\
    theorem use (a b : Nat) (h : join a b = 1) : join a b = 1 := by\n  exact h\n{below}"

#eval check "notation" (withNotation "infixl:65 \" ⋆ \" => join") (withNotation "infixl:65 \" ⊞ \" => join")
  ["join", "use"]

#eval check "notation below the definition" (withNotation "")
  (withNotation "" (below := "infixl:65 \" ⋆ \" => join")) ["join"]

#eval check "notation below, and a proof above, in one edit"
  (three ++ "\n" ++ withNotation "")
  (three (first := "theorem first (a b : Nat) (h : a = b) : b = a := by\n  exact Eq.symm h") ++ "\n" ++
    withNotation "" (below := "infixl:65 \" ⋆ \" => join"))
  ["first", "join"]

#eval check "an English name" (withNotation "attribute [distill_name union of] join")
  (withNotation "attribute [distill_name sum of] join") ["use"]

#eval check "a LaTeX template" (withNotation "attribute [distill_latex \"#1 \\\\cup #2\"] join")
  (withNotation "attribute [distill_latex \"#1 \\\\vee #2\"] join") ["use"]

#eval check "a symbol" (withNotation "") (withNotation "attribute [distill_notation \"⋈\"] join") ["use"]

#eval check "an attribute of a theorem"
  (three (first := "@[simp] theorem first (a b : Nat) (h : a = b) : b = a := by\n  exact h.symm"))
  (three (first := "@[simp] theorem first (a b : Nat) (h : a = b) : b = a := by\n  exact Eq.symm h"))
  everything

#eval check "a variable" ("variable (n : Nat)\ntheorem v : n = n := by\n  rfl")
  ("variable (m n : Nat)\ntheorem v : n = n := by\n  rfl") ["v"]

#eval check "what is open" ("namespace A\ntheorem v : 1 = 1 := by\n  rfl\nend A\ntheorem w : 1 = 1 := by\n  exact A.v")
  ("namespace A\ntheorem v : 1 = 1 := by\n  rfl\nend A\nopen A\ntheorem w : 1 = 1 := by\n  exact A.v") ["w"]

#eval check "an option" (three) (three (above := "set_option pp.funBinderTypes true")) everything

#eval check "a definition inside a theorem"
  (three (first := "theorem first (a b : Nat) (h : a = b) : b = a := go\nwhere go : b = a := h.symm"))
  (three (first := "theorem first (a b : Nat) (h : a = b) : b = a := go\nwhere go : b = a := Eq.symm h"))
  ("first" :: "first.go" :: ["middle", "last"])

/-- An English theorem with the title `title`. -/
private def titled (title : String) : String :=
  s!"distill theorem {title}\n  Let A and B be sets.\n  Then A ∩ B ⊆ B ∩ A.\nproof\n  \
    Let x ∈ A ∩ B.\n  Therefore, x ∈ B ∩ A (by the definition of intersection).\n" ++ three

#eval check "an English title" (titled "swapping") (titled "turning") ("turning" :: everything)
  ("swapping" :: everything)

-- The name stays the same, but `By swapping` means something below only with the title.
#eval check "a theorem gets an English title" (titled "swapping")
  ("theorem swapping (A B : Set α) : A ∩ B ⊆ B ∩ A := by\n  exact fun x h => ⟨h.2, h.1⟩\n" ++ three)
  ("swapping" :: everything)

#eval check "a protected theorem" ("namespace M\n" ++ three ++ "end M")
  ("namespace M\n" ++ three (first := "protected theorem first (a b : Nat) (h : a = b) : b = a := by\n  exact h.symm") ++ "end M")
  ["M.first", "M.middle", "M.last"]

end Distill.Tests.KeptTranslations
