import Distill
import Distill.Library.Sets

/-!
# Which translations are kept after an edit

Each test edits a document and undoes the edit. Lean checks the versions one after the other and
reuses its own results, as in the editor. After every edit, the document has to be the same as if it
had been translated from nothing, and only the expected declarations may be translated again.
-/

namespace Distill.Tests.KeptTranslations

open Lean Elab Command Distill Distill.Core

/-- A version of a document, as Lean and Distill remember it. -/
structure Version where
  lean : Lean.Elab.IncrementalState
  document : TranslatedDocument

private def advance (env : Environment) (source : String) (old? : Option Version := none) :
    IO Version := do
  let input := Parser.mkInputContext source "edited.lean"
  let state := { Command.mkState env {} {} with infoState := { enabled := true } }
  let lean ← IO.processCommandsIncrementally input {} state (old?.map (·.lean))
  let commands := CheckedCommand.allFrom input.fileMap lean.initialSnap
  let base : TranslatedDocument := (old?.map (·.document)).getD {}
  return { lean, document := ← base.update commands }

/-- The declarations that were translated for this version. -/
private def translated (version : Version) : List String :=
  (version.document.commands.filter (·.isNew)).toList.flatMap fun c =>
    (c.translation.declarations.map (·.declName)).toList

private def opening : String := "open Distill Distill.Set Distill.English\n"

/-- Go from `before` to `after`, where `forth` are translated again, and back, where `back` are. -/
private def check (label before after : String) (forth : List String)
    (back : List String := forth) : CommandElabM Unit := do
  let env ← getEnv
  let mut version ← advance env (opening ++ before)
  for (source, expected, direction) in [(after, forth, "edit"), (before, back, "undo")] do
    version ← advance env (opening ++ source) version
    let found := translated version
    unless found == expected do
      throwError "{label} ({direction}): translated {found}, expected {expected}"
    let fresh ← advance env (opening ++ source)
    let stale := (toJson version.document.inspection).pretty
    let right := (toJson fresh.document.inspection).pretty
    unless stale == right do
      let differs := (stale.splitOn "\n").zip (right.splitOn "\n") |>.find? fun (a, b) => a != b
      throwError "{label} ({direction}): the document is not the same as when it is translated from \
        nothing. First difference: {differs}"

/-- Three theorems. `middle` uses `first`, and `last` does not. `above` comes first. -/
private def three (above : String := "") (first : String := "theorem first (a b : Nat) (h : a = b) : b = a := by\n  exact h.symm")
    (between : String := "") (below : String := "") : String := s!"{above}
{first}
{between}
theorem middle (c d : Nat) (h : c = d) : d = c := by
  have k : d = c := first c d h
  exact k

theorem last (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  exact ⟨hp, hq⟩
{below}"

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

/-! ## Edits that everything below can depend on -/

private def everything := ["first", "middle", "last"]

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
