import Tests.KeptTranslationsLib

namespace Distill.Tests.KeptTranslations

/-! ## Words and operations that commands below a definition give to it -/

private def withBelow (below : String) : String :=
  s!"def Twice (n : Nat) : Prop := ∃ k, n = k + k\n{three}\n{below}"

#eval check "an adjective below the definition" (withBelow "") (withBelow "distill adjective Twice \"twofold\"") ["Twice"]

#eval check "another adjective below the definition" (withBelow "distill adjective Twice \"double\"")
  (withBelow "distill adjective Twice \"twofold\"") ["Twice"]

private def withInstance (below : String) : String :=
  "structure Bag where\n  has : Nat → Prop\n\n@[distill_unfold Singleton.singleton]\ndef Bag.only (n : Nat) : Bag := ⟨fun m => m = n⟩\n" ++ three ++ "\n" ++ below

#eval check "an operation that the definition is for" (withInstance "") (withInstance "instance : Singleton Nat Bag := ⟨Bag.only⟩") ["Bag.only"]

/-! ## Commands that are one definition together -/

private def group (below : String) : String :=
  s!"def Small (n : Nat) : Prop := n < 3\ndistill adjective Small \"small\"\n{below}\n{three}"

#eval check "more words for the same" (group "") (group "distill adjective \"tiny\" (n : Nat) := Small n") ["Small", "«adjective tiny».1613696058", "first", "middle", "last"]
  (back := ["Small", "first", "middle", "last"])

end Distill.Tests.KeptTranslations
