import Distill.Core.Registry
import Distill.Core.Document
import Distill.Core.Invariants
import Distill.English
import Distill.Informalize
import Distill.Translate

/-!
# Distill without any mathematics

What a library needs to give its own mathematics English names, sentences and explanations.
`Distill` adds the library that the levels use. A document about Mathlib imports this and the names
for Mathlib instead, because `Distill.Set` and Mathlib's `Set` are different types.
-/
