import Distill.English.PropElab
import Distill.Library.Sets

/-!
# Sets in words

`{n ∈ ℤ | n is even and 4 | n}`: what the elements have in common can be said as in any other sentence. What Lean can read by itself is a
formula.
-/

namespace Distill

open Distill.English

scoped syntax (name := setFromInWords) (priority := high) "{" ident " ∈ " term " | " inBracesParser "}" : term
scoped syntax (name := setOfInWords) (priority := high) "{" ident " : " term " | " inBracesParser "}" : term
scoped syntax (name := setInWords) (priority := high) "{" ident " | " inBracesParser "}" : term

open Lean in
private def inWords (p : Syntax) : Term := ⟨mkNode ``englishTerm #[mkAtom "distill_english% ", p]⟩

open Lean in
@[macro setFromInWords] def expandSetFrom : Macro := fun stx => do
  `({ $(⟨stx[1]⟩):ident ∈ $(⟨stx[3]⟩) | $(inWords stx[5]) })

open Lean in
@[macro setOfInWords] def expandSetOf : Macro := fun stx => do
  `({ $(⟨stx[1]⟩):ident : $(⟨stx[3]⟩) | $(inWords stx[5]) })

open Lean in
@[macro setInWords] def expandSet : Macro := fun stx => do
  `({ $(⟨stx[1]⟩):ident | $(inWords stx[3]) })

end Distill
