import Distill.English.PropElab
import Distill.Library.Sets

/-!
# Sets in words

`{n ∈ ℤ | n is even and 4 | n}`: what the elements have in common can be said as in any other sentence.
-/

namespace Distill

open Distill.English

scoped syntax (name := setFromInWords) (priority := high) "{" ident " ∈ " term " | " inBracesParser "}" : term
scoped syntax (name := setOfInWords) (priority := high) "{" ident " : " term " | " inBracesParser "}" : term
/-- `{n ∈ ℤ : n > 0}`, with a colon -/
scoped syntax (name := setFromColon) (priority := high) "{" ident " ∈ " term " : " inBracesParser "}" : term
scoped syntax (name := setInWords) (priority := high) "{" ident " | " inBracesParser "}" : term

open Lean in
/-- The set in the notation of `Library/Sets.lean`. What it says is `p`, the last but one part. -/
private def asFormula (kind : SyntaxNodeKind) : Macro := fun stx =>
  let p := stx[stx.getNumArgs - 2]
  return mkNode kind (stx.getArgs.set! (stx.getNumArgs - 2) (mkNode ``englishTerm #[mkAtom "distill_english% ", p]))

@[macro setFromInWords] def expandSetFrom : Lean.Macro := asFormula ``setFrom
@[macro setFromColon] def expandSetFromColon : Lean.Macro := asFormula ``setFrom
@[macro setOfInWords] def expandSetOf : Lean.Macro := asFormula ``setBuilderOf
@[macro setInWords] def expandSet : Lean.Macro := asFormula ``setBuilder

end Distill
