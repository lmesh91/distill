import Distill.English.PropElab
import Distill.Library.Sets

/-!
# Sets in words

`{n ∈ ℤ | n is even and 4 | n}`: what the elements have in common can be said as in any other sentence.
-/

namespace Distill

open Distill.English

scoped syntax (name := setFromInWords) (priority := high) "{" ident " ∈ " beforeBarParser " | " inBracesParser "}" : term
scoped syntax (name := setOfInWords) (priority := high) "{" ident " : " beforeBarParser " | " inBracesParser "}" : term
/-- `{n ∈ ℤ : n > 0}`, with a colon -/
scoped syntax (name := setFromColon) (priority := high) "{" ident " ∈ " beforeBarParser " : " inBracesParser "}" : term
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

/-- "a ∈ A" in `{a + b | a ∈ A, b ∈ B}` -/
syntax setMember := ident " ∈ " term
/-- `{2k | k ∈ ℤ}`: everything that the formula gives for some `k`. `{x | x ∈ A}` is no such set, and comes first. After
it comes the set of one element, which would be "`2k` divides `k ∈ ℤ`". -/
scoped syntax (name := setOfValues) (priority := 2000) "{" inSentenceParser beforeBarParser " | " sepBy1(setMember, ", ") "}" : term

open Lean Elab Term in
@[term_elab setOfValues] def elabSetOfValues : TermElab := fun stx type? => do
  let value : Term := ⟨stx[1]⟩
  let members := stx[3].getSepArgs.map fun m => ((⟨m[0]⟩ : Ident), (⟨m[2]⟩ : Term))
  let mentions (e : Syntax) (x : Name) := (e.find? fun s => s.isIdent && s.getId == x).isSome
  for (x, _) in members do
    unless mentions value x.getId do throwErrorAt x "'{value.raw.reprint.getD "" |>.trimAscii}' is the same for every {x}"
  let lctx ← getLCtx
  let isFree (y : Name) := !lctx.usesUserName y && !mentions stx y
  let y := mkIdent (([`y, `z, `w, `u, `v].find? isFree).getD (← mkFreshUserName `y))
  if members.size > 1 then for (x, _) in members do
    if let some (_, A) := members.find? fun (_, A) => mentions A x.getId then
      throwErrorAt A "'{x}' stands for an element here, so nobody can tell which '{x}' this is"
  -- An `x` in the set that `x` is from is another one, as in `{x ∈ A | p}`.
  let members ← members.mapM fun (x, A) => do
    let set ← elabTerm A none
    return (x, ← exprToSyntax set, (← Meta.whnf (← Meta.inferType set)).isSort)
  let says ← members.foldrM (init := ← `($y:ident = $value)) fun (x, A, isType) says =>
    if isType then `(∃ $x:ident : $A, $says) else `(∃ $x:ident, $x ∈ $A ∧ $says)
  elabTerm (← `(Set.mk fun $y:ident => $says)) type?

end Distill
