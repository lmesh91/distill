import Distill.English.PropElab
import Distill.Library.Sets

/-!
# Sets in words

`{n ∈ ℤ | n is even and 4 | n}`: what the elements have in common can be said as in any other sentence.
-/

namespace Distill

open Distill.English

scoped syntax (name := setFromInWords) (priority := high) "{" letterParser " ∈ " beforeBarParser " | " inBracesParser "}" : term
scoped syntax (name := setOfInWords) (priority := high) "{" letterParser " : " beforeBarParser " | " inBracesParser "}" : term
/-- `{n ∈ ℤ : n > 0}`, with a colon -/
scoped syntax (name := setFromColon) (priority := high) "{" letterParser " ∈ " beforeBarParser " : " inBracesParser "}" : term
scoped syntax (name := setInWords) (priority := high) "{" letterParser " | " inBracesParser "}" : term

/-- `{row ∈ A | …}`: a name of several letters could be a product. -/
scoped syntax (name := setOfAWord) (priority := 1500) "{" inSentenceParser ident (" ∈ " <|> " : ") beforeBarParser (" | " <|> " : ") inBracesParser "}" : term
scoped syntax (name := setOfAWordAlone) (priority := 1500) "{" inSentenceParser ident " | " inBracesParser "}" : term

open Lean

/-- Whether `e` is about `x`, also in a product such as `nx`. -/
private partial def mentions (e : Syntax) (x : Name) : Bool := match e with
  | .ident _ _ y _ => y == x || (x.toString.length == 1 && y.toString.contains x.toString.front)
  | _ => e.getArgs.any (mentions · x)

/-- What every set has to say of the letters that it introduces: each of them stands for one thing, and something is said about it. -/
private def checkLetters (letters : Array Syntax) (said : Syntax) (about : String) : MacroM Unit := do
  for x in letters, i in [0:letters.size] do
    if (letters.extract 0 i).any (·.getId == x.getId) then
      Macro.throwErrorAt x s!"'{x.getId}' is introduced twice here. Say '{x.getId} ∈ A and {x.getId} ∈ B' for an element of both"
    unless x.getId.toString.startsWith "_" || mentions said x.getId do Macro.throwErrorAt x s!"{about} is the same for every '{x.getId}'"

/-- The set in the notation of `Library/Sets.lean`. What it says is `p`, the last but one part. -/
private def asFormula (kind : SyntaxNodeKind) : Macro := fun stx => do
  let p := stx[stx.getNumArgs - 2]
  checkLetters #[stx[1]] p "what this set says"
  return mkNode kind (stx.getArgs.set! (stx.getNumArgs - 2) (mkNode ``englishTerm #[mkAtom "distill_english% ", p]))

@[macro setFromInWords] def expandSetFrom : Macro := asFormula ``setFrom
@[macro setFromColon] def expandSetFromColon : Macro := asFormula ``setFrom
@[macro setOfInWords] def expandSetOf : Macro := asFormula ``setBuilderOf
@[macro setInWords] def expandSet : Macro := asFormula ``setBuilder

private def isAWord : Macro := fun stx =>
  Macro.throwErrorAt stx[1] s!"'{stx[1].getId}' could be a product. Use one letter for the elements of a set"
@[macro setOfAWord] def expandSetOfAWord : Macro := isAWord
@[macro setOfAWordAlone] def expandSetOfAWordAlone : Macro := isAWord

/-- "a ∈ A" in `{a + b | a ∈ A, b ∈ B}` -/
syntax setMember := letterParser " ∈ " term
/-- `{2k | k ∈ ℤ}`: everything that the formula gives for some `k`. `{x | x ∈ A}` is no such set, and comes first. After
it comes the set of one element, which would be "`2k` divides `k ∈ ℤ`". -/
scoped syntax (name := setOfValues) (priority := 2000) "{" inSentenceParser beforeBarParser " | " sepBy1(setMember, ", ") "}" : term

open Elab Term in
@[term_elab setOfValues] def elabSetOfValues : TermElab := fun stx type? => do
  let value : Term := ⟨stx[1]⟩
  let members := stx[3].getSepArgs.map fun m => ((⟨m[0]⟩ : Ident), (⟨m[2]⟩ : Term))
  liftMacroM <| checkLetters (members.map (·.1.raw)) value "this"
  let lctx ← getLCtx
  let isFree (y : Name) := !lctx.usesUserName y && !mentions stx y
  let y := mkIdent (([`y, `z, `w, `u, `v].find? isFree).getD (← mkFreshUserName `y))
  if members.size > 1 then for (x, _) in members do
    if let some (_, A) := members.find? fun (_, A) => mentions A x.getId then
      throwErrorAt A "'{x}' stands for an element here, so nobody can tell which '{x}' this is"
  -- An `x` in the set that `x` is from is another one, as in `{x ∈ A | p}`.
  let members ← members.mapM fun (x, A) => do
    let set ← elabTerm A none
    let type ← Meta.whnf (← Meta.inferType set)
    if type.isProp then throwErrorAt A "only what '{x}' is an element of can be said here. For more, write '\{y | there is …}'"
    return (x, ← exprToSyntax set, type.isSort)
  let says ← members.foldrM (init := ← `($y:ident = $value)) fun (x, A, isType) says =>
    if isType then `(∃ $x:ident : $A, $says) else `(∃ $x:ident, $x ∈ $A ∧ $says)
  elabTerm (← `(Set.mk fun $y:ident => $says)) type?

end Distill
