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

/-- `[x, …] e`: `e`, in which something is said about each of these letters. A letter that is not in it was written for nothing, or something else
was meant: `k` in `{5 | k ∈ ℤ}`, and `x` in `{x ∈ ℤ | xy = 1}`. -/
syntax (name := aboutTerm) "distill_about% " term : term

open Elab Term in
@[term_elab aboutTerm] def elabAboutTerm : TermElab := fun stx type? => do
  let e ← elabTerm stx[1] type?
  for x in stx[0].getArgs do
    if x.getId.toString.startsWith "_" then continue
    let some d := (← getLCtx).findFromUserName? x.getId | continue
    let isAbout : TermElabM Bool := return (← instantiateMVars e).containsFVar d.fvarId
    if ← isAbout then continue
    synthesizeSyntheticMVarsNoPostponing
    unless ← isAbout do throwErrorAt x "nothing is said about '{x.getId}' in this set"
  return e

private def about (letters : Array Syntax) (said : Syntax) : Term := ⟨mkNode ``aboutTerm #[mkNullNode letters, said]⟩

/-- Each letter stands for one thing. -/
private def checkLetters (letters : Array Syntax) : MacroM Unit := do
  for x in letters, i in [0:letters.size] do
    if (letters.extract 0 i).any (·.getId == x.getId) then
      Macro.throwErrorAt x s!"'{x.getId}' is introduced twice here. Say '{x.getId} ∈ A and {x.getId} ∈ B' for an element of both"

/-- What makes a set of Mathlib from what its elements have in common, if "set" in this file means those. Then braces are its sets, too. -/
private def makerOfMathlib? : Elab.Term.TermElabM (Option Ident) := do
  let found ← resolveGlobalName `Set
  if !found.any (·.1 == `Set) || found.any (·.1 == ``Distill.Set) then return none
  let env ← getEnv
  let isOfMathlib (c : Name) := (env.getModuleIdxFor? c).any fun i => env.header.moduleNames[i.toNat]!.getRoot == `Mathlib
  return [`Set.ofPred, `setOf].find? (fun c => env.contains c && isOfMathlib c) |>.map mkCIdent

open Elab Term in
/-- The set in the notation of `Library/Sets.lean`, or Mathlib's. What it says is the last but one part. -/
private def asFormula (kind : SyntaxNodeKind) : TermElab := fun stx type? => do
  let i := stx.getNumArgs - 2
  let said := about #[stx[1]] (mkNode ``englishTerm #[mkAtom "distill_english% ", stx[i]])
  let some maker ← makerOfMathlib? | elabTerm (mkNode kind (stx.getArgs.set! i said)) type?
  let (x, A) := ((⟨stx[1]⟩ : Ident), (⟨stx[3]⟩ : Term))
  if kind == ``setBuilder then return ← elabTerm (← `($maker fun $x:ident => $said)) type?
  let set ← elabTerm A none
  let isType := (← Meta.whnf (← Meta.inferType set)).isSort
  let A ← exprToSyntax set
  elabTerm (← if isType then `($maker fun $x:ident : $A => $said) else `($maker fun $x:ident => $x ∈ $A ∧ $said)) type?

@[term_elab setFromInWords] def elabSetFromInWords : Elab.Term.TermElab := asFormula ``setFrom
@[term_elab setFromColon] def elabSetFromColon : Elab.Term.TermElab := asFormula ``setFrom
@[term_elab setOfInWords] def elabSetOfInWords : Elab.Term.TermElab := asFormula ``setBuilderOf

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
  liftMacroM <| checkLetters (members.map (·.1.raw))
  let mentions (e : Syntax) (x : Name) : Bool := (e.find? fun s => s.isIdent && (s.getId == x || (Core.lettersOf s.getId.toString).any (·.contains x.toString))).isSome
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
  let says ← members.foldrM (init := ← `($y:ident = $(about (members.map (·.1.raw)) value))) fun (x, A, isType) says =>
    if isType then `(∃ $x:ident : $A, $says) else `(∃ $x:ident, $x ∈ $A ∧ $says)
  elabTerm (← match ← makerOfMathlib? with
    | some maker => `($maker fun $y:ident => $says)
    | none => `(Set.mk fun $y:ident => $says)) type?

open Elab Term in
/-- `{x | x > 0}`, and `{a_n | n ∈ ℕ}` for a sequence `a`, where `a_n` is no letter but a value. -/
@[term_elab setInWords] def elabSetInWords : TermElab := fun stx type? => do
  if (← valueOfSequence? ⟨stx[1]⟩).isSome then
    let said := mainReading stx[3]
    let said := if said.isOfKind dpTerm then said[0] else said
    if let `($x:ident ∈ $A) := said then
      let member := mkNode ``setMember #[x, mkAtom " ∈ ", A]
      return ← elabTerm (mkNode ``setOfValues #[stx[0], stx[1], stx[2], mkNullNode #[member], stx[4]]) type?
  asFormula ``setBuilder stx type?

end Distill
