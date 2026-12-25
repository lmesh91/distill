import Distill.English.TextbookGrammar
import Distill.English.Wording

/-!
# Nothing that the author wrote is left out

A statement goes from sentences to binders and a claim, and Lean reads those. A part of a sentence that gets lost on the
way changes what the theorem says, and nothing that comes later can see it: the kernel checks another theorem, and the
Lean that is written for it agrees. So this compares the two ends. Lean records every variable, constant and literal that
it has read, with its place in the text, and Distill records every word that it has found a meaning for. Whatever is written in a statement and has no such record was not used, and that is
an error. In a proof, the kernel only checks that the theorem is true, so there the same holds for every sentence. This does not depend on how the sentences are read, so it also finds the mistakes of a new kind of sentence.
-/

namespace Distill.English

open Lean Elab Command Distill.Core

/-- Names and literals, with their places, in every reading of `stx`. -/
private partial def leavesOf (stx : Syntax) : Array (Syntax.Range × Syntax) :=
  match stx with
  | .ident .. => leaf stx
  | .node _ kind args =>
    if kind == choiceKind then
      -- What only one reading has can be a word in the other one.
      match args.toList.map leavesOf with
      | [] => #[]
      | first :: rest => first.filter fun (r, _) => rest.all (·.any (·.1 == r))
    -- What a reason is called is looked up, and a reason that is not found is an error. Nor does Lean read the number of a case.
    else if [``dpwWord, ``dcCaseNumber, ``ddPart, ``Slot.number, ``Slot.count, ``Slot.property].contains kind then #[]
    -- The words of a concept, and words that no concept has. Where they are used, there is a record of what they mean.
    else if [dcNoun, dcAdjective, dcVerb, dcOperation, dcUnknown].contains kind then
      args.flatMap fun arg => if arg.isAtom then leaf arg else leavesOf arg
    else if [numLitKind, strLitKind, scientificLitKind, charLitKind].contains kind then leaf stx
    else args.flatMap leavesOf
  | _ => #[]
where
  -- Lean leaves marks in a term that have no text.
  leaf (stx : Syntax) := if stx.getId.isAnonymous && stx.isIdent then #[] else ((stx.getRange? (canonicalOnly := true)).map (·, stx)).toArray

/-- The parts of a declaration in English that say what it is about: not its title, its proof, or a notation. -/
def statementOf (stx : Syntax) : Array Syntax :=
  let decl := if stx.isOfKind ``distillModified then stx[stx.getNumArgs - 1] else stx
  match decl.getKind with
  | ``distillTheoremCmd | ``distillLemmaCmd => #[decl[3]]
  | ``distillExampleCmd => #[decl[2]]
  | ``distillDefCmd => #[decl[3], decl[4], decl[6], decl[8]]
  | ``distillWordsCmd => #[decl[2], decl[3]]
  -- What these have in Lean is copied as it is.
  | ``distillStructureCmd | ``distillInductiveCmd => #[decl[4]]
  | ``distillInstanceCmd => #[decl[3], decl[6], decl[8]]
  | ``distillTextbook => #[decl[3], decl[4]]
  -- It teaches Distill a wording and states nothing.
  | ``wordingCmd => #[]
  -- Any other command of Distill has to say here what it is about, or all of it counts.
  | kind => if (`Distill.English).isPrefixOf kind then #[decl] else #[]

/-- The sentences of the proofs in a command. The steps that are under a sentence are sentences of their own. -/
partial def proofSentencesOf (stx : Syntax) : Array Syntax :=
  let here := if stx.isOfKind ``dtSentence then #[stx[0]] else #[]
  here ++ stx.getArgs.flatMap proofSentencesOf

/-- What is written in the statement of a command or in its proof and what Lean has not read. -/
def leftOut (stx : Syntax) (trees : Array InfoTree) : Array Syntax := Id.run do
  let leaves := (statementOf stx ++ proofSentencesOf stx).flatMap leavesOf
  if leaves.isEmpty then return #[]
  let read := trees.foldl (init := ({} : Std.HashSet (Nat × Nat))) fun found tree =>
    tree.foldInfo (init := found) fun _ info found =>
      match info.stx.getRange? (canonicalOnly := true) with
      | some r => found.insert (r.start.byteIdx, r.stop.byteIdx)
      | none => found
  return (leaves.filter fun (r, _) => !read.contains (r.start.byteIdx, r.stop.byteIdx)).map (·.2)

/-- Tells the author. -/
def leftOutLinter : Linter where
  name := `distill.leftOut
  run := fun stx => do
    let state ← get
    -- With an error, Lean has not read everything, and the author knows it.
    if state.messages.hasErrors then return
    if let some part := (leftOut stx state.infoState.trees.toArray)[0]? then
      logErrorAt part m!"'{if part.isAtom then part.getAtomVal.trimAscii.toString else (part.reprint.getD "").trimAscii.toString}' is written here, and Distill has not used it. Say it in another way, or leave it out"

initialize addLinter leftOutLinter

end Distill.English
