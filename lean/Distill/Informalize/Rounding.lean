import Distill.Core.WholeNumbers
import Distill.English.Understood

/-!
# Sentences with arithmetic that rounds

A linter that looks at what Lean understood of each English sentence, wherever the sentence is. `Extract` asks the
same question, so that a document with such a sentence is not verified before its author has said what is meant.
-/

namespace Distill.Informalize

open Lean Elab Distill.Core

/-- The sentences in a command, without the Lean and the other sentences under them. -/
private partial def sentencesOf (stx : Syntax) : Array Syntax :=
  English.statementOf stx ++ inProof stx
where inProof (stx : Syntax) : Array Syntax :=
  if stx.isOfKind `Distill.English.dtSentence then
    #[stx[0]] ++ (stx.getArgs.extract 1 stx.getNumArgs).flatMap inProof
  else match stx with
    | .node _ kind args =>
      -- A statement: "Let …", "Suppose …", "Then …"
      if kind.getPrefix == `Distill.English && ((kind.getString!.startsWith "ds") || kind.getString!.startsWith "dcl") then #[stx]
      else (if kind == choiceKind then args.extract 0 1 else args).flatMap inProof
    | _ => #[]

/-- The formulas in English of a command that say something else than a reader would think, each with why. If the
author has written a type, it is what the author wants. -/
def roundedIn (tree : InfoTree) : Array (Syntax × Rounded) := Id.run do
  let commands := tree.collectNodesBottomUp fun _ info _ acc => match info with
    | .ofCommandInfo ci => ci.stx :: acc
    | _ => acc
  let ranges := (commands.toArray.flatMap sentencesOf).filterMap (·.getRange? (canonicalOnly := true))
  if ranges.isEmpty then return #[]
  let isIn (r : Syntax.Range) := ranges.any fun s => s.start ≤ r.start && r.stop ≤ s.stop
  let terms := tree.collectNodesBottomUp fun ctx info _ acc => match info with
    | .ofTermInfo ti => Id.run do
      let some range := ti.stx.getRange? (canonicalOnly := true) | return acc
      if !isIn range || (ti.stx.find? (·.isOfKind ``Parser.Term.typeAscription)).isSome then return acc
      return ((rounded? (instantiateMVarsCore ctx.mctx ti.expr).1).map fun r => (ti.stx, range, r)).toList ++ acc
    | _ => acc
  -- The smallest one is the calculation itself.
  let sorted := terms.toArray.qsort fun a b => (a.2.1.stop.byteIdx - a.2.1.start.byteIdx) < (b.2.1.stop.byteIdx - b.2.1.start.byteIdx)
  let mut found : Array (Syntax × Syntax.Range × Rounded) := #[]
  for (stx, range, r) in sorted do
    unless found.any fun (_, s, r') => r == r' && range.start ≤ s.start && s.stop ≤ range.stop do
      found := found.push (stx, range, r)
  return found.map fun (stx, _, r) => (stx, r)

/-- Why a command is not verified, although Lean accepts it: something in it may not say what Lean took it to say, or was not
used. The author has been told where. -/
def doubtIn? (tree : InfoTree) : Option String :=
  if let some (_, r) := (roundedIn tree)[0]? then some r.warning
  else
    let isWarned := tree.foldInfo (init := false) fun _ info found => found || match info with
      | .ofCustomInfo { value, .. } => (value.get? CitationWarning).isSome
      | _ => false
    if isWarned then some "there is a question about something that it says" else none

/-- Tells the author. -/
def roundingLinter : Linter where
  name := `distill.rounding
  run := fun _ => do
    for tree in (← get).infoState.trees do
      for (stx, r) in roundedIn tree do logWarningAt stx r.warning

initialize addLinter roundingLinter

end Distill.Informalize
