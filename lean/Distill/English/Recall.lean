import Distill.Core.Around
import Distill.Core.Situation
import Lean.Elab.Tactic

/-!
# What a search has found before

Lean carries out a proof again from the place of an edit, and a search for a proof is what takes long. Most of these searches have been made a moment ago,
with the same facts and the same goal. `recalling` gives back what came out then.

**It must not make a difference, except in time.** So a question is the same only if everything is the same that a search can look at: the goal, every fact and object
with its name, the options, and what the document defines above. What came out can also be that there is nothing. A proof is kept without anything of
the state in which it was found, and Lean checks it like any other. The time that the search took counts for the limits as if it had been made again.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

/-- The places of the proofs that nothing below them can look into: those of plain theorems that are all in English. A step in Lean can do anything, such as define
something that goes on to exist. Lean adds the places as it reads them, since what a line looks like does not say where a proof ends. -/
private initialize proofsAbove : EnvExtension (Array (String.Pos.Raw × String.Pos.Raw)) ← registerEnvExtension (pure #[])

/-- Whether nobody but Distill carries out a step of this proof. -/
private partial def isAllEnglish (proof : Syntax) : Bool :=
  let isLean (s : Syntax) := s.isOfKind ``Lean.Parser.Term.byTactic || s.isOfKind ``Lean.Parser.Term.letrec || (`Lean.Parser.Tactic).isPrefixOf s.getKind
  match proof with
  | .node _ kind args =>
    if kind == nullKind || kind == ``Lean.Parser.Tactic.tacticSeq || kind == ``Lean.Parser.Tactic.tacticSeq1Indented then args.all isAllEnglish
    else if kind == `Distill.English.dtSentence then (proof[0].find? isLean).isNone && (args.extract 1 args.size).all isAllEnglish
    else [`Distill.English.dtRemark, `Distill.English.dtUnparseableLine, `Distill.English.dtEndOfProofCheck].contains kind
  | .ident .. => false
  | _ => true

def addProof (proof : Syntax) : CoreM Unit := do
  unless isAllEnglish proof do return
  let some range := proof.getRange? | return
  modifyEnv (proofsAbove.modifyState · (·.push (range.start, range.stop)))

/-- A number for what a document defines above `pos`: its text up to there, without these proofs. -/
def aboveKey (env : Environment) (fileName text : String) (pos : String.Pos.Raw) : Nat := Id.run do
  let mut key := hash fileName
  let mut last : String.Pos.Raw := 0
  for (start, stop) in proofsAbove.getState env do
    key := mixHash key (hash (String.Pos.Raw.extract text last start))
    last := stop
  return (mixHash key (hash (String.Pos.Raw.extract text last pos))).toNat + 1

/-- Everything that a search can look at -/
private structure Question where
  /-- Which search it is, and what it was told -/
  what : String
  options : String
  situation : Situation
  others : Array Expr
  /-- What is named where the search was asked for. The goal can know less, and a name for something new must not hide any of it. -/
  named : Array Name
  /-- Lean gives up below a certain depth. -/
  depth : Nat

private def Question.hash (q : Question) : UInt64 :=
  mixHash (Hashable.hash q.what) (mixHash (Hashable.hash q.options) q.situation.hash)

private def Question.same (a b : Question) : Bool :=
  a.what == b.what && a.options == b.options && a.named == b.named && a.depth == b.depth && a.situation.same b.situation &&
    a.others.size == b.others.size && (a.others.zip b.others).all fun (x, y) => x.equal y

/-- How many numbers and names Lean has given so far. What comes after a search has the same ones whether it was made again or not. -/
private structure Given where
  ids : Nat
  scopes : Nat
  parts : Nat

private def given : CoreM Given := do
  let s ← get
  return { ids := s.ngen.idx, scopes := s.nextMacroScope, parts := s.auxDeclNGen.idx }

private structure Answer where
  question : Question
  /-- The proof, where a variable is its place in the list, and what the search says about it -/
  found? : Option (Expr × Array TheoremVal × Dynamic)
  heartbeats : Nat
  given : Given
  /-- It has refused a proof that would prove anything: see `refusals`. -/
  refused : Bool

/-- The second map is from longer ago, and what nobody asks for goes away with it. -/
private initialize answers : IO.Ref (Std.HashMap UInt64 Answer × Std.HashMap UInt64 Answer) ← IO.mkRef ({}, {})

private def remember (answer : Answer) : BaseIO Unit := answers.modify fun (new, old) =>
  let (new, old) := if new.size ≥ 1000 then ({}, new) else (new, old)
  (new.insert answer.question.hash answer, old)

private def recalled? (question : Question) : BaseIO (Option Answer) := do
  let (new, old) ← answers.get
  let key := question.hash
  if let some answer := new[key]? then if answer.question.same question then return some answer
  let some answer := old[key]? | return none
  unless answer.question.same question do return none
  -- What is asked for again stays.
  remember answer
  return some answer

/-- `none` if it cannot be asked twice: something is still open, or nobody knows what is above. -/
private def question? (what : String) (others : Array Expr) (g : MVarId) : MetaM (Option (Question × Array Expr)) := do
  let options ← getOptions
  if distill.above.get options == 0 then return none
  let named := (← getLCtx).decls.toArray.filterMap (·.map nameIn)
  let some (situation, xs) ← Situation.of? g | return none
  let others ← others.mapM fun e => return (← instantiateMVars e).abstract xs
  if others.any fun e => e.hasMVar || e.hasFVar then return none
  let around ← getAround
  -- What else is told about the place of a sentence is for reading its formulas.
  let options := toString (distill.around.set options false)
  return some ({ what := s!"{what} {around.isOnPaper} {around.isInProof}", options, situation, others, named, depth := (← readThe Core.Context).currRecDepth }, xs)

/-- The theorems that Lean has added for parts of `pf`, each after those that it uses. They are named after the declaration, in the order in which they were
made, and the next time the same name can be something else. `none` if something else is left that was not there before. -/
private partial def partsOf? (before : Environment) (pf : Expr) : CoreM (Option (Array TheoremVal)) := do
  let env ← getEnv
  let isLasting (c : Name) : Bool := env.isImportedConst c || (before.contains c && !c.isInternalDetail)
  let rec visit (e : Expr) (found : Array TheoremVal) : Option (Array TheoremVal) := Id.run do
    let mut found := found
    for c in e.getUsedConstants do
      if isLasting c || found.any (·.name == c) then continue
      let some (.thmInfo part) := env.find? c | return none
      let some inner := (visit part.type found).bind (visit part.value) | return none
      found := inner.push part
    return some found
  return visit pf #[]

/-- `pf` with these theorems added again. Lean gives the same name to the same theorem. What a step says on the page depends on where its proof has such a part. -/
private def withParts (parts : Array TheoremVal) (pf : Expr) : MetaM Expr := do
  let mut names : NameMap Name := {}
  for part in parts do
    let renamed (names : NameMap Name) (e : Expr) : Expr := e.replace fun
      | .const c us => (names.find? c).map (.const · us)
      | _ => none
    let isSimp := part.name.components.any fun c => c.toString.startsWith "_simp"
    let name ← mkAuxLemma part.levelParams (renamed names part.type) (renamed names part.value) (kind? := if isSimp then some `_simp else none) (inferRfl := isSimp)
    names := names.insert part.name name
  return pf.replace fun
    | .const c us => (names.find? c).map (.const · us)
    | _ => none

/-- What `search` finds for `g`. If it finds nothing, everything is as it was. It has to look at nothing but the goal, its facts, `others` and what `what` says.
`refusals` counts proofs that it has refused. -/
def recalling {α : Type} [TypeName α] (what : String) (others : Array Expr) (refusals : IO.Ref Nat) (g : MVarId) (search : TacticM (Option α)) : TacticM (Option α) := do
  let search : TacticM (Option α) := do
    let start ← saveState
    let found? ← search
    if found?.isNone then restoreState start
    return found?
  let some (question, xs) ← question? what others g | search
  if let some answer ← recalled? question then
    let before ← getThe Core.State
    -- What comes after the search has the same numbers as if it had been made again.
    let finish : TacticM Unit := do
      IO.addHeartbeats answer.heartbeats
      modifyThe Core.State fun s => { s with
        ngen.idx := before.ngen.idx + answer.given.ids, nextMacroScope := before.nextMacroScope + answer.given.scopes, auxDeclNGen.idx := before.auxDeclNGen.idx + answer.given.parts }
      if answer.refused then refusals.modify (· + 1)
    let some (pf, parts, said) := answer.found? | finish; return none
    if let some said := said.get? α then
      g.assign (← withParts parts (pf.instantiateRev xs))
      finish
      return some said
  let (before, start, refusedBefore, givenBefore) := (← getEnv, ← IO.getNumHeartbeats, ← refusals.get, ← given)
  let found? ← search
  -- Lean stops a search when the text has changed, and that says nothing about the question.
  if ← IO.checkCanceled then return found?
  if let some stop := (← readThe Core.Context).cancelTk? then if ← stop.isSet then return found?
  let givenNow ← given
  let given := { ids := givenNow.ids - givenBefore.ids, scopes := givenNow.scopes - givenBefore.scopes, parts := givenNow.parts - givenBefore.parts }
  let answer := { question, given, found? := none, heartbeats := (← IO.getNumHeartbeats) - start, refused := (← refusals.get) != refusedBefore : Answer }
  match found? with
  | none => remember answer
  | some said =>
    let pf := (← instantiateMVars (.mvar g)).abstract xs
    unless pf.hasMVar || pf.hasFVar || pf.hasSorry do
      if let some parts ← partsOf? before pf then remember { answer with found? := some (pf, parts, Dynamic.mk said) }
  return found?

end Distill.English
