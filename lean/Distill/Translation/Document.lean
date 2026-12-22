import Lean.Server.Snapshots
import Lean.Server.Rpc.Basic
import Distill.Translation.Command

/-!
# Translating a document that is being edited

Lean checks a file command by command, and after an edit it keeps the results of the commands before
it. `TranslatedDocument.advance` does the same for translations: it goes through the commands that
Lean has finished, and translates only those that can read differently than before.

A command keeps its translation in two cases:

1. **Lean kept the command.** Its state is the same object in memory, so nothing about it changed.
   This is every command above an edit.
2. **Lean checked it again and found the same.** After an edit, Lean checks every command below it
   again. One of these reads the same if its text is the same and nothing that it can see changed.
   Only an edit inside a proof is known to change nothing for the commands below: they can use the
   theorem, but not look into its proof. The exception is which axioms the theorem depends on, `sorry`
   among them, so the declarations that use it are translated again when that changes. As a check,
   the types and values that Lean found have to be the same too.

In every other case the command is translated again.

A `TranslatedDocument` is an ordinary value. The editor's RPC session owns the last one that it was
sent, so it lives and dies with the connection, and each connection has its own. It refers to the
Lean state of one version of the document at most, so memory does not grow with the number of edits.
-/

open Lean Server Elab Meta Distill.Core Distill.Informalize

namespace Distill

/-- What later commands could see of a constant. -/
structure DeclaredConstant where
  name : Name
  isTheorem : Bool
  type : UInt64
  value : Option UInt64
  /-- The axioms it depends on, if it is a declaration of its own and they could be found. -/
  axioms? : Option (Array Name)
  deriving Inhabited

/-- A command with its translation, and what it takes to know whether the translation still holds. -/
structure TranslatedCommand where
  /-- Lean's state after the command. Lean keeps this object for as long as it keeps the command. -/
  state : Command.State
  source : String
  line : Nat
  column : Nat
  hasErrors : Bool
  translation : CommandTranslation
  /-- Two translations are the same if and only if (up to collisions) their fingerprints are. -/
  fingerprint : UInt64
  /-- Notation that this command gives to definitions of the file. -/
  notations : Array (Name × NotationEntry)
  /-- Notation that other commands gave to the definitions of this one. -/
  extraNotations : Array (Array NotationEntry)
  declared : Array DeclaredConstant
  /-- Constants of the file that the declarations use. `none` if that is not known. -/
  uses? : Option (Array Name)
  /-- The text up to the proof, if the command is a single theorem or example. -/
  statement? : Option String
  /-- Whether nothing changed above the command since it was translated that it could depend on. -/
  trusted : Bool := true

/-- A document as far as it is translated. -/
structure TranslatedDocument where
  version : Int := 0
  lineCount : Nat := 0
  /-- The first `current` commands are those of `version`. The others are from earlier versions, and
  are what is known about the text that Lean has not reached yet. -/
  commands : Array TranslatedCommand := #[]
  current : Nat := 0
  /-- Every command of `version` is translated. -/
  complete : Bool := false
  notations : Array NotationEntry := #[]
  /-- Explanations of imported definitions, which are the same throughout. -/
  constants : Std.HashMap (Name × Bool) AtomInfo := {}
  deriving Inhabited, TypeName

/-! ## What a command depends on -/

/-- `true` if `name` or something that it is a part of (`foo` for `foo._proof_1`) is in `names`. -/
private partial def coveredBy (names : NameSet) (name : Name) : Bool :=
  !name.isAnonymous && (names.contains name || coveredBy names name.getPrefix)

/-- The constants of this file that `declared` uses, directly or through its own auxiliary ones. -/
private def constantsUsed (env : Environment) (declared : Array Name) : Array Name := Id.run do
  let own := declared.foldl (·.insert ·) ({} : NameSet)
  let mut seen := own
  let mut todo := declared
  let mut used := #[]
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    let some info := env.find? name | continue
    let inValue := (info.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[]
    for c in info.type.getUsedConstants ++ inValue do
      if seen.contains c || (env.getModuleIdxFor? c).isSome then continue
      seen := seen.insert c
      if coveredBy own (privateToUserName c) || coveredBy own c then todo := todo.push c
      else used := used.push (privateToUserName c)
  return used

private def declaredConstants (env : Environment) (names : Array Name)
    (extracted : Array ExtractedDecl) : Array DeclaredConstant :=
  names.filterMap fun name => do
    let info ← env.find? name
    return {
      name
      isTheorem := info matches .thmInfo _
      type := info.type.hash
      value := (info.value? (allowOpaque := true)).map (·.hash)
      axioms? := (extracted.find? (·.declName == name)).bind (·.axioms?) }

/-- The text of `source` before the 0-based `line` and `column`. -/
private def textBefore (source : String) (line column : Nat) : String :=
  let lines := (source.splitOn "\n").take (line + 1)
  "\n".intercalate (lines.dropLast ++ [String.ofList ((lines.getLastD "").toList.take column)])

/-- See `TranslatedCommand.statement?`. A theorem proved by a term has no clear end of the
statement here, so it counts as changed as a whole. -/
private def statementOf? (source : String) (translation : CommandTranslation)
    (declared : Array DeclaredConstant) : Option String := do
  let #[decl] := translation.declarations | none
  guard (["theorem", "lemma", "example"].contains decl.role && !decl.isTermProof)
  guard (declared.size ≤ 1 && declared.all (·.isTheorem))
  let header ← decl.headerSpan?
  return textBefore source header.endLine header.endChar

/-- `new` differs from `old` only in the proof, so commands below cannot tell them apart except
by the axioms of the theorem. -/
private def onlyProofDiffers (old new : TranslatedCommand) : Bool :=
  new.statement?.isSome && new.statement? == old.statement? && new.column == old.column &&
  new.declared.map (fun d => (d.name, d.type)) == old.declared.map fun d => (d.name, d.type)

/-- Lean found the same constants for `old` as there are now in `env`. -/
private def sameConstants (old : TranslatedCommand) (env : Environment) : Bool :=
  old.declared.all fun d =>
    match env.find? d.name with
    | some info =>
      info.type.hash == d.type && (info.value? (allowOpaque := true)).map (·.hash) == d.value
    | none => false

/-! ## Going through the commands -/

private unsafe def sameObjectUnsafe {α : Type} (a b : α) : BaseIO Bool := return ptrEq a b

/-- `true` only if `a` and `b` are the same object in memory. -/
@[implemented_by sameObjectUnsafe]
private opaque sameObject {α : Type} (a b : α) : BaseIO Bool

/-- Whether everything about the command is known, so that looking at it does not wait. -/
private def isFinished (state : Command.State) : BaseIO Bool := do
  for (_, tree) in state.infoState.lazyAssignment.toList do
    unless ← IO.hasFinished tree do return false
  return true

/-- Whether Lean reported an error in a command. Errors in a proof are among its tasks, since Lean
checks proofs in parallel. -/
def commandHasErrors (state : Command.State) : Bool :=
  state.messages.hasErrors ||
  state.snapshotTasks.any fun task => task.get.getAll.any (·.diagnostics.msgLog.hasErrors)

/-- The work of one call of `advance`. Commands carry their index in the document that the call
started from, unless their translation is new. -/
private structure Progress where
  done : Array (TranslatedCommand × Option Nat) := #[]
  /-- What is left of the old commands, in reverse. -/
  rest : Array (TranslatedCommand × Nat)

namespace Progress

private def next? (p : Progress) : Option (TranslatedCommand × Nat) := p.rest.back?

/-- Something changed that every later command can see. -/
private def distrust (p : Progress) : Progress :=
  { p with rest := p.rest.map fun (c, i) => ({ c with trusted := false }, i) }

/-- The axioms of the theorems `changed` are different, which matters to what uses them. -/
private def distrustUsersOf (p : Progress) (changed : NameSet) : Progress := Id.run do
  if changed.isEmpty then return p
  let mut affected := changed
  let mut rest := p.rest
  -- Nearest first, since what depends on an affected command is affected too.
  for (c, origin) in p.rest.reverse, k in [0:rest.size] do
    if c.uses?.all (·.any (coveredBy affected)) then
      rest := rest.set! (rest.size - 1 - k) ({ c with trusted := false }, origin)
      affected := c.declared.foldl (·.insert ·.name) affected
  return { p with rest }

/-- Drop the old commands before the one with the text `source`, if there is one. -/
private def skipTo (p : Progress) (source : String) (column : Nat) : Option Progress := do
  let some last := p.rest.findRev? fun (c, _) => c.source == source && c.column == column | none
  let rest := p.rest.popWhile fun (_, i) => i != last.2
  return if rest.size == p.rest.size then p else { p with rest }.distrust

end Progress

private def fingerprintOf (t : CommandTranslation) : UInt64 := (toJson t).compress.hash

private def translate' (cache : RenderCache) (state : Command.State) (source : String)
    (line column : Nat) (hasErrors : Bool) (fileNotations : Array (Name × NotationEntry)) :
    IO TranslatedCommand := do
  let trees := state.infoState.substituteLazy.get.trees
  let some tree := trees[0]? |
    return { state, source, line, column, hasErrors, translation := {}, fingerprint := 0,
             notations := #[], extraNotations := #[], declared := #[], uses? := some #[],
             statement? := none }
  let { translation, extracted, notations } ←
    translateCommand cache tree hasErrors (notationsFor fileNotations) line
  let env := state.env
  let names := findCommandDeclNames tree env
  let declared := declaredConstants env names extracted
  let isExample := extracted.any fun d => !names.contains d.declName
  let translation := { translation with
    declarations := translation.declarations.map (·.brief)
    symbolAtoms := translation.symbolAtoms.map ({ · with sourceLine? := none }) }
  return {
    state, source, line, column, hasErrors, translation
    fingerprint := fingerprintOf translation
    notations
    extraNotations := extracted.map (notationsFor fileNotations ·.declName)
    declared
    uses? := if isExample then none else some (constantsUsed env names)
    statement? := statementOf? source translation declared }

/-- What the editor has to do to its copy of a document to get the next one. -/
inductive DocumentPart where
  /-- `count` commands of the old document, starting with number `start`, moved down by `shift`. -/
  | keep (start count : Nat) (shift : Int)
  /-- A new command, which starts at `line`. -/
  | add (line : Nat) (command : CommandTranslation)
  deriving Inhabited, FromJson, ToJson

private def partsOf (base : TranslatedDocument) (commands : Array (TranslatedCommand × Option Nat)) :
    Array DocumentPart := Id.run do
  let mut parts : Array DocumentPart := #[]
  for (c, origin?) in commands do
    match origin? with
    | none => parts := parts.push (.add c.line c.translation)
    | some i =>
      let shift : Int := (c.line : Int) - (base.commands[i]?.map (·.line)).getD 0
      match parts.back? with
      | some (.keep start count shift') =>
        if start + count == i && shift == shift' then
          parts := parts.pop.push (.keep start (count + 1) shift)
        else parts := parts.push (.keep i 1 shift)
      | _ => parts := parts.push (.keep i 1 shift)
  return parts

/-- Lean still has the command number `i` of `document`, and `snap` is it. -/
def TranslatedDocument.hasKept (document : TranslatedDocument) (i : Nat)
    (snap : Snapshots.Snapshot) : BaseIO Bool := do
  let some c := document.commands[i]? | return false
  sameObject c.state snap.cmdState

/-- Bring `base` up to date with `snaps`, the commands of `version` that Lean has finished so far.
`isAll` says that these are all of them. Stops early when `stop` says so, or when it would have to
wait for Lean while there is something new to show. -/
def TranslatedDocument.advance (base : TranslatedDocument) (version : Int) (text : FileMap)
    (snaps : Array Snapshots.Snapshot) (isAll : Bool) (stop : IO Bool := pure false) :
    IO (TranslatedDocument × Array DocumentPart) := do
  let cache ← RenderCache.new base.constants
  let lineCount := text.positions.size
  let shift : Int := (lineCount : Int) - base.lineCount
  let start := if version == base.version then base.current else 0
  let indexed := base.commands.mapIdx fun i c => (c, i)
  let mut p : Progress := {
    done := (indexed.take start).map fun (c, i) => (c, some i)
    rest := (indexed.drop start).reverse }
  let mut fileNotations := base.commands.flatMap (·.notations)
  let mut added := false
  let mut complete := isAll
  for snap in snaps.drop start do
    if let some (old, origin) := p.next? then
      if ← sameObject old.state snap.cmdState then
        p := { done := p.done.push ({ old with trusted := true }, some origin), rest := p.rest.pop }
        continue
    if (← stop) || (added && !(← isFinished snap.cmdState)) then
      complete := false
      break
    let startPos := snap.stx.getPos?.getD 0
    let endPos := snap.stx.getTailPos?.getD startPos
    let source := String.Pos.Raw.extract text.source startPos endPos
    let position := text.toPosition startPos
    let (line, column) := (position.line - 1, position.column)
    let hasErrors := commandHasErrors snap.cmdState
    let found? := p.skipTo source column
    p := found?.getD p
    if let (true, some (old, origin)) := (found?.isSome, p.next?) then
      if old.trusted && old.hasErrors == hasErrors && sameConstants old snap.env then
        p := { done := p.done.push ({ old with state := snap.cmdState, line }, some origin)
               rest := p.rest.pop }
        continue
    let new ← translate' cache snap.cmdState source line column hasErrors fileNotations
    added := true
    if let some (old, origin) := p.next? then
      let replaced := found?.isSome || onlyProofDiffers old new ||
        (!new.declared.isEmpty && new.declared.map (·.name) == old.declared.map (·.name))
      if onlyProofDiffers old new then
        let changed := (old.declared.zip new.declared).filter fun (a, b) =>
          a.axioms?.isNone || a.axioms? != b.axioms?
        p := p.distrustUsersOf (changed.foldl (·.insert ·.1.name) {})
      else p := p.distrust
      let same := replaced && new.fingerprint == old.fingerprint
      p := { done := p.done.push (new, if same then some origin else none)
             rest := if replaced then p.rest.pop else p.rest }
    else p := { p with done := p.done.push (new, none) }
    fileNotations := fileNotations ++ new.notations
  let current := p.done.size
  let mut done := p.done
  let mut notations := base.notations
  if complete then
    -- A symbol can be given to a definition by a later command, and can be taken away again.
    fileNotations := done.flatMap (·.1.notations)
    for (c, _) in done, i in [0:current] do
      if c.translation.declarations.isEmpty then continue
      let wanted := c.translation.declarations.map (notationsFor fileNotations ·.declName.toName)
      if wanted != c.extraNotations then
        done := done.set! i (← translate' cache c.state c.source c.line c.column c.hasErrors fileNotations, none)
  if complete || notations.isEmpty then
    if let some (last, _) := done.back? then
      notations := collectAllNotations last.state.env (fileNotations.map (·.2))
  let rest := if complete then #[] else
    p.rest.reverse.map fun (c, i) => ({ c with line := shiftLine shift c.line }, some i)
  let commands := done ++ rest
  let document := {
    version, lineCount, current, complete, notations
    commands := commands.map (·.1)
    constants := ← cache.constants.get }
  return (document, partsOf base commands)

end Distill
