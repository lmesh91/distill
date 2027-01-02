import Distill.English.Syntax
import Distill.Translation.Accounting
import Distill.Translation.Command

/-!
# Translating a document that is being edited

Lean checks a file command by command. After an edit it keeps the results of the commands above the
edit, and checks all the others again. `TranslatedDocument.update` goes through the new commands and
translates only those that can read differently than before.

A command keeps its translation when nothing changed that the translation depends on:

1. **The command.** Its text and its column are the same. Its line may be different, since a
   `CommandTranslation` counts lines from the first line of the command.
2. **What it can see of the commands above it.** For a command that Lean kept, this is certain: its
   state is the same object in memory. For the others, `Changes` says what is different above. Every
   change counts as visible to everything below, with one exception, which is the common one: a
   theorem without attributes whose name stayed the same (see `TheoremFacts`). That matters only to
   the commands that mention the theorem.
3. **What Lean made of it.** Whether there are errors, and the types and values it declares.
4. **Notation that other commands give to its definitions**, which can also stand below it.

A `TranslatedDocument` is an ordinary value. The editor's RPC session owns the last one that it was
sent, so it lives and dies with the connection, and there is no global state.
-/

open Lean Server Elab Meta Distill.Core Distill.Informalize

namespace Distill

/-! ## Commands -/

/-- A command as Lean has checked it. -/
structure CheckedCommand where
  /-- Lean's state after the command. Lean keeps this object for as long as it keeps the command. -/
  state : Command.State
  stx : Syntax
  source : String
  /-- The 0-based line and the column where it starts. -/
  line : Nat
  column : Nat
  /-- There is something before it that Lean could not read, and that belongs to no command. -/
  followsUnread : Bool := false

namespace CheckedCommand

/-- The command `stx` of the document `text`, with Lean's state after it. -/
def of (text : FileMap) (stx : Syntax) (state : Command.State) : CheckedCommand :=
  let start := stx.getPos?.getD 0
  let position := editorPosition text start
  { state, stx
    source := String.Pos.Raw.extract text.source start (stx.getTailPos?.getD start)
    line := position.line - 1
    column := position.column }

def tree? (c : CheckedCommand) : Option InfoTree :=
  c.state.infoState.substituteLazy.get.trees[0]?

/-- Lean goes on after something that it cannot read, and the message about it is not in the state of any command. So this
compares where commands start and end: all of the text has to be in one. `start?` is where the imports end, if they are not the
first command. -/
def withUnread (commands : Array CheckedCommand) (start? : Option String.Pos.Raw := none) : Array CheckedCommand :=
  commands.mapIdx fun i c =>
    let before? := if i == 0 then start? else commands[i - 1]?.bind (·.stx.getTrailingTailPos?)
    { c with followsUnread := match before?, c.stx.getPos? with
        | some stop, some start => start != stop
        | _, _ => false }

/-- Whether Lean reported an error in the command, or could not read all of it. Lean checks proofs in parallel, and an
error in one of them is in its task. -/
def hasErrors (c : CheckedCommand) : Bool :=
  c.followsUnread || c.stx.hasMissing ||
  c.state.messages.hasErrors ||
  c.state.snapshotTasks.any fun task => task.get.getAll.any (·.diagnostics.msgLog.hasErrors)

def isExample (c : CheckedCommand) : Bool :=
  c.stx.isOfKind ``Distill.English.distillExampleCmd ||
    (c.stx.isOfKind ``Parser.Command.declaration && c.stx[1].isOfKind ``Parser.Command.example)

/-- Nothing below the command can tell whether it is there. -/
def leavesNoTrace (c : CheckedCommand) : Bool :=
  c.isExample || c.stx.isOfKind ``Parser.Command.moduleDoc || Parser.isTerminalCommand c.stx

/-- Whether the command is a theorem and does nothing else that commands below it could see. An
attribute can do anything, and `where` and `let rec` declare more than the theorem. -/
def isPlainTheorem (c : CheckedCommand) : Bool :=
  let isTheorem := c.stx.isOfKind ``Distill.English.distillTheoremCmd ||
    c.stx.isOfKind ``Distill.English.distillLemmaCmd ||
    (c.stx.isOfKind ``Parser.Command.declaration && c.stx[1].isOfKind ``Parser.Command.theorem)
  isTheorem && (c.stx.find? fun s =>
    s.isOfKind ``Parser.Term.attributes || s.isOfKind ``Parser.Term.whereDecls ||
    s.isOfKind ``Parser.Term.letrec || s.isOfKind ``Parser.Tactic.letrec).isNone

end CheckedCommand

/-- A command with its translation, and what it takes to know whether the translation still holds. -/
structure TranslatedCommand extends CheckedCommand where
  hadErrors : Bool
  translation : CommandTranslation
  /-- The declarations that are translated, and the axioms that each depends on, if known. -/
  declared : Array (Name × Option (Array Name))
  /-- Notation that this command gives to definitions of the file. -/
  notations : Array (Name × NotationEntry)
  /-- Notation that the file gives to each of `declared`. -/
  extraNotations : Array (Array NotationEntry)
  /-- What each of `declared` is given by the commands below it: see `givenBelow` -/
  words : Array (Array String) := #[]
  /-- The commands right below it that can belong to it, and how far below they are: see `belongsTo` -/
  below : Array (String × Nat) := #[]
  /-- The constants that are used or named, with everything that they are a part of (`foo` for
  `foo._proof_1`). `none` if that is not known. -/
  mentions? : Option NameSet
  /-- The commands above it that can belong to its definition: see `Informalize/Groups.lean`. -/
  above : Array String := #[]
  /-- The Lean for some step is not confirmed yet: see `Informalize.shownLean?`. -/
  isDraft : Bool := false
  /-- It was translated for this version of the document, and not kept from an earlier one. -/
  isNew : Bool := true

/-- A document with the translation of every command. -/
structure TranslatedDocument where
  /-- Nobody reads this translation: it says what each theorem means, and whether it is proved. -/
  isOnlyChecked : Bool := false
  /-- The details of a step come when the reader opens it. -/
  isOnDemand : Bool := false
  /-- Lean got to the end of the document. -/
  isFinished : Bool := true
  /-- What is still to do takes time, and a reader need not wait for it: see `confirm`. Until then, there is no account of what is checked, so nothing is verified. -/
  isDraft : Bool := false
  commands : Array TranslatedCommand := #[]
  /-- What the commands ask Lean to accept. It does not depend on their translations. -/
  facts : DocumentFacts := {}
  accounting : Accounting := {}
  deriving Inhabited, TypeName

/-! ## What a translation mentions -/

private partial def withParts (names : NameSet) (name : Name) : NameSet :=
  if name.isAnonymous || names.contains name then names
  else withParts (names.insert name) name.getPrefix

private partial def atomsOf (text : RichText) : Array AtomInfo :=
  text.flatMap fun
    | .atom info children => #[info] ++ atomsOf children
    | _ => #[]

private partial def atomsOfStep (s : InteractiveStep) : Array AtomInfo :=
  atomsOf s.text ++ s.children.flatMap atomsOfStep

/-- The constants that the reader of `t` can see or point at, by name. -/
private def namesShown (t : CommandTranslation) : Array Name :=
  let atoms := t.symbolAtoms ++ t.declarations.flatMap fun d =>
    atomsOf (d.statement?.getD #[]) ++ d.steps.flatMap atomsOfStep
  (atoms.filterMap (·.leanName?) ++ t.semanticTokens.filterMap (·.leanName?)).map (·.toName)

/-- The constants of this file in the types and values of `declared`. -/
private def constantsUsed (env : Environment) (declared : Array Name) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut todo := declared
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    let some info := env.find? name | continue
    let inValue := (info.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[]
    for c in info.type.getUsedConstants ++ inValue do
      if seen.contains c || (env.getModuleIdxFor? c).isSome then continue
      seen := seen.insert c
      -- Part of a proof can be in a declaration of its own, like `foo._proof_1` for `foo`.
      if declared.any fun d => d != c && d.isPrefixOf (privateToUserName c) || d.isPrefixOf c then
        todo := todo.push c
  return seen.toArray.flatMap fun c => #[c, privateToUserName c]

/-! ## Changes above a command -/

private unsafe def sameObjectUnsafe {α : Type} (a b : α) : BaseIO Bool := return ptrEq a b

/-- `true` only if `a` and `b` are the same object in memory. -/
@[implemented_by sameObjectUnsafe]
private opaque sameObject {α : Type} (a b : α) : BaseIO Bool

/-- Everything about a plain theorem that commands below it could see. Its proof is not among it:
nothing can look into the proof of a theorem, except to find the axioms that it depends on, `sorry`
among them. -/
private structure TheoremFacts where
  name : Name
  levels : List Name
  type : Expr
  axioms : Array Name
  /-- `dsimp` uses the theorem. Lean decides this from the proof. -/
  isDefEq : Bool
  doc? : Option String
  isProtected : Bool
  /-- The theorem's name in English. -/
  phrase? : Option String
  /-- Whether the statement refers to a definition that Lean made for it, for a `match` say. -/
  hasOwnParts : Bool

private def TheoremFacts.of? (c : TranslatedCommand) : IO (Option TheoremFacts) := do
  unless c.isPlainTheorem do return none
  let #[(name, some axioms)] := c.declared | return none
  let env := c.state.env
  let some info := env.find? name | return none
  return some {
    name, axioms, levels := info.levelParams, type := info.type
    isDefEq := defeqAttr.hasTag env name || backwardDefeqAttr.hasTag env name
    doc? := ← findDocString? env name
    isProtected := Lean.isProtected env name
    phrase? := (findByDecl? env name).map (·.phrase)
    hasOwnParts := info.type.getUsedConstants.any name.isPrefixOf }

/-- What is different above a command, compared with when it was translated. -/
inductive Changes where
  /-- Only what is known about these theorems. -/
  | theorems (names : NameSet)
  | anything

namespace Changes

private def nothing : Changes := .theorems {}

private def isNone : Changes → Bool
  | .theorems names => names.isEmpty
  | .anything => false

/-- Whether `c` could see one of the changes. Its identifiers count too, since a command like
`attribute [simp] foo` passes a change of `foo` on without declaring anything. -/
private def areVisibleTo (changes : Changes) (c : TranslatedCommand) : Bool :=
  match changes, c.mentions? with
  | .anything, _ => true
  | .theorems names, some mentions =>
    let isNamed (s : Syntax) : Bool :=
      let id := s.getId.eraseMacroScopes.replacePrefix `_root_ .anonymous
      names.any id.isSuffixOf
    !names.isEmpty && (names.any mentions.contains || (c.stx.find? fun s => s.isIdent && isNamed s).isSome)
  | .theorems names, .none => !names.isEmpty

/-- What changes for the commands below when `new` takes the place of `old`. -/
private def replace (changes : Changes) (old new : TranslatedCommand) : IO Changes := do
  let .theorems names := changes | return .anything
  if old.leavesNoTrace && new.leavesNoTrace then return changes
  let some before ← TheoremFacts.of? old | return .anything
  let some after ← TheoremFacts.of? new | return .anything
  -- These decide what a name or a phrase in the text below stands for.
  if before.name != after.name || before.phrase? != after.phrase? ||
      before.isProtected != after.isProtected then return .anything
  -- `Expr.equal` also compares the names of bound variables, which the reader sees.
  if before.type.equal after.type && before.levels == after.levels &&
      before.axioms == after.axioms && before.isDefEq == after.isDefEq &&
      before.doc? == after.doc? && !after.hasOwnParts then return changes
  return .theorems (names.insert after.name)

end Changes

/-- Lean declared the same with `old` as it now did with `new`. -/
private def declaresTheSame (old : TranslatedCommand) (new : CheckedCommand) : Bool :=
  old.declared.all fun (name, _) =>
    match old.state.env.find? name, new.state.env.find? name with
    | some a, some b =>
      a.type == b.type && a.value? (allowOpaque := true) == b.value? (allowOpaque := true)
    -- An `example` leaves nothing to compare.
    | none, none => old.isExample
    | _, _ => false

/-! ## Translating -/

/-- The commands at the end of `done` that a class below them can have in its definition. -/
private def writtenAbove (done : Array TranslatedCommand) : Array String :=
  match groupAbove? (done.map (·.stx)) with
  | some n => (done.extract (done.size - n) done.size).map (·.source)
  | none => #[]

/-- What the end of a file gives to a definition: the words for it, and the instances that can make it an operation, such as `{a}` for `Set.Singleton a`. -/
private def givenBelow (atEnd? : Option Environment) (instances : Array String) (name : Name) : Array String :=
  atEnd?.elim #[] fun env => wordsGivenTo env name ++ if (getUnfoldAliases env name).isEmpty then #[] else instances

/-- Commands that say how something is written or what it is called -/
private def saysHow (stx : Syntax) : Bool :=
  [``conceptCmd, ``latexCmd, ``latexPatternCmd, ``Parser.Command.attribute, ``Parser.Command.notation, ``Parser.Command.mixfix].contains stx.getKind ||
    stx.isOfKind ``Parser.Command.declaration && stx[1].isOfKind ``Parser.Command.instance

private def isDefinition (stx : Syntax) : Bool :=
  stx.isOfKind ``Parser.Command.declaration && [``Parser.Command.definition, ``Parser.Command.abbrev].contains stx[1].getKind

/-- The commands right below `c` that say how something is written or what it is called, without a comment between them, which belongs to what comes after it -/
private def below (c : CheckedCommand) (following : Array CheckedCommand) : Array CheckedCommand := Id.run do
  let hasComment (stx : Syntax) := (stx.getTrailing?.map (·.toString)).any fun after => !after.all Char.isWhitespace
  if !(isDefinition c.stx || c.stx.isOfKind ``conceptCmd) || hasComment c.stx then return #[]
  let mut out := #[]
  for next in following do
    unless saysHow next.stx && !next.followsUnread && !next.hasErrors do return out
    out := out.push next
    if hasComment next.stx then return out
  return out

/-- The words that a command makes -/
private def conceptsMadeBy (c : CheckedCommand) : List Name := (c.tree?.map fun tree => tree.collectNodesBottomUp fun _ info _ found => match info with
  | .ofCustomInfo { value, .. } => ((value.get? ConceptMade).map (·.id)).toList ++ found
  | _ => found).getD []

/-- Whether `c` says how the definition `name` is written, or what it is called. `signs` are those that it has already, which `distill latex (A ⊊ B)` can mention. -/
private def belongsTo (name : Name) (signs : Array String) (c : CheckedCommand) : Bool := Id.run do
  let env := c.state.env
  let isName (n : Name) := notationIsFor n.eraseMacroScopes name
  let names := [name] ++ (getUnfoldAliases env name).toList
  for id in conceptsMadeBy c do
    let some concept := (getConcepts env).byId.get? id | continue
    return concept.decl? == some name || names.contains concept.value.getLambdaBody.getAppFn.constName
  let mentions := (c.stx.find? fun | .ident _ _ x _ => isName x | _ => false).isSome
  return mentions || c.stx.isOfKind ``latexPatternCmd && signs.any fun sign => (c.source.splitOn sign).length > 1

private def placesBelow (c : CheckedCommand) (following : Array CheckedCommand) : Array (String × Nat) :=
  (below c following).map fun next => (next.source, next.line - c.line)

/-- `whole` is about all commands from `first` to `last`. -/
private def asOne (first last : CheckedCommand) (below : Nat) (whole : InteractiveDecl) : GroupTranslation :=
  let lines := last.source.splitOn "\n"
  let stop (s : RpcSpan) : RpcSpan := { s with
    endLine := last.line - first.line + lines.length - 1, endChar := (if lines.length == 1 then last.column else 0) + lines.getLast!.length }
  { above := 0, below, hidden := .anonymous, whole := { whole with span := stop whole.span, headerSpan? := whole.headerSpan?.map stop } }

/-- The definition `d` with the commands below it that say how it is written and what it is called -/
private def oneConcept? (c : CheckedCommand) (d : ExtractedDecl) (said : InteractiveDecl) (before? : Option Environment) (following : Array CheckedCommand) :
    IO (Option GroupTranslation) := do
  let mut mine := #[]
  let mut signs := #[]
  for next in below c following do
    unless belongsTo d.declName signs next do break
    mine := mine.push next
    for (_, entry) in (next.tree?.map extractFileNotations).getD #[] do signs := signs.push entry.symbol
  let some last := mine.back? | return none
  let env := last.state.env
  let made := mine.toList.flatMap conceptsMadeBy
  -- What the definition itself has as an attribute comes first.
  let own := (conceptsFor env d.declName).filter fun concept => !made.contains concept.id
  let words := own.toArray ++ (made.filterMap (getConcepts env).byId.get?).toArray
  let some whole ← sayAsOne? d said before? env words (getUnfoldAliases env d.declName)[0]? | return none
  return some (asOne c last mine.size whole)

/-- Several words for the same right below each other: "We say that x is equal to y if x = y. We may also say that x equals y." -/
private def oneMeaning? (c : CheckedCommand) (following : Array CheckedCommand) : IO (Option GroupTranslation) := do
  let some tree := c.tree? | return none
  let wordsOf (c : CheckedCommand) := (conceptsMadeBy c).filterMap (getConcepts c.state.env).byId.get?
  let [first] := wordsOf c | return none
  let mut mine := #[]
  for next in below c following do
    unless next.stx.isOfKind ``conceptCmd && (wordsOf next).any (·.value == first.value) && (wordsOf next).all (·.sense == first.sense) do break
    mine := mine.push next
  let some last := mine.back? | return none
  let some whole ← wordsDeclaration? tree false last.state.env (mine.flatMap fun c => (wordsOf c).toArray) | return none
  return some (asOne c last mine.size whole)

private def translateChecked (cache : RenderCache) (c : CheckedCommand)
    (fileNotations : Array (Name × NotationEntry)) (done : Array TranslatedCommand) (first? atEnd? : Option Environment) (instances : Array String) (following : Array CheckedCommand) (isOnlyChecked isOnDemand isDraft : Bool) : IO TranslatedCommand := do
  let before? := done.back?.map (·.state.env) <|> first?
  let hadErrors := c.hasErrors
  let some tree := c.tree? |
    return { c with hadErrors, translation := {}, declared := #[], notations := #[]
                    extraNotations := #[], mentions? := none }
  let result ← translateCommand cache tree hadErrors (notationsFor fileNotations) c.line before?
    (done.map fun c => { stx := c.stx, names := c.declared.map (·.1) }) (fun n => if n == 0 then first? else done[n - 1]?.map (·.state.env)) isOnlyChecked isDraft
    (if isOnDemand then .onDemand else .ofAll) atEnd?
  let names := result.extracted.map (·.declName)
  let group? ← match result.extracted, result.translation.declarations with
    | #[d], #[said] => if isOnlyChecked || hadErrors then pure none else try oneConcept? c d said before? following catch _ => pure none
    | #[], #[_] => if isOnlyChecked || hadErrors || !c.stx.isOfKind ``conceptCmd then pure none else try oneMeaning? c following catch _ => pure none
    | _, _ => pure none
  let used := constantsUsed c.state.env names
  return { c with
    hadErrors, isDraft := result.isDraft
    translation := { result.translation with group? := result.translation.group? <|> group? }
    below := placesBelow c following
    declared := result.extracted.map fun d => (d.declName, d.axioms?)
    notations := result.notations
    above := writtenAbove done
    extraNotations := names.map (notationsFor fileNotations)
    words := names.map (givenBelow atEnd? instances)
    mentions? := if c.isExample then none
      else some <| (used ++ namesShown result.translation).foldl withParts {} }

/-- Translate `commands`, which are all the commands of a document, starting from the translation
`base` of an earlier version. `isFinished` says whether Lean got to the end of the document. `first?` is the environment before the first of the
`commands`, unless that is only the header of the file: a definition has to be compared with something, also if nothing is above it. With `isDraft`, it is what a
reader need not wait for, and `confirm` does the rest. -/
def TranslatedDocument.update (base : TranslatedDocument) (commands : Array CheckedCommand)
    (isFinished : Bool := true) (start? : Option String.Pos.Raw := none) (first? : Option Environment := none) (base? : Option Environment := first?)
    (isOnlyChecked := false) (isOnDemand := false) (isDraft := false) : IO TranslatedDocument := do
  let base := if base.isOnlyChecked == isOnlyChecked && base.isOnDemand == isOnDemand then base else {}
  let commands := CheckedCommand.withUnread commands start?
  let cache ← RenderCache.new
  let mut unchanged := 0
  while h : unchanged < base.commands.size ∧ unchanged < commands.size do
    unless ← sameObject base.commands[unchanged].state commands[unchanged].state do break
    unchanged := unchanged + 1
  let toCount := commands.map fun c => { state := c.state, stx := c.stx, line := c.line, hasErrors := c.hasErrors }
  let sameImports ← match base.commands[0]?, commands[0]? with
    | some old, some new => sameObject old.state.env.header new.state.env.header
    | _, _ => pure false
  let facts := if sameImports then base.facts else { base.facts with sound := {} }
  let (accounting, facts) ← if isDraft then pure ({}, { facts with commands := facts.commands.take unchanged }) else
    (·.account toCount.back? isFinished) <$> facts.update unchanged toCount base?
  let fileNotations := (base.commands.take unchanged).flatMap (·.notations) ++
    (commands.drop unchanged).flatMap fun c => (c.tree?.map extractFileNotations).getD #[]
  -- What an earlier version did not wait for
  let isDone (old : TranslatedCommand) : Bool := isDraft || !old.isDraft
  let atEnd? := commands.back?.map (·.state.env)
  let instances := commands.filterMap fun c => if c.stx[1].isOfKind ``Parser.Command.instance then c.stx.reprint else none
  let followingAt (i : Nat) := commands.extract (i + 1) (i + 40)
  -- What the commands below a definition say of it: see `Informalize.Below`.
  let sameNotations (old : TranslatedCommand) (c : CheckedCommand) (i : Nat) : Bool := placesBelow c (followingAt i) == old.below &&
    old.declared.map (notationsFor fileNotations ·.1) == old.extraNotations && old.declared.map (givenBelow atEnd? instances ·.1) == old.words
  let mut done := #[]
  for (old, c) in base.commands.zip commands |>.take unchanged do
    done := done.push <| ←
      -- What comes after the command is in its syntax, and can be new: `c` says where the next one has to begin.
      if sameNotations old c done.size && isDone old && old.hadErrors == c.hasErrors then pure { old with toCheckedCommand := c, isNew := false }
      else translateChecked cache c fileNotations done first? atEnd? instances (followingAt done.size) isOnlyChecked isOnDemand isDraft
  -- The old commands that have not been compared yet.
  let mut rest := (base.commands.drop unchanged).toList
  let mut changes := Changes.nothing
  -- With other imports, everything can be different.
  if let (some old, some new) := (rest.head?, commands[unchanged]?) then
    unless ← sameObject old.state.env.header new.state.env.header do changes := .anything
  for c in commands.drop unchanged do
    let sameText (old : TranslatedCommand) := old.source == c.source && old.column == c.column
    let isBelow := rest.any sameText
    if isBelow then
      -- The old commands before it are gone.
      let gone := rest.takeWhile (!sameText ·)
      rest := rest.drop gone.length
      unless gone.all (·.leavesNoTrace) do changes := .anything
      if let old :: below := rest then
        if isDone old && !changes.areVisibleTo old && old.hadErrors == c.hasErrors &&
            -- What an error says can depend on names that the command does not end up using.
            (changes.isNone || !old.hadErrors) && sameNotations old c done.size && old.above == writtenAbove done && declaresTheSame old c then
          done := done.push { old with toCheckedCommand := c, isNew := false }
          rest := below
          continue
    let new ← translateChecked cache c fileNotations done first? atEnd? instances (followingAt done.size) isOnlyChecked isOnDemand isDraft
    done := done.push new
    match rest with
    | old :: below =>
      let isEdited := !old.declared.isEmpty && old.declared.map (·.1) == new.declared.map (·.1)
      if isBelow || isEdited then
        rest := below
        -- The same command below no change does the same.
        unless isBelow && changes.isNone do changes ← changes.replace old new
      else unless new.leavesNoTrace do changes := .anything
    | [] => pure ()
  return { isOnlyChecked, isOnDemand, isFinished, isDraft, commands := done, facts, accounting }

/-- What a draft did not wait for: Lean confirms the text that is shown for each step, and the kernel checks everything once more, unless it has done so. -/
def TranslatedDocument.confirm (draft : TranslatedDocument) (first? : Option Environment := none) (base? : Option Environment := first?) : IO TranslatedDocument :=
  draft.update (draft.commands.map (·.toCheckedCommand)) draft.isFinished none first? base? draft.isOnlyChecked draft.isOnDemand

/-- The verdict on a draft: the kernel checks everything once more. What there is to read stays a draft, and `confirm` does the rest, which changes nothing in the verdict:
"verified" says that the theorem and every step of it are proved, and not that every step can be written as Lean. -/
def TranslatedDocument.judge (draft : TranslatedDocument) (base? : Option Environment := none) : IO TranslatedDocument := do
  let toCount := draft.commands.map fun c => { state := c.state, stx := c.stx, line := c.line, hasErrors := c.hasErrors }
  let facts ← draft.facts.update draft.facts.commands.size toCount base?
  let (accounting, facts) := facts.account toCount.back? draft.isFinished
  return { draft with isDraft := false, facts, accounting }

/-! ## The whole document -/

/-- Put the translations of a document's commands together. Each comes with its first line. `env` is
the environment at the end of the document. -/
def assembleInspection (commands : Array (CommandTranslation × Nat)) (env? : Option Environment)
    (fileNotations : Array (Name × NotationEntry)) : DocumentInspection := Id.run do
  let mut translations : Array CommandTranslation := #[]
  -- The symbols of a formula refer to explanations by number. Many commands share an explanation.
  let mut symbolAtoms : Array AtomInfo := #[]
  let mut numberOf : Std.HashMap AtomInfo Nat := {}
  for (translation, line) in commands do
    let t := translation.shift line
    let mut numbers : Array Nat := #[]
    for atom in t.symbolAtoms do
      let number := numberOf.getD atom symbolAtoms.size
      if number == symbolAtoms.size then
        numberOf := numberOf.insert atom number
        symbolAtoms := symbolAtoms.push atom
      numbers := numbers.push number
    translations := translations.push { t with
      mathSpans := t.mathSpans.map fun m =>
        { m with symbols := m.symbols.map fun s => { s with atom := numbers[s.atom]! } }
      wordSpans := t.wordSpans.map fun w => { w with atom := numbers[w.atom]! } }
  -- One definition can be made by several commands. It begins where the first of them does.
  for i in [0:translations.size] do
    let some { above := count, whole, hidden, below } := translations[i]!.group? | continue
    if below > 0 then
      for j in [i + 1 : min (i + 1 + below) translations.size] do translations := translations.modify j ({ · with declarations := #[], group? := none })
      translations := translations.modify i ({ · with declarations := #[whole] })
      continue
    if translations.any (start := i + 1) (·.named.contains hidden) then continue
    let some first := translations[i - count]?.bind (·.declarations[0]?) | continue
    if count > i then continue
    let start (s : RpcSpan) : RpcSpan := { s with startLine := first.span.startLine, startChar := first.span.startChar }
    for j in [i - count:i] do translations := translations.modify j ({ · with declarations := #[] })
    translations := translations.modify i ({ · with
      declarations := #[{ whole with span := start whole.span, headerSpan? := whole.headerSpan?.map start }] })
  let declarations := translations.flatMap (·.declarations)
  let notations := match env? with
    | some env => collectAllNotations env (fileNotations.map (·.2))
    | none => builtinLogicNotations
  return {
    declarations := withOwnIds (declarations.toList.mergeSort (·.span.startLine ≤ ·.span.startLine)).toArray
    semanticTokens := translations.flatMap (·.semanticTokens)
    lines := (declarations.flatMap (·.lines) |>.toList.mergeSort (·.line ≤ ·.line)).toArray
    notations
    mathSpans := translations.flatMap (·.mathSpans)
    wordSpans := translations.flatMap (·.wordSpans)
    symbolAtoms }

/-- What a command can start with, such as `theorem`, `@[` and what `syntax "assert " term : command` adds -/
def commandWordsOf (env : Environment) : Array String :=
  match (Parser.parserExtension.getState env).categories.find? `command with
  | some category => category.tables.leadingTable.foldl (init := #[]) fun words word _ =>
      -- `ident` and the like are kinds of tokens.
      let word := word.toString (escape := false)
      if (Parser.getTokenTable env).find? word |>.isSome then words.push word else words
  | none => #[]

def TranslatedDocument.inspection (document : TranslatedDocument) : DocumentInspection :=
  let whole := assembleInspection (document.commands.map fun c => (c.translation, c.line))
    (document.commands.back?.map (·.state.env)) (document.commands.flatMap (·.notations))
  -- With `scoped` or `local`, a command is only one until the end of its section.
  let isNew (c : TranslatedCommand) := c.stx.find? (fun s => s matches .atom _ "scoped" | .atom _ "local") |>.isSome
  let ends := (document.commands.filter isNew ++ document.commands.back?.toArray).map (·.state.env)
  let commandWords := ends.foldl (init := #[]) fun words env => (commandWordsOf env).foldl (init := words) fun words word =>
    if words.contains word then words else words.push word
  { whole with accounting := document.accounting, commandWords : DocumentInspection }.withVerdict

end Distill
