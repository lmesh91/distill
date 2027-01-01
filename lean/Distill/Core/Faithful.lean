import Lean.Elab.Command
import Distill.Core.Interface
import Distill.Core.SameTheorem
import Distill.Core.Universes

/-!
# Text that says the same

Distill writes Lean for declarations that were written in English, and English for those that were written in Lean. A
formula as Lean prints it can say something else when it is read again: `(1 : Int) - 2 = 0` is printed as `1 - 2 = 0`,
which is about natural numbers and true. So the text alone is not enough to show it to anyone.

A `Faithful` is a text that was read again, as a whole, and that says what it should. There is no way to one that leaves
out a part of the text: whatever makes one is in this file, takes the finished text and parses that, and there is nothing
to add to it afterwards. Whatever shows Lean takes a `Faithful`, so a text that nobody has read again cannot be shown by
mistake. If there is none, what the author wrote is shown, which Lean can always read.

Distill writes English in more ways than it can read. So its `Sentences` are either `Faithful`, or they say themselves
that nobody has read them again, and the page says it too. Sentences that say something else are never shown.

This is about writing down what Lean understood, and says nothing about whether Lean understood the author. That is a
question of its own: see `English/Understood.lean`.
-/

namespace Distill.Core

open Lean Meta Elab Command

/-- Source that says what a declaration says. -/
structure Faithful where
  private mk ::
  source : String
  deriving Repr, BEq

/-- It is shown as its text. -/
instance : ToJson Faithful := ⟨(toJson ·.source)⟩

/-- Nobody else can say that a text was read. -/
instance : FromJson Faithful := ⟨fun _ => throw "only Distill can say what a text says"⟩

/-- What the author wrote says what it says. -/
def Faithful.ofAuthor (stx : Syntax) : Option Faithful :=
  let source := (stx.unsetTrailing.reprint.getD "").trimAscii.toString
  if source.isEmpty then none else some { source }

/-- The same for several commands, one after another. -/
def Faithful.ofAuthors (commands : Array Syntax) : Option Faithful := do
  let written ← commands.mapM Faithful.ofAuthor
  if written.isEmpty then none else some { source := "\n\n".intercalate (written.toList.map (·.source)) }

/-! ## Reading -/

/-- The commands of a text, one after another. -/
private partial def commandsIn (pmctx : Parser.ParserModuleContext) (source : String) : Option (Array Syntax) :=
  let input := Parser.mkInputContext source "<Distill>"
  let rec go (state : Parser.ModuleParserState) (found : Array Syntax) : Option (Array Syntax) :=
    let (stx, state, messages) := Parser.parseCommand input pmctx state {}
    if messages.hasErrors then none
    else if Parser.isTerminalCommand stx then some found
    else go state (found.push stx)
  go {} #[]

private def commandsOf (source : String) : CommandElabM (Option (Array Syntax)) := do
  let scope := (← get).scopes.head!
  return commandsIn { env := ← getEnv, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls } source

/-- The only command of a text, read where an expression is. -/
private def commandIn? (source : String) : MetaM (Option Syntax) := do
  let ctx ← readThe Core.Context
  let some #[stx] := commandsIn { env := ← getEnv, options := ctx.options, currNamespace := ctx.currNamespace, openDecls := ctx.openDecls } source
    | return none
  return some stx

/-- `false` if it takes too long to find out. -/
private def withoutLongSearch (act : MetaM Bool) : MetaM Bool := do
  tryCatchRuntimeEx (withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := 20000 * 1000 }) act)
    fun _ => return false

/-- Read `binders` as a command does, which lets Lean add what they leave out, and then what comes after them. -/
private def readUnder (binders : Array Syntax) (body : TermElabM Expr) (close : Array Expr → Expr → MetaM Expr) :
    TermElabM (Option Expr) := do
  Term.withoutErrToSorry <| Term.withAutoBoundImplicit <| Term.elabBinders binders fun xs => do
    let read ← body
    Term.synthesizeSyntheticMVarsNoPostponing
    let xs ← Term.addAutoBoundImplicits xs none
    -- `Type _` is any universe, and not the one that would fit here.
    let read ← instantiateMVars (← Term.levelMVarToParam (← instantiateMVars (← close xs (← instantiateMVars read))))
    return if read.hasMVar then none else some read

/-- Whether `read` is the same theorem for whoever uses it: with the same arguments, each given in the same way and with the
same name, and with the same universes. -/
private def isSameToUse (type read : Expr) : MetaM Bool := do
  if visibilities read != visibilities type || !keepsNames type read then return false
  upToUniverses type read fun read => withReducibleAndInstances (isDefEq read type) <&&> haveSameDefaults type read

/-! ## Statements -/

/-- Read the Lean theorem `source` again, which ends where its proof starts. It has to be the theorem `name`, or an example
if `isExample`, with these modifiers, and state `type`, with the same universes and arguments. -/
def Faithful.statement? (name : Name) (type : Expr) (source : String) (modifiers : WrittenModifiers := {}) (isExample := false) :
    MetaM (Option Faithful) := withoutModifyingState do
  let some stx ← commandIn? (source ++ " sorry") | return none
  unless stx.isOfKind ``Parser.Command.declaration && modifiers.areIn stx[0] do return none
  let body := stx[1]
  let ns ← getCurrNamespace
  -- The type of an example can be left out.
  let parts? := if isExample then (if body.isOfKind ``Parser.Command.example then some (body[1][0], body[1][1][0]) else none)
    else if body.isOfKind ``Parser.Command.theorem && isNamed ns body[1] then some (body[2][0], body[2][1]) else none
  let some (binders, claim) := parts? | return none
  let isSame ← withoutLongSearch <| Term.TermElabM.run' <| Term.withLevelNames (universesOf type).toList do
    let some read ← readUnder binders.getArgs (Term.elabType claim[1]) (mkForallFVars · ·) | return false
    isSameToUse type read
  return if isSame then some { source } else none
where
  /-- With universes of its own, `theorem foo.{u}`, it is not written by Distill. -/
  isNamed (ns : Name) (id : Syntax) : Bool :=
    let written := id[0].getId
    id[1].isNone && ((ns ++ written) == privateToUserName name || (`_root_ ++ privateToUserName name) == written)

/-- The parts of a command that gives words to `fun binders => value`, or nothing if it does something else. -/
abbrev PartsOfWords := Syntax → Option (Array Syntax × Term)

/-- Read a command for words again, which `parts` takes apart. They have to mean `value`. -/
def Faithful.words? (value : Expr) (source : String) (parts : PartsOfWords) : MetaM (Option Faithful) := withoutModifyingState do
  let some stx ← commandIn? source | return none
  let some (binders, body) := parts stx | return none
  let isSame ← withoutLongSearch <| Term.TermElabM.run' do
    let some read ← readUnder binders (Term.elabTerm body none) (mkLambdaFVars · ·) | return false
    upToUniverses value read fun read => withReducibleAndInstances (isDefEq read value)
  return if isSame then some { source } else none

/-! ## Whole declarations -/

/-- The constants that are in `env` and not in `before`. Both are asked in the same way: `Environment.contains` does not know what Lean adds for the proofs above
while it checks them at the same time, such as `foo._proof_1`. -/
private def addedTo (before env : Environment) : Array Name :=
  let old := before.constants
  env.constants.foldStage2 (fun names n _ => if old.contains n then names else names.push n) #[]

/-- Read the declaration `name` again, where it was made: `before` is the environment without it. This says how much of it the
text gives back. What attributes do cannot be compared, so `hasModifiers` says whether the command has those that it
should.

One definition for a reader can be several declarations in Lean, such as the operations of a ring, the instances that give them their
symbols, and the laws. `others` are all except `name`. The text then has to declare all of them, each the same for whoever uses it,
and there may be nothing that only one of the two has. -/
private def readDeclaration (before : Environment) (name : Name) (source : String) (hasModifiers : Syntax → Bool)
    (others : Array Name := #[]) : CommandElabM Likeness := do
  let env ← getEnv
  unless env.contains name do return .other
  let saved ← get
  try
    withReader ({ · with snap? := none, cancelTk? := none }) do
      modify ({ · with env := before, messages := {}, infoState := { enabled := false }, snapshotTasks := #[] })
      -- Nothing may be found out later.
      modifyScope fun s => { s with opts := Elab.async.set s.opts false }
      let some commands ← commandsOf source | return .other
      let some first := commands[0]? | return .other
      -- What follows it can give it a symbol or a name, and is no declaration.
      if others.isEmpty && commands.toList.tail.any (·.isOfKind ``Parser.Command.declaration) then return .other
      let hasThem := if others.isEmpty then hasModifiers first else commands.any hasModifiers
      for stx in commands do withRef .missing <| elabCommand stx
      if (← get).messages.hasErrors then return .other
      let again ← getEnv
      -- The text declares nothing else.
      unless (addedTo before again).all env.contains do return .other
      unless others.isEmpty || (addedTo before env).all fun n => n.isInternal || again.contains n do return .other
      let messages := (← get).messages
      -- Compared where everything is known that the file knows.
      set { saved with messages }
      for other in others do
        unless (← compareInterfaces env again other) == .sameUse do return .other
      let found ← compareInterfaces env again name
      return if found == .sameUse && !hasThem then .sameMeaning else found
  catch _ => return .other
  finally set saved

/-- A definition, a structure or an inductive type for which `source` is the same to everyone who uses it. -/
def Faithful.declaration? (before : Environment) (name : Name) (source : String) (hasModifiers : Syntax → Bool)
    (others : Array Name := #[]) : CommandElabM (Option Faithful) := do
  return if (← readDeclaration before name source hasModifiers others) == .sameUse then some { source } else none

/-- The first of these texts in Lean that says what `name` says. -/
def Faithful.first? (before : Environment) (name : Name) (modifiers : WrittenModifiers) (texts : List (CommandElabM String))
    (others : Array Name := #[]) : CommandElabM (Option Faithful) := do
  let hasModifiers (stx : Syntax) := stx.isOfKind ``Parser.Command.declaration && modifiers.areIn stx[0]
  for text in texts do
    let some text ← (try some <$> text catch _ => pure none) | continue
    if let some found ← Faithful.declaration? before name text hasModifiers others then return found
  return none

/-- Something that is found out while Lean goes on. Whoever asks for it waits. -/
structure Later (α : Type) where
  task : Task α

namespace Later

def get (a : Later α) : α := a.task.get

instance [Inhabited α] : Inhabited (Later α) := ⟨⟨.pure default⟩⟩
instance [Repr α] : Repr (Later α) := ⟨fun a => reprPrec a.get⟩
instance [BEq α] : BEq (Later α) := ⟨fun a b => a.get == b.get⟩
instance [ToJson α] : ToJson (Later α) := ⟨fun a => toJson a.get⟩
instance [FromJson α] : FromJson (Later α) := ⟨fun json => return ⟨.pure (← fromJson? json)⟩⟩

end Later

/-- `Faithful.first?` is only for whoever shows the declaration, and it needs the kernel, which has to be done with all proofs above before. So Lean
does not wait for it. -/
def Faithful.later? (before : Environment) (name : Name) (modifiers : WrittenModifiers) (texts : List (CommandElabM String))
    (others : Array Name := #[]) : CommandElabM (Later (Option Faithful)) := do
  let find := Faithful.first? before name modifiers texts others
  unless Elab.async.get (← getOptions) do return ⟨.pure (← find)⟩
  let task ← (find.run { (← read) with snap? := none, cancelTk? := none } |>.run' (← get)).asTask
  return ⟨task.map fun | .ok found => found | .error _ => none⟩

/-! ## English -/

/-- What Distill writes in English for a declaration in Lean. -/
inductive Sentences where
  /-- They can take the place of the Lean, if these lines are above them: nobody who uses the declaration can tell. Both
  were read again together. -/
  | exact (above : String) (text : Faithful)
  /-- They say the same, but Lean would make a declaration of them that is used in another way. -/
  | same (text : Faithful)
  /-- Distill cannot read them itself. Whoever shows them has to say so. -/
  | unread (text : String)
  deriving Repr, BEq

def Sentences.text : Sentences → String
  | .exact _ text | .same text => text.source
  | .unread text => text

def Sentences.above? : Sentences → Option String
  | .exact above _ => if above.isEmpty then none else some above
  | _ => none

/-- Only sentences that can take the place of the Lean are a plain text, so that nothing can overlook the others. -/
instance : ToJson Sentences where
  toJson
    | .exact _ text => toJson text
    | .same text => Json.mkObj [("text", toJson text), ("doubt", "use")]
    | .unread text => Json.mkObj [("text", toJson text), ("doubt", "meaning")]

instance : FromJson Sentences := ⟨fun _ => throw "only Distill can say what a text says"⟩

/-- What a reader is told, which is not how an argument is given. -/
private def asRead (type : Expr) : Expr := go (withoutDefaults type)
where go : Expr → Expr
  | .forallE x t b _ => .forallE x t (go b) .default
  | e => e

/-- Read the statement `text` again. With `proof` it is a command, and `typeOf` is what reads that. There is no result if it
says something else than `type`. `aboves` are lines that can be above it, to say what is only for Lean. -/
def Sentences.statement? (type : Expr) (aboves : List String) (text proof : String) (typeOf : Syntax → CommandElabM Expr) :
    CommandElabM (Option Sentences) := do
  let read? (source : String) : CommandElabM (Option Expr) := do
    try
      let some #[stx] ← commandsOf (source ++ proof) | return none
      let read ← typeOf stx
      return if read.hasSorry || read.hasMVar then none else some read
    catch _ => return none
  let mut plain? : Option Expr := none
  for above in aboves do
    let some read ← read? (if above.isEmpty then text else s!"{above}\n{text}") | continue
    if plain?.isNone then plain? := some read
    if ← liftTermElabM (withoutLongSearch (isSameToUse type read)) then return some (.exact above { source := text })
  let some read := plain? | return some (.unread text)
  -- What takes too long to compare is not known to be the same, or to be something else.
  let same? ← try some <$> liftTermElabM (withCurrHeartbeats <| withReducibleAndInstances <| sameTheorem (asRead type) (asRead read))
    catch _ => pure none
  let some isSame := same? | return some (.unread text)
  return if isSame then some (.same { source := text }) else none

/-- Read a definition, a structure or an inductive type again, with each of `aboves` above the text until one makes it the
same declaration. -/
def Sentences.declaration (before : Environment) (name : Name) (aboves : List String) (text : String)
    (hasModifiers : Syntax → Bool) (others : Array Name := #[]) : CommandElabM Sentences := do
  let mut isRead := false
  for above in aboves do
    match ← readDeclaration before name (if above.isEmpty then text else s!"{above}\n{text}") hasModifiers others with
    | .sameUse => return .exact above { source := text }
    | .sameMeaning => isRead := true
    | .other => pure ()
  return if isRead then .same { source := text } else .unread text

/-- Sentences that say everything about `name`, but in one definition where Lean has several. `describes` is what finds out. -/
def Sentences.description? (text : String) (describes : Syntax → CommandElabM Bool) : CommandElabM (Option Sentences) := do
  try
    let some #[stx] ← commandsOf text | return none
    let messages := (← get).messages
    modify ({ · with messages := {} })
    let isRight ← describes stx
    let hasErrors := (← get).messages.hasErrors
    modify ({ · with messages })
    return if isRight && !hasErrors then some (.same { source := text }) else none
  catch _ => return none

/-- Read words for something that Lean can say already. `valueOf` is what reads them. -/
def Sentences.words (value : Expr) (text : String) (valueOf : Syntax → CommandElabM Expr) : CommandElabM Sentences := do
  let isSame ← try
      let some #[stx] ← commandsOf text | return .unread text
      let read ← valueOf stx
      liftTermElabM <| withoutLongSearch <| upToUniverses value read fun read => withReducibleAndInstances (isDefEq read value)
    catch _ => pure false
  return if isSame then .exact "" { source := text } else .unread text

end Distill.Core
