import Lean.Elab.Command
import Distill.Core.Meaning
import Distill.Core.Universes

/-!
# Lean that says the same

Distill writes Lean for declarations that were written in English. A formula as Lean prints it can say something else
when it is read again: `(1 : Int) - 2 = 0` is printed as `1 - 2 = 0`, which is about natural numbers and true. So the
text alone is not enough to show it to anyone.

A `Faithful` is a text together with what it was found to say. There are two ways to one, and both are in this file:
Lean reads the text again and finds the same declaration, or it is what the author wrote. Whatever shows Lean takes a
`Faithful`, so a text that nobody has read again cannot be shown by mistake. If there is none, what the author wrote is
shown, which Lean can always read.

This is about writing down what Lean understood, and says nothing about whether Lean understood the author. That is a
question of its own: see `English/Understood.lean`.
-/

namespace Distill.Core

open Lean Meta Elab Command

/-- Lean source that says what a declaration says. -/
structure Faithful where
  private mk ::
  /-- The text. -/
  source : String
  /-- What it says, with what the file says about the things that it mentions. -/
  private meaning? : Option String
  deriving Repr, BEq

/-- It is shown as its text. -/
instance : ToJson Faithful := ⟨(toJson ·.source)⟩

/-- Nobody else can say that a text was read. -/
instance : FromJson Faithful := ⟨fun _ => throw "only Distill can say what a text says"⟩

/-- Which arguments a type leaves to Lean, also those of the functions and claims in it. -/
private partial def visibilities : Expr → List String
  | .forallE _ t b i => (match i with
      | .default => "()" | .implicit => "{}" | .strictImplicit => "⦃⦄" | .instImplicit => "[]") :: visibilities t ++ visibilities b
  | .lam _ t b _ => visibilities t ++ visibilities b
  | .app f a => visibilities f ++ visibilities a
  | .letE _ t v b _ => visibilities t ++ visibilities v ++ visibilities b
  | .mdata _ e | .proj _ _ e => visibilities e
  | _ => []

/-- What a declaration says, and how it is used. Nothing if Lean does not know all of it. -/
private def fullMeaning? (env : Environment) (name : Name) (type : Expr) : Option String := do
  return s!"{← meaningOf? env name type} {String.join (visibilities type)}"

/-- Whether it still says that in `env`: something that it mentions can have been changed. -/
def Faithful.isCurrent (f : Faithful) (env : Environment) (name : Name) (type : Expr) : Bool :=
  f.meaning?.isSome && fullMeaning? env name type == f.meaning?

/-- What the author wrote says what it says. -/
def Faithful.ofAuthor (stx : Syntax) : Option Faithful :=
  let source := (stx.unsetTrailing.reprint.getD "").trimAscii.toString
  if source.isEmpty then none else some { source, meaning? := none }

/-- `false` if it takes too long to find out. -/
private def withoutLongSearch (act : MetaM Bool) : MetaM Bool := do
  tryCatchRuntimeEx (withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := 20000 * 1000 }) act)
    fun _ => return false

/-- Read `binders` as a command does, which lets Lean add what they leave out, and then what comes after them. -/
private def readUnder (binders : String) (body : TermElabM Expr) (close : Array Expr → Expr → MetaM Expr) :
    TermElabM (Option Expr) := do
  let env ← getEnv
  let some binders := (if binders.isEmpty then some #[] else
    match Parser.runParserCategory env `term s!"∀{binders}, True" with
    | .ok stx => some stx[1].getArgs
    | .error _ => none) | return none
  Term.withoutErrToSorry <| Term.withAutoBoundImplicit <| Term.elabBinders binders fun xs => do
    let read ← body
    Term.synthesizeSyntheticMVarsNoPostponing
    let xs ← Term.addAutoBoundImplicits xs none
    -- `Type _` is any universe, and not the one that would fit here.
    let read ← instantiateMVars (← Term.levelMVarToParam (← instantiateMVars (← close xs (← instantiateMVars read))))
    return if read.hasMVar then none else some read

/-! ## Statements -/

/-- Read the statement `theorem name binders : claim` again. It has to be `type`, with the same universes and the same implicit
arguments. `write` makes the text of the declaration from both, and may add nothing to what they say. -/
def Faithful.statement? (name : Name) (type : Expr) (binders claim : String) (write : String → String → String) :
    MetaM (Option Faithful) := withoutModifyingState do
  let env ← getEnv
  let .ok claimStx := Parser.runParserCategory env `term claim | return none
  let isSame ← withoutLongSearch <| Term.TermElabM.run' <| Term.withLevelNames (universesOf type).toList do
    let some read ← readUnder binders (Term.elabType claimStx) (mkForallFVars · ·) | return false
    if visibilities read != visibilities type then return false
    upToUniverses type read fun read => withReducibleAndInstances (isDefEq read type)
  return if isSame then some { source := write binders claim, meaning? := fullMeaning? env name type } else none

/-- Read `fun binders => body` again, as a command does that lets Lean add what the binders leave out. It has to be
`value`. -/
def Faithful.function? (value : Expr) (binders body : String) (write : String → String → String) :
    MetaM (Option Faithful) := withoutModifyingState do
  let env ← getEnv
  let .ok bodyStx := Parser.runParserCategory env `term body | return none
  let isSame ← withoutLongSearch <| Term.TermElabM.run' do
    let some read ← readUnder binders (Term.elabTerm bodyStx none) (mkLambdaFVars · ·) | return false
    upToUniverses value read fun read => withReducibleAndInstances (isDefEq read value)
  return if isSame then some { source := write binders body, meaning? := fullMeaning? env .anonymous value } else none

/-! ## Whole declarations -/

/-- The commands of a text, one after another. -/
private partial def commandsOf (source : String) : CommandElabM (Option (Array Syntax)) := do
  let scope := (← get).scopes.head!
  let input := Parser.mkInputContext source "<Distill>"
  let pmctx := { env := ← getEnv, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
  let rec go (state : Parser.ModuleParserState) (found : Array Syntax) : Option (Array Syntax) :=
    let (stx, state, messages) := Parser.parseCommand input pmctx state {}
    if messages.hasErrors then none
    else if Parser.isTerminalCommand stx then some found
    else go state (found.push stx)
  return go {} #[]

/-- The constants that are in `env` and not in `before`. -/
private def addedTo (before env : Environment) : Array Name :=
  env.constants.foldStage2 (fun names n _ => if before.contains n then names else names.push n) #[]

/-- Whether everything that `info` mentions, except for parts of `name`, is the same in both environments. The names are
not enough: the file can define them in another way. -/
private def sameSurroundings (env env' : Environment) (name : Name) (info : ConstantInfo) : Bool :=
  (info.type.getUsedConstants ++ (info.value?.map (·.getUsedConstants)).getD #[]).all fun c =>
    name.isPrefixOf c || match env.find? c, env'.find? c with
      | some i, some i' => (meaningOf? env c i.type).isSome && meaningOf? env c i.type == meaningOf? env' c i'.type
      | _, _ => false

/-- Read a definition, a structure or an inductive type again, where it was made: `before` is the environment without
it. It has to become the same declaration, with the same values, constructors, universes and implicit arguments, and with
the same documentation. -/
def Faithful.declaration? (before : Environment) (name : Name) (source : String) : CommandElabM (Option Faithful) := do
  let env ← getEnv
  let some info := env.find? name | return none
  let some meaning := fullMeaning? env name info.type | return none
  let doc? ← findDocString? env name
  let saved ← get
  try
    withReader ({ · with snap? := none, cancelTk? := none }) do
      modify ({ · with env := before, messages := {}, infoState := { enabled := false }, snapshotTasks := #[] })
      -- Nothing may be found out later.
      modifyScope fun s => { s with opts := Elab.async.set s.opts false }
      let some commands ← commandsOf source | return none
      for stx in commands do withRef .missing <| elabCommand stx
      if (← get).messages.hasErrors then return none
      let again ← getEnv
      let some info' := again.find? name | return none
      -- The text declares nothing else.
      unless (addedTo before again).all env.contains do return none
      if info.levelParams.length != info'.levelParams.length || isProtected env name != isProtected again name then return none
      if (← findDocString? again name) != doc? then return none
      let isSame ← if fullMeaning? again name info'.type == some meaning then pure true else
        -- Lean can find the same instance in another way.
        if visibilities info.type != visibilities info'.type then pure false else
        match info, info' with
        | .defnInfo d, .defnInfo d' => if !(sameSurroundings env again name info' && sameSurroundings env again name info) then pure false else
          liftTermElabM do
          let rename (e : Expr) := e.instantiateLevelParams d'.levelParams (d.levelParams.map mkLevelParam)
          withReducibleAndInstances <| isDefEq d.type (rename d'.type) <&&> isDefEq d.value (rename d'.value)
        | _, _ => pure false
      return if isSame then some { source, meaning? := meaning } else none
  catch _ => return none
  finally set saved

/-- The first of these texts that says what `name` says. -/
def Faithful.first? (before : Environment) (name : Name) (texts : List (CommandElabM String)) :
    CommandElabM (Option Faithful) := do
  for text in texts do
    let some text ← (try some <$> text catch _ => pure none) | continue
    if let some found ← Faithful.declaration? before name text then return found
  return none

end Distill.Core
