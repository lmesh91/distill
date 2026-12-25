import Distill.English.Textbook

/-!
# Reading what Distill wrote

Someone who does not know Lean has only the sentences that Distill writes for it. So they are read again, by the same
code that reads an author's sentences: see `Core.Sentences` for what is compared. This is where they are read, which
has to be where the declaration was, with everything that Distill knows about English.
-/

namespace Distill.English

open Lean Elab Command Distill.Core

/-- Read English in the file of `ctx`. Nothing if that fails. -/
private def readingAt (ctx : ContextInfo) (act : CommandElabM α) : IO (Option α) := do
  let act := do
    useEnglish
    onPaper act
  let context : Command.Context :=
    { fileName := "<Distill>", fileMap := default, snap? := none, cancelTk? := none, currRecDepth := 0 }
  let state : Command.State :=
    { env := ctx.env, messages := {}, maxRecDepth := defaultMaxRecDepth, infoState := { enabled := false }
      scopes := [{ header := "", currNamespace := ctx.currNamespace, openDecls := ctx.openDecls
                   -- Nothing may be found out later, or take long.
                   opts := Elab.async.set (maxHeartbeats.set ctx.options 50000) false }] }
  match ← (act.run context |>.run' state).toBaseIO with
  | .ok found => return some found
  | .error _ => return none
where
  /-- What a file in English opens. It costs nothing if this one has it open. -/
  useEnglish : CommandElabM Unit := for ns in [`Distill, `Distill.English] do activateScoped ns

/-- The English `text` for a theorem or an example that states `type` and has `modifiers`. Nothing if it says something else.
One of `aboves` can be above it, for what is only for Lean. -/
def readStatementAgain (ctx : ContextInfo) (type : Expr) (modifiers : WrittenModifiers) (aboves : List String) (text : String) :
    IO (Option Sentences) := do
  let found? ← readingAt ctx <| Sentences.statement? type aboves text "\nproof\n  Proof omitted.\n" (typeOfStatement modifiers)
  return found?.getD (some (.unread text))

/-- The English `text` for the definition, structure or inductive type `name` with one of `aboves` above it. `before?` is the
environment without it. -/
def readDeclarationAgain (ctx : ContextInfo) (before? : Option Environment) (name : Name) (modifiers : WrittenModifiers)
    (aboves : List String) (text : String) (others : Array Name := #[]) : IO Sentences := do
  let some before := before? | return .unread text
  -- There, too, English is known.
  let some before ← readingAt { ctx with env := before } getEnv | return .unread text
  let hasModifiers (stx : Syntax) :=
    if stx.isOfKind ``Parser.Command.declaration then modifiers.areIn stx[0]
    else modifiers.isSame (if stx.isOfKind ``distillModified then (Preface.read stx).modifiers else {})
  return (← readingAt ctx <| Sentences.declaration before name aboves text hasModifiers others).getD (.unread text)

/-- Whether `text` describes the class `name` in full: see `describes`. -/
def readDescriptionAgain (ctx : ContextInfo) (name : Name) (text : String) : IO (Option Sentences) :=
  return (← readingAt ctx <| Sentences.description? text (describes · name)).join

/-- The English `text` for words that mean `value`. -/
def readWordsAgain (ctx : ContextInfo) (value : Expr) (text : String) : IO Sentences :=
  return (← readingAt ctx <| Sentences.words value text valueOfWords).getD (.unread text)

end Distill.English
