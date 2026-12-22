import Distill.English
import Distill.Informalize
import Distill.Translate

/-!
# How much of a Lean file does Distill explain?

`surveyFile` elaborates a source file with its own imports, as `lake build` would, and gives the
result to the function behind `Distill.inspect`. It counts the proofs in which every step is
explained, and records the steps that are shown as Lean instead.

Nothing here decides how a step is explained. It only reads the answer, so the numbers are about
what a reader of the file would see.
-/

namespace DistillMathlib.Survey

open Lean Elab Distill Distill.Core

/-- A step that Distill shows as Lean. -/
structure Unexplained where
  declName : String
  /-- 1-based. -/
  line : Nat
  /-- What to count the step under: the name of the tactic, or `term` for a proof term. -/
  group : String
  /-- The first line of the step. -/
  source : String
  deriving ToJson, FromJson, Inhabited

structure ProofReport where
  declName : String
  line : Nat
  steps : Nat
  unexplained : Nat
  isTerm : Bool
  /-- It cites a theorem that Distill has neither a name nor a short statement for. -/
  citesUnnamed : Bool
  /-- Not written in the file but made from another theorem, as by `@[to_additive]`. -/
  generated : Bool
  english : String
  deriving ToJson, FromJson, Inhabited

structure FileReport where
  module : String
  /-- Definitions, structures and so on. They have no proof to explain. -/
  definitions : Nat := 0
  proofs : Array ProofReport := #[]
  unexplained : Array Unexplained := #[]
  /-- Errors from elaborating the file. Mathlib has none, so one means that the survey is wrong. -/
  errors : Array String := #[]
  elabMs : Nat := 0
  inspectMs : Nat := 0
  deriving ToJson, FromJson, Inhabited

/-- Mathlib's own options (`mathlibLeanOptions` in its lakefile), without its style linters. -/
def mathlibOptions : Options :=
  let opts := ({} : Options)
    |>.setBool `pp.unicode.fun true
    |>.setBool `autoImplicit false
    |>.set `maxSynthPendingDepth 3
    |>.setBool `linter.all false
  -- The trees are read when the file is done, so nothing may still be running.
  Elab.async.set opts false

private def isShownAsLean (s : InteractiveStep) : Bool :=
  s.kind == .opaque || s.kind == .explanationUnavailable

/-- The first word of a tactic, or the kind of a term. It is only used to sort the report. -/
private def groupOf (env : Environment) (isTerm : Bool) (source : String) : String :=
  let word := (source.trimAscii.toString.splitOn " ").headD ""
  let word := (word.takeWhile fun (c : Char) => c.isAlphanum || "_?!'₀·⟨".contains c).toString
  if !isTerm then if word.isEmpty then "other" else word
  else match Parser.runParserCategory env `term source with
    | .ok stx => s!"term: {stx.getKind.componentsRev.headD .anonymous}"
    | .error _ => "term"

/-- All steps, with the ones inside other steps. -/
private partial def allSteps (steps : Array InteractiveStep) : Array InteractiveStep :=
  steps.flatMap fun s => #[s] ++ allSteps s.children

/-- What Distill writes for a theorem that it cannot name. -/
private def unnamedTheorem := "a lemma from the Lean library"

private def reportProof (env : Environment) (written : NameSet) (d : InteractiveDecl) :
    ProofReport × Array Unexplained :=
  let steps := allSteps d.steps
  let line := d.span.startLine + 1
  let unexplained := steps.filter isShownAsLean |>.map fun s =>
    let source := s.tactic?.getD (s.leanSource?.getD "")
    { declName := d.declName
      line := (s.leanSpans[0]?.map (·.startLine + 1)).getD line
      group := groupOf env d.isTermProof source
      source := (source.splitOn "\n").headD "" }
  -- A proof without steps says nothing to the reader, so it does not count as explained.
  let unexplained := if !steps.isEmpty then unexplained else
    #[{ declName := d.declName, line, group := "no steps", source := "" }]
  let english := d.fullEnglish?.getD ""
  ({ declName := d.declName, line, steps := steps.size, unexplained := unexplained.size
     isTerm := d.isTermProof, english
     citesUnnamed := (english.splitOn unnamedTheorem).length > 1
     generated := d.role != "example" && !written.contains d.declName.toName }, unexplained)

private def isProof (d : InteractiveDecl) : Bool :=
  d.role == "theorem" || d.role == "lemma" || d.role == "example"

/-- The declarations that the file itself elaborates. -/
private def writtenDecls (trees : Array InfoTree) : NameSet :=
  trees.foldl (init := {}) fun names tree =>
    tree.foldInfo (init := names) fun ctx _ names =>
      match ctx.parentDecl? with
      | some n => names.insert n
      | none => names

def surveyFile (path : System.FilePath) (module : Name) : IO FileReport := do
  let inputCtx := Parser.mkInputContext (← IO.FS.readFile path) path.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ←
    processHeader header mathlibOptions messages inputCtx (mainModule := module)
  let errorsIn (log : MessageLog) : IO (Array String) :=
    (log.toArray.filter (·.severity == .error)).mapM (·.toString)
  if messages.hasErrors then return { module := toString module, errors := ← errorsIn messages }
  let state := { Command.mkState env messages mathlibOptions with infoState := { enabled := true } }
  let start ← IO.monoMsNow
  let s ← IO.processCommands inputCtx parserState state
  let trees := (← IO.wait s.commandState.infoState.substituteLazy).trees.toArray
  let elaborated ← IO.monoMsNow
  let inspection ← inspectTreesWithMessages trees s.commandState.messages
  let inspected ← IO.monoMsNow
  let (proofs, others) := inspection.declarations.partition isProof
  let reports := proofs.map (reportProof s.commandState.env (writtenDecls trees))
  return {
    module := toString module
    definitions := others.size
    proofs := reports.map (·.1)
    unexplained := reports.flatMap (·.2)
    errors := ← errorsIn s.commandState.messages
    elabMs := elaborated - start
    inspectMs := inspected - elaborated }

end DistillMathlib.Survey
