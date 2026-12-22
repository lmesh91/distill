import Distill.Engine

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
  /-- It cites a theorem by its name in Lean, because it has none in English. -/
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

/-- Mathlib's own options (`mathlibLeanOptions` in its lakefile), without its style linters. Proofs
are elaborated in the background, as `lake build` does. Without that, a few private theorems cannot
be found by the theorems after them. -/
def mathlibOptions : Options :=
  ({} : Options)
    |>.setBool `pp.unicode.fun true
    |>.setBool `autoImplicit false
    |>.set `maxSynthPendingDepth 3
    |>.setBool `linter.all false
    |>.setBool `Elab.async true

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

/-! ## Surveying with names

The names of `DistillMathlib` cannot be imported into a file that they are about. They are written to
a file once, and each survey adds the ones for declarations that the surveyed file can see. -/

structure Names where
  /-- The declaration, its phrase, and whether that names a type or a theorem. -/
  names : Array (Name × String × String)
  unfold : Array (Name × Array Name)
  deriving ToJson, FromJson, Inhabited

def Names.of (env : Environment) : Names where
  names := (nameRegistryExt.getState env).byDecl.toArray.map fun (n, e) =>
    (n, e.phrase, match e.kind with | .theorem => "theorem" | .type => "type" | _ => "definition")
  unfold := (unfoldAliasExt.getState env).byDecl.toArray

private def Names.addTo (names : Names) (env : Environment) : Environment := Id.run do
  let mut env := env
  for (declName, phrase, kind) in names.names do
    if env.contains declName then
      let kind := match kind with | "theorem" => .theorem | "type" => .type | _ => .definition
      env := nameRegistryExt.addEntry env { declName, phrase, kind }
  for entry in names.unfold do
    if env.contains entry.1 then env := unfoldAliasExt.addEntry env entry
  return env

/-- Whether a text names a theorem in Lean, which is written as code. -/
private partial def namesInLean (text : RichText) : Bool :=
  text.any fun
    | .atom info inner => info.kind == .theorem && inner.any (· matches .code _) || namesInLean inner
    | _ => false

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
     citesUnnamed := steps.any (namesInLean ·.text)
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

def surveyFile (path : System.FilePath) (module : Name) (names : Names := default) :
    IO FileReport := do
  let inputCtx := Parser.mkInputContext (← IO.FS.readFile path) path.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ←
    processHeader header mathlibOptions messages inputCtx (mainModule := module)
  let errorsIn (log : MessageLog) : IO (Array String) :=
    (log.toArray.filter (·.severity == .error)).mapM (·.toString)
  if messages.hasErrors then return { module := toString module, errors := ← errorsIn messages }
  let state := { Command.mkState (names.addTo env) messages mathlibOptions with infoState := { enabled := true } }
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
