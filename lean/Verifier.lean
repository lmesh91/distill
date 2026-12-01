module
import all Lake.CLI.Check
import LeanExport.Basic
import Lake.Check.Util

/-!
The exporter loads untrusted oleans and MUST run in the submission sandbox. The inspector
only reads inert NDJSON exports, in a fresh sandbox. Acceptance is decided by `lake comparator`,
including its independent kernel replay; the inspector supplies dependency and axiom details.
-/
open Lean LeanExport Lake.Check

-- `primitiveTargets` does not read its context. Reuse core's list instead of duplicating the
-- kernel primitives that comparator must compare against the challenge.
private def exportContext : Lake.Check.Context := {
  projectDir := "", challengeModule := .anonymous, solutionModule := .anonymous,
  theoremNames := #[], definitionNames := #[], legalAxioms := #[], leanPrefix := "",
  leanPath := "", binPath := "", whichSandbox := .noSandbox, whichLake := "",
  lakeHome := "", whichLean4Export := "", whichLeanChecker := "", whichEnvBin := "",
  externalKernels := {}, bundledKernels := #[], moduleStore := {}
}

private def exportModule (mod target : String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := mod.toName }] {}
  if mod == "Challenge" then
    unless (env.find? target.toName).any (fun info => info matches .thmInfo _) do
      throw <| IO.userError "the challenge must define the required theorem"
  let mut roots := (← primitiveTargets.run exportContext) ++ standardAxioms ++
    #[`Quot, `Quot.mk, `Quot.lift, `Quot.ind]
  -- Include even unused axioms: comparator normally exports just the theorem's dependencies.
  for (name, info) in env.constants do
    if info matches .axiomInfo _ then roots := roots.push name
  if env.contains target.toName then roots := roots.push target.toName
  dumpEnv env (some roots.toList)

private def readExport (path : String) : IO ExportedEnv := do
  parseStream (.ofHandle (← IO.FS.Handle.mk path .read))

/-- The constants `start` uses, transitively, in the order they are first reached (`start` first).
Only the constants `follow` accepts have their own references followed. -/
private def reachable (env : ExportedEnv) (start : Name) (follow : Name → Bool := fun _ => true) :
    Array Name := Id.run do
  let mut pending := #[start]
  let mut seen : Std.HashSet Name := {}
  let mut found := #[]
  repeat
    if pending.isEmpty then break
    let name := pending.back!
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.constMap[name]? | continue
    found := found.push name
    unless follow name do continue
    let (_, refs) := (runForUsedConsts info fun ref => modify (·.push ref) : StateM (Array Name) Unit).run #[]
    pending := pending ++ refs
  return found

/-- `levelTheorems` are the theorems that levels ask users to prove (trusted, from the server).
`citedLevelTheorems` lists those the target uses directly or through other constants, but not
through another level theorem's own proof: citing a theorem doesn't count what its proof cites. -/
private def inspect (challengePath solutionPath target : String) (levelTheorems : List String) :
    IO Unit := do
  let challenge ← readExport challengePath
  let solution ← readExport solutionPath
  let mut introduced : Array String := #[]
  for name in solution.constOrder do
    if let some (.axiomInfo info) := solution.constMap[name]? then
      if challenge.constMap[name]? != some (.axiomInfo info) then
        introduced := introduced.push name.toString
  let target := target.toName
  let used := (reachable solution target).filter (· != target)
  let axioms := used.filter fun name => solution.constMap[name]? matches some (.axiomInfo _)
  let gated : Std.HashSet Name := .ofList (levelTheorems.map String.toName)
  let cited := (reachable solution target (fun name => name == target || !gated.contains name))
    |>.filter fun name => name != target && gated.contains name
  let names (names : Array Name) := toJson (names.map Name.toString)
  IO.println <| Json.compress <| Json.mkObj [
    ("theoremExists", toJson (solution.constMap.contains target)),
    ("dependencies", names used), ("axioms", names axioms),
    ("introducedAxioms", toJson introduced), ("citedLevelTheorems", names cited)]

/-! ### What a submission may contain

A submission may declare theorems, examples, definitions and axioms, open namespaces, declare
variables, set options, organise namespaces and sections, and use `#check`, `#print` and `#reduce`. Anything that runs code or reads files while Lean
elaborates the file is rejected: commands such as `run_cmd`, `#eval`, `elab` or `macro`,
attributes, `by_elab`, `run_tac`, `include_str`, `meta` and `unsafe`. Such code could, for example,
copy a level theorem's proof under a new name, hiding that the proof cites the theorem. The check
only parses the file and never runs any of it. -/

private def allowedCommands : List SyntaxNodeKind :=
  [``Parser.Command.open, ``Parser.Command.namespace, ``Parser.Command.section,
   ``Parser.Command.end, ``Parser.Command.variable, ``Parser.Command.set_option,
   ``Parser.Command.moduleDoc, ``Parser.Command.eoi,
   -- these only show information
   ``Parser.Command.check, ``Parser.Command.print, ``Parser.Command.printAxioms,
   ``reduceCmd]

/-- Commands whose effect on later parsing (scopes, open namespaces) the check must replay. -/
private def scopeCommands : List SyntaxNodeKind :=
  [``Parser.Command.open, ``Parser.Command.namespace, ``Parser.Command.section,
   ``Parser.Command.end]

/-- `axiom` runs no code; the inspector and comparator reject the axioms it adds. -/
private def allowedDeclarations : List SyntaxNodeKind :=
  [``Parser.Command.theorem, ``Parser.Command.example, ``Parser.Command.definition,
   ``Parser.Command.abbrev, ``Parser.Command.axiom]

/-- Syntax that runs code (or reads files) during elaboration, wherever it appears. -/
private def deniedNodes : List SyntaxNodeKind :=
  [``Parser.Term.attributes, ``Parser.Command.meta, ``Parser.Command.unsafe,
   ``Parser.Term.unsafe, ``byElab, ``Parser.Tactic.runTac, ``includeStr]

/-- The first part of `stx` that runs code: denied syntax, or a name like `unsafeBaseIO` that
evaluated code (a tactic's configuration, say) could use to escape into `IO`. -/
private def deniedIn (stx : Syntax) : Option Syntax :=
  stx.find? fun s => deniedNodes.contains s.getKind ||
    (s.isIdent && s.getId.components.any (·.toString.startsWith "unsafe"))

/-- The first part of the top-level command `cmd` a submission may not use, if any. -/
private partial def disallowedIn (cmd : Syntax) : Option Syntax :=
  if cmd.isOfKind ``Parser.Command.in then
    disallowedIn cmd[0] <|> disallowedIn cmd[2]
  else if cmd.isOfKind ``Parser.Command.declaration then
    if allowedDeclarations.contains cmd[1].getKind then deniedIn cmd else some cmd[1]
  else if allowedCommands.contains cmd.getKind then deniedIn cmd
  else some cmd

/-- How a message names the syntax: its first token, e.g. `run_cmd`. -/
private def describe (stx : Syntax) : String :=
  if stx.isOfKind ``Parser.Term.attributes then "@[...]" else
  match stx.getHead? with
  | some (.atom _ val) => val.trimAscii.toString
  | some head@(.ident ..) => head.getId.toString
  | _ => stx.getKind.toString

/-- Prints `{"allowed": true}`, or the first construct the submission may not use and where it
is. `construct` is null when the file could not be parsed. -/
private unsafe def check (path : String) : IO Unit := do
  initSearchPath (← findSysroot)
  let input ← IO.FS.readFile path
  let inputCtx := Parser.mkInputContext input path
  let reject (stx? : Option Syntax) : IO Unit := do
    let pos := inputCtx.fileMap.toPosition ((stx?.bind (·.getPos?)).getD 0)
    IO.println <| Json.compress <| Json.mkObj [("allowed", false),
      ("construct", toJson (stx?.map describe)), ("line", pos.line), ("column", pos.column)]
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  -- runs the initializers of the trusted imported modules only, as `lean` does for the submission
  enableInitializersExecution
  let (env, messages) ← Elab.processHeader header {} messages inputCtx
  if messages.hasErrors then return ← reject none
  let ctx : Elab.Command.Context :=
    { fileName := path, fileMap := inputCtx.fileMap, snap? := none, cancelTk? := none }
  let mut parserState := parserState
  let mut state := Elab.Command.mkState env messages {}
  repeat
    let scope := state.scopes.head!
    let pmctx : Parser.ParserModuleContext :=
      { env := state.env, options := scope.opts, currNamespace := scope.currNamespace,
        openDecls := scope.openDecls }
    let (cmd, next, messages) := Parser.parseCommand inputCtx pmctx parserState state.messages
    parserState := next
    if messages.hasErrors then return ← reject none
    if let some bad := disallowedIn cmd then return ← reject bad
    if cmd.isOfKind ``Parser.Command.eoi then break
    if scopeCommands.contains cmd.getKind then
      match ← ((Elab.Command.elabCommand cmd).run ctx |>.run state).toBaseIO with
      | .ok ((), s) => state := s
      | .error _ => return ← reject none
  IO.println <| Json.compress <| Json.mkObj [("allowed", true)]

public def main (args : List String) : IO Unit := do
  match args with
  | ["export", mod, target] => exportModule mod target
  | ["check", source] => unsafe check source
  | "inspect" :: challenge :: solution :: target :: levelTheorems =>
    inspect challenge solution target levelTheorems
  | _ => throw (IO.userError
      "expected: export MODULE THEOREM | check SOURCE | inspect CHALLENGE SOLUTION THEOREM [LEVEL_THEOREM...]")
