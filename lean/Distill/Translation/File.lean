import Lean.Elab.Frontend
import Lean.Util.Path
import Distill.Translation.Document

/-!
# Translating a file outside the editor

`checkFile` lets Lean check a file and gives its commands in the same form as the editor has them, so
`TranslatedDocument.update` translates both.

Distill's own names, notation and methods live in the environment that it translates in. There are two
ways to have them there:

- An ordinary file is checked as if it began with `import Distill`.
- A file that `Distill` itself imports, such as one of Lean's library, would clash with its own names
  then. It is checked against its own imports, and translated in the environment that imports
  `Distill`. That environment has the same definitions, since the file is part of it.
-/

open Lean Elab Distill.Core

namespace Distill

/-- The commands of a document that Lean has finished, starting with `first`. -/
partial def CheckedCommand.allFrom (text : FileMap) (first : Language.Lean.CommandParsedSnapshot) :
    Array CheckedCommand :=
  go first #[]
where
  go (snap : Language.Lean.CommandParsedSnapshot) (done : Array CheckedCommand) :=
    let done := done.push (.of text snap.stx snap.elabSnap.resultSnap.get.cmdState)
    match snap.nextCmdSnap? with
    | some next => go next.get done
    | none => done

/-- A file that Lean has checked. -/
structure CheckedFile where
  commands : Array CheckedCommand
  messages : MessageLog
  text : FileMap
  /-- Where the imports end. -/
  start : String.Pos.Raw
  /-- What the file imports. -/
  imported : Environment
  /-- What the kernel is given the constants of the file on top of -/
  base : Environment := imported

/-- `env`, but with what `ctx` has opened. -/
private def withScopes (env : Environment) (ctx : CommandContextInfo) : BaseIO Environment := do
  let mut spaces := ctx.openDecls.filterMap fun
    | .simple ns _ => some ns
    | .explicit .. => none
  let mut ns := ctx.currNamespace
  while !ns.isAnonymous do
    spaces := ns :: spaces
    ns := ns.getPrefix
  let mut env := env
  for ext in ← scopedEnvExtensionsRef.get do
    for space in spaces do env := ext.activateScoped env space
  return env

private partial def treeIn (env : Environment) : InfoTree → BaseIO InfoTree
  | .context (.commandCtx info) t => do
    let env' ← withScopes env info
    return .context (.commandCtx { info with env := env' }) (← treeIn env t)
  | .context ctx t => return .context ctx (← treeIn env t)
  | .node info children => return .node info (← children.mapM (treeIn env))
  | .hole id => return .hole id

/-- `env` with what Lean added to `checked` for the proofs in a file, such as the function behind a `match`. A compiled file keeps
these to itself. They were checked just now, with the file. -/
private def withPrivateParts (env checked : Environment) : Environment :=
  checked.constants.foldStage2 (fun env name info =>
    if (env.find? name).isSome then env else
      let decl? : Option Declaration := match info with
        | .thmInfo v => some (.thmDecl v)
        | .defnInfo v => some (.defnDecl v)
        | .opaqueInfo v => some (.opaqueDecl v)
        | _ => none
      match decl? with
      | some decl => (env.addDeclCore 0 0 decl none (doCheck := false)).toOption.getD env
      | none => env) env

/-- `env` with the notation of the namespaces that are open after the command `c` -/
private def withOpenScopes (env : Environment) (c : CheckedCommand) : BaseIO Environment := do
  let some scope := c.state.scopes.head? | return env
  let spaces := scope.openDecls.filterMap fun | .simple ns _ => some ns | _ => none
  let rec inside : Name → List Name
    | .anonymous => []
    | ns@(.str up _) | ns@(.num up _) => ns :: inside up
  return (← scopedEnvExtensionsRef.get).foldl (init := env) fun env ext => (inside scope.currNamespace ++ spaces).foldl (init := env) fun env ns => ext.activateScoped env ns

/-- The command with `env` in place of the environment that it was checked in. -/
private def CheckedCommand.inEnvironment (env : Environment) (c : CheckedCommand) :
    BaseIO CheckedCommand := do
  let env ← withOpenScopes env c
  let infoState := c.state.infoState.substituteLazy.get
  let trees ← infoState.trees.mapM (treeIn env)
  return { c with state := { c.state with env, infoState := { infoState with trees } } }

/-- The environment that imports `Distill`, to be given to `checkFile`. -/
unsafe def importDistill (modules : Array Name := #[`Distill]) : IO Environment := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  importModules (modules.map ({ module := · })) {} (loadExts := true)

/-- What a file with this text imports, in its order: for notation and instances, the last one wins. -/
def importsIn (source : String) : IO (Array Name) := do
  let (header, _, _) ← Parser.parseHeader (Parser.mkInputContext source "")
  let modules := (HeaderSyntax.imports header).map (·.module) |>.filter (· != `Init)
  return if modules == #[`Distill] then #[] else modules

/-- What the file at `path` imports. Nothing if it cannot be read, or only once, as what another program writes. -/
def importsOf (path : System.FilePath) : IO (Array Name) := do
  importsIn (← try if (← path.metadata).type == .file then IO.FS.readFile path else return #[] catch _ => return #[])

/-- The environment for files that import `modules`, to be given to `checkFile`. It has all of these at once: a second environment takes long, and 2 GB,
since the files of the first one are already where Lean wants to have those of the second. -/
unsafe def importFor (modules : Array Name) : IO Environment := do
  -- What cannot be imported is said of the file that asks for it.
  try importDistill (if modules.contains `Distill then modules else modules.push `Distill) catch _ => importDistill

/-- The module of `env` that the file at `path` is the source of. -/
private def importedModule? (env : Environment) (path : System.FilePath) : IO (Option Name) := do
  -- Lake builds the files of a package in `.lake/build/lib/lean` beside them. It only says where the sources are to what runs in `lake env`.
  let packages := (← searchPathRef.get).filterMap fun built =>
    if (built.components.drop (built.components.length - 4)) == [".lake", "build", "lib", "lean"] then built.parent.bind (·.parent) |>.bind (·.parent) |>.bind (·.parent) else none
  let roots := packages ++ (← getSrcSearchPath) ++ [(← findSysroot) / "src" / "lean"]
  roots.findSomeM? fun root => do
    let module? ← searchModuleNameOfFileName path [root]
    return module?.filter env.header.moduleNames.contains

/-- What files have imported besides `Distill`, by the names. An environment takes up to 2 GB, and is never given back. -/
abbrev Imported := Std.HashMap (List Name) Environment

/-- Let Lean check the file at `path`. `distillEnv` comes from `importDistill`. Files with the same imports share what they import if they are
given the same `imported`. Whoever has read the file already gives its text as `source?`, since there can be something else in it now. -/
unsafe def checkFile (distillEnv : Environment) (path : System.FilePath) (imported? : Option (IO.Ref Imported) := none) (source? : Option String := none) :
    IO CheckedFile := do
  let source ← match source? with
    | some source => pure source
    | none => IO.FS.readFile path
  let distillModule? ← importedModule? distillEnv path
  let module := distillModule?.getD `_file
  let input := Parser.mkInputContext source path.toString
  let (header, parserState, messages) ← Parser.parseHeader input
  -- The options that Lean's own build uses.
  let opts := Elab.async.set {} false
  let opts := opts.setBool `linter.all false |>.setBool `interpreter.prefer_native false
  let imports := HeaderSyntax.imports header
  -- Each import turns this off again.
  enableInitializersExecution
  let (env, messages) ←
    if distillModule?.isSome then
      processHeader header opts messages input (mainModule := module)
    else if imports.all (distillEnv.header.moduleNames.contains ·.module) then
      -- Nothing is missing, and importing everything again takes long and a lot of memory.
      pure (distillEnv.setMainModule module, messages)
    else if let some env := (← imported?.mapM (·.get)).bind (·[(imports.map (·.module)).toList]?) then
      pure (env.setMainModule module, messages)
    else
      -- Distill does not use Lean's module system, so a file that imports it cannot either.
      processHeaderCore (HeaderSyntax.startPos header) (imports.push { module := `Distill }) (isModule := false)
        opts messages input (mainModule := module)
  if let some m := messages.toArray.find? (·.severity == .error) then
    throw <| IO.userError s!"{path}: cannot import what the file needs: {← m.data.toString}"
  let isShared := distillModule?.isNone && !imports.all (distillEnv.header.moduleNames.contains ·.module)
  if isShared then if let some imported := imported? then imported.modify (·.insert (imports.map (·.module)).toList env)
  let state := { Command.mkState env messages opts with infoState := { enabled := true } }
  let checked ← IO.processCommandsIncrementally input parserState state none
  let commands := CheckedCommand.allFrom input.fileMap checked.initialSnap
  let commands ←
    if distillModule?.isSome then
      let env := withPrivateParts (distillEnv.setMainModule module) checked.commandState.env
      commands.mapM (·.inEnvironment env)
    else pure commands
  return { commands, messages := checked.commandState.messages, text := input.fileMap, start := parserState.pos, imported := env
           -- A file of the library is translated in an environment that has the file already, with all that Lean's build has checked.
           base := if distillModule?.isSome then distillEnv else env }

/-- What the editor would show for the file. With `isOnlyChecked`, it says what each theorem means and whether it is proved, and nothing to read. -/
def CheckedFile.inspection (file : CheckedFile) (isOnlyChecked := false) : IO DocumentInspection :=
  return (← ({} : TranslatedDocument).update file.commands (start? := file.start) (first? := file.imported) (base? := file.base) (isOnlyChecked := isOnlyChecked)).inspection

end Distill
