import DistillMathlib.Survey

/-!
`survey <source folder> <module> <output.json> [<names.json>]` surveys one file, and
`survey names <names.json>` writes the names of `DistillMathlib`. `survey.py` runs these, each file in
its own process, so that a crash or a loop only loses that file.
-/

open Lean DistillMathlib.Survey

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  match args with
  | ["names", output] =>
    let env ← importModules #[{ module := `DistillMathlib }] {} (loadExts := true)
    IO.FS.writeFile output (toJson (Names.of env)).compress
  | root :: module :: output :: rest =>
    let names ← match rest with
      | [] => pure default
      | file :: _ => IO.ofExcept <| (Json.parse (← IO.FS.readFile file)).bind (fromJson? (α := Names))
    let name := module.toName
    let report ← surveyFile (modToFilePath root name "lean") name names
    IO.FS.writeFile output (toJson report).compress
  | _ => IO.eprintln "see survey.py"; return 2
  return 0
