import DistillMathlib.Survey

/-!
`survey <source folder> <module> <output.json>` surveys one file. `survey.py` runs it for each file in
its own process, so that a crash or a loop only loses that file.
-/

open Lean DistillMathlib.Survey

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  match args with
  | [root, module, output] =>
    let library := Library.of (← importModules #[{ module := `DistillMathlib }] {} (loadExts := true))
    -- Each import needs this again.
    enableInitializersExecution
    let name := module.toName
    let report ← surveyFile (modToFilePath root name "lean") name library
    IO.FS.writeFile output (toJson report).compress
  | _ => IO.eprintln "see survey.py"; return 2
  return 0
