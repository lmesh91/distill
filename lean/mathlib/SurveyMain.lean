import DistillMathlib.Survey

/-!
`lake exe survey <source folder> <module> <output.json>` surveys one file. `survey.py` runs it on
many of them, each in its own process, so that a crash or a loop only loses that file.
-/

open Lean DistillMathlib.Survey

unsafe def main (args : List String) : IO UInt32 := do
  let [root, module, output] := args
    | IO.eprintln "usage: survey <source folder> <module> <output.json>"; return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let name := module.toName
  let report ← surveyFile (modToFilePath root name "lean") name
  IO.FS.writeFile output (toJson report).compress
  return 0
