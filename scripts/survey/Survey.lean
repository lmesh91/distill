import Survey.Library
import Survey.Sentences

open Lean Survey Distill Distill.Core

unsafe def main (args : List String) : IO UInt32 := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Distill }] {} (loadExts := true)
  if args.head? == some "sentences" then
    let dir : System.FilePath := "../scripts/survey/corpus"
    enableInitializersExecution
    let state ← prepare env (dir / "Preliminaries.lean")
    let fs := if args.length > 1 then args.drop 1 else ((← dir.readDir).toList.map (·.fileName)).filter (·.endsWith ".txt")
    for f in fs do
      let (s, p) ← checkCorpus state (dir / f)
      let show_ : Outcome → String
        | .understood => "ok     "
        | .unread => "unread "
        | .failed w => s!"FAILED {shorten w}\n   "
        | .misread w => s!"MISREAD {shorten w}\n   "
      for r in s do IO.println s!"{r.line} {show_ r.outcome} {r.text}"
      for r in p do IO.println s!"{r.line} PROOF {shorten r.theorem_ 60}\n    statement {show_ r.statement}\n   proof {show_ r.proof} {r.sentences} sentences, unread {r.unread}"
    return 0
  let root := (← findSysroot) / "src" / "lean"
  let files := if args.length > 1 then (args.drop 1).toArray else libraryFiles
  for f in files do
    let r ← surveyFile env root f
    let thms := r.entries.filter (·.isTheorem)
    IO.println s!"{f}: {thms.size} theorems, compiles {(thms.filter (·.compiles)).size}, found {(thms.filter (·.found)).size}, explained {(thms.filter (·.explained)).size}, reads {(thms.filter fun e => e.explained && e.stepsRead && e.headerReads).size}, others {r.entries.size - thms.size}, found {(r.entries.filter fun e => !e.isTheorem && e.found).size}, read {(r.entries.filter fun e => !e.isTheorem && e.headerReads).size}; {r.elabMs} {r.translateMs} ms"
  return 0
