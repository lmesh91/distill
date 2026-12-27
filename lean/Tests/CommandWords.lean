import Distill

/-!
# What a command can start with

The page takes text between the declarations for a comment, unless a command starts with its first word. What starts one is what Lean says in this
file, so that an author can have commands of their own.
-/

namespace Distill.Tests.CommandWords

open Lean Elab Command Distill

private def expectWords (expected unexpected : List String) : CommandElabM Unit := do
  let words := commandWordsOf (← getEnv)
  for word in expected do unless words.contains word do throwError "'{word}' starts a command"
  for word in unexpected do if words.contains word then throwError "'{word}' starts no command"

run_cmd expectWords ["theorem", "def", "@[", "private", "distill", "#check", "/--", "open", "notation"] ["ident", "The", "by", "a", "Let", "conjecture", "hint!"]

-- The page has these words from the start: see `src/lib/lean/commandWords.ts`.
open Distill.English in
run_cmd do
  let file ← IO.FS.readFile "../src/lib/lean/commandWords.ts"
  let known := ((((file.splitOn "OF_LEAN = `")[1]?.getD "").splitOn "`")[0]?.getD "").split Char.isWhitespace |>.toList.map (·.toString) |>.filter (· != "")
  let words := (commandWordsOf (← getEnv)).qsort (· < ·) |>.toList
  unless known == words do throwError "`OF_LEAN` in src/lib/lean/commandWords.ts has to be\n{" ".intercalate words}"

syntax "conjecture " str : command
macro "hint! " n:num : command => `(#eval $n)

run_cmd expectWords ["conjecture", "hint!"] ["ident", "The", "by", "a", "Let"]

-- What is only a command in a part of the file is one, too.
run_cmd do
  let source := "namespace Foo\nscoped syntax \"lookup \" term : command\nend Foo\ndef x := 1\n"
  let cs := { Command.mkState (← getEnv) {} (Elab.async.set {} true) with infoState := { enabled := true } }
  let input := Parser.mkInputContext source "words.lean"
  let checked ← IO.processCommandsIncrementally input {} cs none
  let document ← ({} : TranslatedDocument).update (CheckedCommand.allFrom input.fileMap checked.initialSnap)
  for word in ["lookup", "theorem"] do
    unless document.inspection.commandWords.contains word do throwError "'{word}' starts a command in a part of the file"

end Distill.Tests.CommandWords
