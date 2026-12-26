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

syntax "conjecture " str : command
macro "hint! " n:num : command => `(#eval $n)

run_cmd expectWords ["conjecture", "hint!"] ["ident", "The", "by", "a", "Let"]

end Distill.Tests.CommandWords
