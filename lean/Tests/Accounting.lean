import Distill

/-!
# Everything that a document claims counts

The documents in `tests/review` are those of an independent review, and more like them. In each of
`unverified`, something is not checked, and most of them have it where Distill shows nothing: in a private
theorem, an instance, an example, a macro. `refused` has statements that
Distill once took for something else, and errors beside what is right. `verified` has the same kinds of things done right.
-/

namespace Distill.Tests.Accounting

open Lean Distill Distill.Core

private unsafe def accountsUnsafe : IO (Array (String × Bool × Accounting)) := do
  let env ← importDistill
  let imported ← IO.mkRef ({} : Imported)
  let mut out := #[]
  for (dir, expected) in [("unverified", false), ("refused", false), ("verified", true)] do
    let dir := System.FilePath.mk s!"../tests/review/{dir}"
    for file in ← dir.readDir do
      let inspection ← (← checkFile env file.path (some imported)).inspection
      out := out.push (file.fileName, expected, inspection.accounting)
  return out

@[implemented_by accountsUnsafe]
private opaque accounts : IO (Array (String × Bool × Accounting))

#eval show IO Unit from do
  let all ← accounts
  unless all.size ≥ 25 do throw <| IO.userError s!"only {all.size} documents"
  for (file, expected, account) in all do
    unless account.isComplete do throw <| IO.userError s!"{file}: not everything was found"
    unless account.isVerified == expected do
      throw <| IO.userError s!"{file}: isVerified is {account.isVerified}: {repr account.unchecked}"
    unless expected || !account.unchecked.isEmpty do throw <| IO.userError s!"{file}: nothing says why"

/-- Only infotrees, as from a tool that does not know the commands of the document: nothing is known. -/
example : (default : DocumentInspection).accounting.isVerified = false := rfl
example : ({ declarations := #[], semanticTokens := #[], lines := #[] } : DocumentInspection).accounting.isVerified = false := rfl

end Distill.Tests.Accounting
