import Lean

/-!
# Looking a declaration up

Lean checks the proofs of a file at the same time, and each goes on when the ones above it are not done. `Environment.find?` and `getConstInfo` give
all of a declaration, so for a theorem they wait until its proof is done. One such question about the theorem above, and the file is checked one proof
after the other.

So whatever reads English (`Core` and `English`) asks one of these. `Tests/ProofsAtOnce.lean` checks that nobody waits.
-/

namespace Distill.Core

open Lean

/-- What a declaration says: its type. Known as soon as its statement has been read. -/
def saidBy? (env : Environment) (name : Name) : Option ConstantVal := env.findConstVal? name

/-- All of a declaration that is not a theorem. Nobody needs the proof of a theorem to read or write a sentence. -/
def definedAs? (env : Environment) (name : Name) : Option ConstantInfo := do
  let info ← env.findAsync? name
  guard (info.kind != .thm)
  return info.toConstantInfo

/-- Whether a declaration is a theorem -/
def isTheorem (env : Environment) (name : Name) : Bool := (env.findAsync? name).any (·.kind == .thm)

/-- What the author has declared in this file so far. `Environment.constants` has it, too, but only once every proof is done. -/
def declaredHere (env : Environment) : Array Name :=
  (declRangeExt.toPersistentEnvExtension.getState (asyncMode := .local) env).foldl (init := #[]) fun names name _ => names.push name

end Distill.Core
