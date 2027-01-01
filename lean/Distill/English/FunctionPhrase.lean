import Lean

/-!
# The words that define a function

"f : ℤ → ℤ by f(n) = n + 1" can only define something if it says the value at every argument, once. So `f` is applied to new
variables, and to nothing else: with a `k` that is known, "f(n + k) = n" is a claim about `f`, which can be supposed.

Statements read these words as well as proofs (`Functions.lean`), and they do not need what a proof needs.
-/

namespace Distill.English

open Lean

/-- What a definition such as "f : ℤ → ℤ be the function given by f(n) = 2 * n" says. -/
structure FunctionPhrase where
  name : Ident
  type : Syntax
  /-- `f(n) = 2 * n` -/
  equation : Term
  /-- `n` -/
  arguments : Array Ident

/-- The variables that a function is applied to: `n` in `(n)`, `m` and `n` in `(m, n)`, and nothing in `(n + 1)`. -/
private partial def variablesIn? (stx : Syntax) : Option (Array Ident) :=
  if stx.isIdent then some #[⟨stx⟩]
  else if stx.isOfKind choiceKind then variablesIn? stx[0]
  else if stx.isOfKind ``Lean.Parser.Term.paren then variablesIn? stx[1]
  else if stx.isOfKind ``Lean.Parser.Term.tuple then
    (stx[1][0].getArgs ++ stx[1][2].getSepArgs).foldlM (init := #[]) fun xs part => return xs ++ (← variablesIn? part)
  else none

/-- Read a `distill_function`. `isKnown` says which names stand for something already. -/
def readFunctionPhrase [Monad m] [MonadError m] (phrase : Syntax) (isKnown : Name → Bool) : m FunctionPhrase := do
  let parts := phrase.getArgs.flatMap fun s => if s.isOfKind groupKind then s.getArgs else #[s]
  let some i := parts.findIdx? fun s => (s matches .atom ..) && s.getAtomVal.trimAscii.toString == ":"
    | throwErrorAt phrase "say what kind of function this is"
  let name := parts[i - 1]!
  let equation : Term := ⟨phrase[phrase.getNumArgs - 2]!⟩
  let `($left = $right) := equation | throwErrorAt equation "say what the values of the function are with an equation"
  -- `f n` or `f(n)`
  let applied? : Option (Syntax × Array Syntax) := match left with
    | `($f:ident $given*) => some (f.raw, given.map (·.raw))
    | _ => if left.raw.isOfKind `Distill.English.fnAppNoSpace then
        some (left.raw[0], ((left.raw.getArgs.find? (·.isOfKind nullKind)).getD .missing).getSepArgs) else none
  let some (f, given) := applied? | throwErrorAt left "say what {name} is for any argument, as in '{name}(x) = …'"
  if f.getId != name.getId then throwErrorAt f "this has to say what {name} is for any argument, as in '{name}(x) = …'"
  let mut arguments : Array Ident := #[]
  for part in given do
    let some xs := variablesIn? part | throwErrorAt part "a definition says what {name} is at a variable, as in \
      '{name}(x) = …'. If this is something that you know about {name}, write 'Suppose that …'"
    for x in xs do
      if isKnown x.getId || x.getId == name.getId then throwErrorAt x "'{x}' stands for something already, so this \
        does not say what {name} is for any argument. Use a new variable"
      if arguments.any (·.getId == x.getId) then throwErrorAt x "'{x}' is there twice, so this does not say what {name} is for any argument"
      arguments := arguments.push x
  if let some x := phrase[phrase.getNumArgs - 1].find? (·.isIdent) then
    let some i := arguments.findIdx? (·.getId == x.getId) | throwErrorAt x "{name} is not applied to '{x}'"
    arguments := arguments.set! i ⟨x⟩
  if let some again := right.raw.find? fun s => s.isIdent && s.getId.getRoot == name.getId then
    throwErrorAt again "this uses {name} to define it"
  return { name := ⟨name⟩, type := parts[i + 1]!, equation, arguments }

end Distill.English
