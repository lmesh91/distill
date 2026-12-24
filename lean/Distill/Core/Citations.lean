import Distill.Core.Document

/-!
# How theorems are cited

A theorem with a name is cited by it: "by the triangle inequality". Most theorems have no name, and a
mathematician says what they say, or does not mention them at all:

    distill fact IsClosed.inter "the intersection of two closed sets is closed"
    distill obvious mul_one le_max_left

The first is said as "…, as the intersection of two closed sets is closed." Formulas in it are LaTeX
between dollar signs. The second kind is never cited, though the facts that it is used with are.
A class such as `DecidableEq`, which only Lean needs, can be obvious, too.
-/

namespace Distill.Core

open Lean Elab Command

initialize citedFactExt : SimpleScopedEnvExtension (Name × String) (NameMap String) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun m (n, s) => m.insert n s }

initialize obviousExt : SimpleScopedEnvExtension Name NameSet ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun s n => s.insert n }

/-- What a theorem says in a few words, if a library says that. -/
def citedFact? (env : Environment) (declName : Name) : Option String :=
  (citedFactExt.getState env).find? declName

/-- Whether a theorem is too simple to be mentioned. -/
def isObvious (env : Environment) (declName : Name) : Bool :=
  (obviousExt.getState env).contains declName

/-- The words and formulas of a cited fact. -/
def factText (sentence : String) : RichText :=
  ((sentence.splitOn "$").toArray.mapIdx fun i s =>
    if i % 2 == 0 then TextPart.text s else TextPart.math s (some s)).filter fun
      | .text s => !s.isEmpty
      | _ => true

/-- Say what a theorem says: `distill fact IsClosed.inter "the intersection of two closed sets is closed"`. -/
syntax (name := factCmd) (docComment)? "distill " &"fact " ident+ str : command

@[command_elab factCmd] def elabFactCmd : CommandElab := fun stx => do
  let some sentence := stx[4].isStrLit? | throwUnsupportedSyntax
  for name in stx[3].getArgs do
    citedFactExt.add (← liftCoreM (realizeGlobalConstNoOverloadWithInfo name), sentence)

/-- Say that theorems need not be mentioned: `distill obvious mul_one le_max_left`. -/
syntax (name := obviousCmd) (docComment)? "distill " &"obvious " ident+ : command

@[command_elab obviousCmd] def elabObviousCmd : CommandElab := fun stx => do
  for name in stx[3].getArgs do
    obviousExt.add (← liftCoreM (realizeGlobalConstNoOverloadWithInfo name))

end Distill.Core
