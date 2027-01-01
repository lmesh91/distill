import Lean

/-!
# What a formula is told about where it stands

Lean reads a formula by itself, and does not know the sentence around it. Some of what it means depends on that: which names the statement introduces,
which letters are propositions, and whether it is a step of a proof. All of this is in one record, `Around`. Whoever reads a sentence says what is
around it (`around`), and whatever reads a formula asks here (`getAround`). Nothing else carries names from one part of Distill to another.

`English/Statement.lean` fills it for a statement, `English/Tactics.lean` for a sentence of a proof.
-/

namespace Distill.Core

open Lean

/-- What a formula can ask about the sentence, the statement and the proof that it is in -/
structure Around where
  /-- This is English, where `ak` can be a product. In the header of a Lean theorem, a name that is not known stands for any object, and has to go on
  doing so. -/
  isOnPaper : Bool := false
  /-- This is a sentence of a proof, and not of a statement. -/
  isInProof : Bool := false
  /-- The objects that the statement is about: "Let n ∈ ℕ", and not the `n` of "for all n" -/
  given : Array Name := #[]
  /-- Every name that a phrase of the statement introduces. Any other one is there because Lean has added it. -/
  introduced : Array Name := #[]
  /-- The letters that the statement uses as propositions -/
  propositions : Array Name := #[]
  /-- The sets that the claims around this introduce, as in "for every set A, …" -/
  sets : Array Name := #[]
  /-- What a step in Lean introduces somewhere in this proof -/
  namedInLean : Array Name := #[]
  /-- The kinds of numbers that the goal of this sentence is about -/
  kindsInGoal : Array Name := #[]
  /-- One more than the number of things that are known where this is read, or 0 in a statement -/
  knownBefore : Nat := 0
  /-- The names that the claims around this introduce, sets or not -/
  bound : Array Name := #[]
  deriving Inhabited, BEq

/-- Lean hands on options to everything that it runs, also in another thread, and nothing else. An option can be syntax, so names stay names. -/
register_option distill.around : Bool := { defValue := false, descr := "(internal) what a formula is told about where it stands" }

private def Around.toSyntax (a : Around) : Syntax :=
  let names (xs : Array Name) := mkNullNode (xs.map (mkIdent ·))
  let flag (b : Bool) := names (if b then #[`yes] else #[])
  mkNullNode #[flag a.isOnPaper, flag a.isInProof, names a.given, names a.introduced, names a.propositions, names a.sets, names a.namedInLean,
    names a.kindsInGoal, Syntax.mkNumLit (toString a.knownBefore), names a.bound]

private def Around.ofSyntax (stx : Syntax) : Around :=
  let names (i : Nat) := stx[i].getArgs.map (·.getId)
  { isOnPaper := !(names 0).isEmpty, isInProof := !(names 1).isEmpty, given := names 2, introduced := names 3, propositions := names 4, sets := names 5,
    namedInLean := names 6, kindsInGoal := names 7, knownBefore := stx[8].isNatLit?.getD 0, bound := names 9 }

def aroundIn (options : Options) : Around := match options.find? distill.around.name with
  | some (.ofSyntax stx) => .ofSyntax stx
  | _ => {}

def getAround [Monad m] [MonadOptions m] : m Around := return aroundIn (← getOptions)

def Around.set (options : Options) (change : Around → Around) : Options :=
  options.insert distill.around.name (.ofSyntax (change (aroundIn options)).toSyntax)

/-- Read something where this has changed. -/
def around [MonadWithOptions m] (change : Around → Around) (read : m α) : m α := withOptions (Around.set · change) read

/-- What a document says above a proof, as a number. 0 is for a place that does not know, and nothing is kept there. -/
register_option distill.above : Nat := { defValue := 0, descr := "(internal) what the document defines above this proof" }

end Distill.Core
