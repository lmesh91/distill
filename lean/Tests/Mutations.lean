import Distill
import Distill.Core.SameTheorem
import Tests.Changes

/-!
# Small changes are noticed

The checks that keep a translation honest are only worth something if they fail when it is wrong. So each theorem and
definition here is changed in one place, in every way that this file knows: another variable, another order of the
quantifiers, an assumption less, another operation or number, another kind of numbers, another visibility. Each check has to
tell the changed one from the original.
-/

namespace Distill.Tests.Mutations

open Lean Meta Elab Command Distill Distill.Core Distill.Informalize Distill.English

/-- The text that Lean gives for a statement, with everything in it. -/
private def textOf (e : Expr) : MetaM String :=
  withOptions (fun o => allArguments o |>.setBool `pp.universes true |>.setBool `pp.piBinderTypes true
    |>.setBool `pp.binderTypes true |>.setBool `pp.letVarTypes true) do return (← ppExpr e).pretty 100000

/-- Lean reads this text as that statement, and Distill would show it. -/
private def isAccepted (name : Name) (type : Expr) (text : String) : MetaM Bool :=
  return (← Faithful.statement? name type s!"theorem _root_.{privateToUserName name} : {text} :=").isSome

/-- Theorems that are not the same if two of their variables change places. -/
private def theorems : List Name := [``Nat.sub_lt_of_lt, ``Nat.add_lt_of_lt_sub, ``Nat.lt_of_lt_of_le, ``Nat.div_lt_of_lt_mul,
  ``Nat.exists_eq_add_of_lt, ``Nat.pow_lt_pow_left, ``Nat.mod_lt, ``Nat.add_mul_div_left, ``List.length_append,
  ``Nat.sub_add_cancel, ``Nat.lt_irrefl, ``List.map_append]

private theorem exists_forall (f : Nat → Nat) (_ : ∃ n : Nat, ∀ m : Nat, f m < n) : ∀ m : Nat, ∃ n : Nat, f m < n + 1 :=
  fun m => ⟨f m, Nat.lt_succ_self _⟩

run_cmd liftTermElabM do
  let env ← getEnv
  let mut wrong := #[]
  let mut counts : Std.HashMap String Nat := {}
  for name in ``exists_forall :: theorems do
    let some info := env.find? name | throwError "there is no {name}"
    -- An arrow has no name for the assumption.
    let rec unnamed (e : Expr) : Expr := match e with
      | .forallE x t b i => .forallE (if b.hasLooseBVar 0 then x else .anonymous) t (unnamed b) i
      | e => e
    let info := { info.toConstantVal with type := unnamed info.type }
    unless ← isAccepted name info.type (← textOf info.type) do wrong := wrong.push s!"{name} is not itself: {← textOf info.type}"
    for (what, changed) in changes info.type do
      if changed.eqv info.type && what != "visibility" then continue
      unless ← (try check changed; pure true catch _ => pure false) do continue
      counts := counts.alter what fun n? => some (n?.getD 0 + 1)
      if what != "visibility" && meaningOf? env .anonymous changed == meaningOf? env .anonymous info.type then
        wrong := wrong.push s!"[{what}] {name} means the same as {← ppExpr changed}"
      if ← isAccepted name info.type (← textOf changed) then
        wrong := wrong.push s!"[{what}] {name} is shown as {← ppExpr changed}"
      if ["number", "operation", "assumption"].contains what then
        if ← withNewMCtxDepth <| sameTheorem info.type changed then
          wrong := wrong.push s!"[{what}] {name} counts as {← ppExpr changed}"
  for what in ["variable", "operation", "number", "assumption", "visibility", "order"] do
    if counts.getD what 0 < 3 then wrong := wrong.push s!"only {counts.getD what 0} changes of the kind '{what}' were tried"
  unless wrong.isEmpty do throwError "{counts.toList}\n{"\n".intercalate wrong.toList}"

/-! ## Definitions

The text of a definition is read where the definition was made. What is changed is the text. -/

/-- Whether `after` could be shown as the Lean of `before`. `context` is there when `before` is declared, and `context'`
when `after` is read. -/
private def couldStandFor (context before after : String) (context' : String := context) : CommandElabM Bool := do
  let saved ← get
  try
    let run (source : String) : CommandElabM Unit := do
      let input := Parser.mkInputContext source "mutation.lean"
      let s ← IO.processCommands input {} { ← get with messages := {} }
      if s.commandState.messages.hasErrors then
        throwError "{source}\n{← s.commandState.messages.toList.mapM (·.data.toString)}"
      set s.commandState
    let start ← get
    run context
    let env ← getEnv
    let there ← if context == context' then pure env else do
      set start
      run context'
      let env' ← getEnv
      set { ← get with env }
      pure env'
    run before
    return (← Faithful.declaration? there `Distill.Tests.Mutations.it after fun _ => true).isSome
  finally set saved

run_cmd do
  let mut wrong := #[]
  for (what, context, before, after, context') in ([
      ("itself", "", "def it (n : Nat) : Nat := n + 1", "def it (n : Nat) : Nat := n + 1", ""),
      ("another name of a variable", "", "def it (n : Nat) : Nat := n + 1", "def it (k : Nat) : Nat := k + 1", ""),
      ("value", "", "def it (n : Nat) : Nat := n + 1", "def it (n : Nat) : Nat := n + 2", ""),
      ("claim", "", "def it (_ : Nat) : Prop := (1 : Int) - 2 = 0", "def it (_ : Nat) : Prop := 1 - 2 = 0", ""),
      ("space in a text", "", "def it : String := \"a  b\"", "def it : String := \"a b\"", ""),
      ("variable", "", "def it (n _m : Nat) : Nat := n", "def it (_n m : Nat) : Nat := m", ""),
      ("numbers", "", "def it (n : Nat) : Prop := n - 1 = 0", "def it (n : Int) : Prop := n - 1 = 0", ""),
      ("conversion", "", "def it (a b : Nat) : Int := (a : Int) - b", "def it (a b : Nat) : Int := (a - b : Nat)", ""),
      ("visibility", "", "def it (n : Nat) (_ : n = n) : Nat := 0", "def it {n : Nat} (_ : n = n) : Nat := 0", ""),
      ("universe", "", "def it (α : Type u) : Type u := α", "def it (α : Type) : Type := α", ""),
      ("two universes", "", "def it (α : Type u) (_ : Type v) : Type u := α", "def it (α : Type u) (_ : Type u) : Type u := α", ""),
      ("documentation", "", "/-- One. -/\ndef it : Nat := 1", "def it : Nat := 1", ""),
      ("protection", "", "protected def it : Nat := 1", "def it : Nat := 1", ""),
      ("constructor", "", "inductive it | a (n : Nat)", "inductive it | a (n : Int)", ""),
      ("field", "", "structure it where\n  a : Nat", "structure it where\n  a : Int", ""),
      ("another default", "", "def it (n : Nat := 1) : Nat := n", "def it (n : Nat := 2) : Nat := n", ""),
      ("no default", "", "def it (n : Nat := 1) : Nat := n", "def it (n : Nat) : Nat := n", ""),
      ("a new default", "", "def it (n : Nat) : Nat := n", "def it (n : Nat := 1) : Nat := n", ""),
      ("another default before others", "", "def it (n : Nat := 1) (x : Nat) : Nat := n + x", "def it (n : Nat := 2) (x : Nat) : Nat := n + x", ""),
      ("another default after others", "", "def it (x : Nat) (n : Nat := 1) : Nat := x + n", "def it (x : Nat) (n : Nat := 2) : Nat := x + n", ""),
      ("another tactic for an argument", "", "def it (n : Nat) (_ : n = n := by rfl) : Nat := n", "def it (n : Nat) (_ : n = n := by simp) : Nat := n", ""),
      ("a definition inside of it", "", "def it : Nat := go 1\nwhere go (n : Nat) : Nat := n + 1", "def it : Nat := go 1\nwhere go (n : Nat) : Nat := n + 2", ""),
      ("a case of it", "", "def it : Nat → Nat | 0 => 1 | n + 1 => n", "def it : Nat → Nat | 0 => 2 | n + 1 => n", ""),
      ("itself", "", "def it : Nat → Nat | 0 => 1 | n + 1 => it n + 1", "def it : Nat → Nat | 0 => 1 | n + 1 => it n + 1", ""),
      ("default of an argument's argument", "", "def it (f : (n : Nat := 1) → Nat) : Nat := f", "def it (f : (n : Nat := 2) → Nat) : Nat := f 1", ""),
      ("default of a field", "", "structure it where\n  n : Nat := 1", "structure it where\n  n : Nat := 2", ""),
      ("default in a constructor", "", "inductive it | a (n : Nat := 1)", "inductive it | a (n : Nat := 2)", ""),
      ("itself", "", "def it (x : Nat) (n : Nat := 1) (_ : n = n := by rfl) : Nat := x + n", "def it (x : Nat) (n : Nat := 1) (_ : n = n := by rfl) : Nat := x + n", ""),
      ("more after it", "", "def it : Nat := 1", "def it : Nat := 1\ntheorem oops : False := trivial", ""),
      -- The text is the same, and what it is about has changed.
      ("what it uses", "def base (n : Nat) : Nat := n", "def it : Nat := base 1", "def it : Nat := base 1", "def base (n : Nat) : Nat := n + 1"),
      ("what that uses", "def deep : Nat := 0\ndef base : Nat := deep", "def it : Nat := base", "def it : Nat := base", "def deep : Nat := 1\ndef base : Nat := deep")]
      : List (String × String × String × String × String)) do
    let expected := what == "itself"
    if (← couldStandFor context before after context') != expected then
      wrong := wrong.push s!"[{what}] {after}\n{if expected then "is refused for" else "could stand for"}\n{before}"
  unless wrong.isEmpty do throwError "{"\n\n".intercalate wrong.toList}"

/-! ## Sentences

A sentence more in the text than Lean has read is found, whichever it is. -/

run_cmd do
  let statement := "distill theorem mutation\n  Let n be an integer.\n  Suppose that n > 3 and n < 9.\n  Then n > 2.\n"
  let rest := "proof\n  By arithmetic, n > 2."
  let saved ← get
  let parse (source : String) : CommandElabM Syntax := do
    let (stx, _, messages) := Parser.parseCommand (Parser.mkInputContext source "mutation.lean") { env := ← getEnv, options := {} } {} {}
    if messages.hasErrors then throwError "{source} cannot be read"
    return stx
  let stx ← parse (statement ++ rest)
  modify ({ · with infoState := { enabled := true }, messages := {} })
  withReader ({ · with fileMap := (statement ++ rest).toFileMap, snap? := none }) <| elabCommand stx
  if (← get).messages.hasErrors then throwError "{← (← get).messages.toList.mapM (·.data.toString)}"
  let trees := (← get).infoState.substituteLazy.get.trees.toArray
  set saved
  unless (English.leftOut stx trees).isEmpty do throwError "{English.leftOut stx trees} was read"
  for more in ["  Suppose that m = 5.\n", "  Let k be an integer.\n", "  Then False.\n", "  Suppose that 7 < 5.\n",
      "  Define f : Int → Int by f(x) = 2.\n"] do
    if (English.leftOut (← parse (statement ++ more ++ rest)) trees).isEmpty then
      throwError "nobody would miss '{more.trimAscii}'"

end Distill.Tests.Mutations
