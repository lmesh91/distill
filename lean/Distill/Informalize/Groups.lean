import Distill.Core.Faithful
import Distill.Core.Operations

/-!
# Several declarations that are one definition

"A ring is a set R with binary operations + and * such that …" is often more than one declaration in Lean:

```
class RingOperations (R : Type u) where
  add : R → R → R
  mul : R → R → R
instance [RingOperations R] : Add R := ⟨RingOperations.add⟩
instance [RingOperations R] : Mul R := ⟨RingOperations.mul⟩
class Ring (R : Type u) extends RingOperations R where
  add_comm : ∀ a b : R, a + b = b + a
```

A reader has to see one definition. This finds the declarations that belong together: a class of operations, right after it an instance
for each of them that does nothing else than give it its symbol, and right after those a class about the same set. Whether a text says
all of them is not decided here: it is read again, and has to declare each of them as it is (`Core/Faithful.lean`).
-/

namespace Distill.Informalize

open Lean Meta Distill.Core

/-- A command above the one that is being translated. -/
structure CommandAbove where
  stx : Syntax
  /-- What it declares. -/
  names : Array Name
  deriving Inhabited

/-- A class of operations that get their symbols from instances. -/
structure OperationClass where
  name : Name
  fields : Array Name
  instances : Array Name
  /-- `Add` for each of `fields` -/
  classes : Array Name
  deriving Inhabited

/-- What is above a class and belongs to its definition. -/
structure Group where
  operations : OperationClass
  /-- The declarations that the reader does not see, in the order of the file. -/
  others : Array Name
  /-- Lean's environment without any of them. -/
  before : Environment
  /-- The commands, as they are written. -/
  written : Array Syntax

/-- Whether there is only space between the words of `stx`, and no comment, which would be lost. -/
private partial def hasNoComment : Syntax → Bool
  | .node _ _ args => args.all hasNoComment
  | .atom info _ | .ident info .. => match info with
    | .original _ _ after _ => after.all Char.isWhitespace
    | _ => true
  | .missing => true

private def isPlain (stx : Syntax) (kind : SyntaxNodeKind) : Bool :=
  stx.isOfKind ``Parser.Command.declaration && stx[1].isOfKind kind && stx[0].getArgs.all (·.getNumArgs == 0) && hasNoComment stx

/-- Whether `next` begins where the space after `stx` ends. Text that Lean could not read would be there otherwise, and it would be lost. -/
def isRightAbove (stx next : Syntax) : Bool := (do
  let after ← stx.getTrailing?
  let start ← next.getPos?
  return after.stopPos == start).getD false

/-- How many commands at the end of `above` can belong to a class that comes next: a class, and instances after it. This only looks at
how they are written. -/
def groupAbove? (above : Array Syntax) (next? : Option Syntax := none) : Option Nat := Id.run do
  let mut count := 0
  let mut next? := next?
  for stx in above.reverse do
    count := count + 1
    if let some next := next? then unless isRightAbove stx next do return none
    next? := some stx
    -- With a priority, or only in some places, it is another instance.
    if isPlain stx ``Parser.Command.instance then
      unless stx[1][0].getNumArgs == 0 || stx[1][0].getArgs.all (·.getNumArgs == 0) do return none
      unless stx[1][2].isNone do return none
    else return if count > 1 && isPlain stx ``Parser.Command.structure then some count else none
  return none

/-- `Add` and the field `RingOperations.add` for `instance [RingOperations R] : Add R := ⟨RingOperations.add⟩` -/
private def symbolOfField? (operations inst : Name) : MetaM (Option (Name × Name)) := do
  let env ← getEnv
  let .defnInfo d ← getConstInfo inst | return none
  lambdaTelescope d.value fun xs value => do
    let #[K, i] := xs | return none
    unless (← inferType i).isAppOfArity operations 1 && (← inferType i).appArg! == K do return none
    let cls ← whnfR (← inferType value)
    let .const ctor _ := value.getAppFn | return none
    let some (.ctorInfo ctor) := env.find? ctor | return none
    unless cls.isAppOfArity ctor.induct 1 && cls.appArg! == K && ctor.numFields == 1 && value.getAppNumArgs == ctor.numParams + 1 do return none
    let field := value.appArg!.eta
    let .const projection _ := field.getAppFn | return none
    let some info := env.getProjectionFnInfo? projection | return none
    unless info.ctorName == (getStructureCtor env operations).name && field.getAppArgs == #[K, i] do return none
    return some (ctor.induct, .mkSimple projection.getString!)

/-- The class `name` with these instances, if they are its operations and their symbols, and nothing else. -/
private def operationClass? (name : Name) (instances : Array Name) : MetaM (Option OperationClass) := do
  let env ← getEnv
  unless isClass env name && isStructure env name && (getStructureParentInfo env name).isEmpty do return none
  unless (← getConstInfoInduct name).numParams == 1 do return none
  let fields := getStructureFields env name
  unless fields.size == instances.size do return none
  let some found := (← instances.mapM (symbolOfField? name ·)).mapM id | return none
  let mut result : OperationClass := { name, fields, instances := #[], classes := #[] }
  for f in fields do
    let some i := found.findIdx? (·.2 == f) | return none
    result := { result with instances := result.instances.push instances[i]!, classes := result.classes.push found[i]!.1 }
  return some result

/-- What belongs to the definition of the class `name`, which comes after `above`. `before?` is the environment without the
first `n` of them. -/
def groupOf? (name : Name) (stx : Syntax) (above : Array CommandAbove) (before? : Nat → Option Environment) : MetaM (Option Group) := do
  let env ← getEnv
  unless isClass env name do return none
  let some count := groupAbove? (above.map (·.stx)) stx | return none
  let start := above.size - count
  let commands := above.extract start above.size
  let some before := before? start | return none
  let #[operations] := commands[0]!.names | return none
  let some instances := (commands.extract 1).mapM fun c => if c.names.size == 1 then c.names[0]? else none | return none
  let some operations ← operationClass? operations instances | return none
  -- The class has to be about them: it extends them, or they are given.
  let extends_ := (getStructureParentInfo env name).any (·.structName == operations.name)
  let given ← forallTelescope (← getConstInfo name).type fun xs _ => xs.anyM fun x => return (← inferType x).isAppOf operations.name
  unless extends_ || given do return none
  return some { operations, before, others := #[operations.name] ++ instances, written := commands.map (·.stx) }

end Distill.Informalize
