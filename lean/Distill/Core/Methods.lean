import Distill.Core.Registry

/-!
# Methods: tactics that prove routine facts

A library declares in one line that a tactic proves routine facts, and what that is called:

    proof_method "arithmetic" for (_ : Nat) < _, (_ : Nat) = _ := omega

Both directions of Distill use it. "x < y + 1 by arithmetic" runs `omega`, and a Lean step `omega` is
a claim with the reason "by arithmetic". A claim without a reason can be proved by a method too, if
its goal has one of the forms after `for`. Then the method is shown as a detail of the step.

- Several tactics, separated by `|`, are tried in order.
- `facts` stands for the facts that a sentence gives: `simp | simp [facts] | simpa using facts`.
- `(cite_only)` is for a method that must be named, because it can prove more than routine facts.
- `(explains := ...)` lists more proofs that count as this method: the names of theorems that such a
  proof starts with, or of the syntax of other tactics.
- `(unfolds)` is for a method that only unfolds definitions. If they have names, those are said.
- `(heartbeats := n)` limits how long the method may take when it is not named.
- `(priority := n)` decides which method is tried first.
-/

namespace Distill.Core

open Lean Meta Elab Command

/-- The steps that a textbook leaves to the reader, so that a library can give them a name. The search is
in `English/Routine.lean`. -/
syntax (name := routineTactic) "distill_routine" : tactic

/-- What a prime that divides a power says about its base, and the like: see `English/Powers.lean`. -/
syntax (name := divisibilityTactic) "distill_divisibility" : tactic
/-- What is true for every remainder: "only 0 and 1 are squares modulo 3" -/
syntax (name := remaindersTactic) "distill_remainders" : tactic

structure Method where
  /-- What it is called. The first name is the one that Distill writes. -/
  names : Array String
  /-- The tactics to try, in order. -/
  tactics : Array Syntax
  /-- The tactics and theorems whose proofs count as this method. -/
  explains : Array Name := #[]
  citeOnly : Bool := false
  unfolds : Bool := false
  priority : Nat := 1000
  /-- In thousands, for a claim that does not name the method. -/
  heartbeats : Nat := 20
  deriving Inhabited

def Method.name (m : Method) : String := m.names[0]?.getD ""

instance : BEq Method := ⟨fun a b => a.names == b.names && a.tactics == b.tactics⟩

/-- The methods, by what they are looked up with. Each list has the highest priority first. -/
structure MethodState where
  byName : Std.HashMap String (Array Method) := {}
  /-- By the tactics and theorems that they explain. -/
  byProof : NameMap (Array Method) := {}
  /-- The ones that need not be named, by the goals that they are for. -/
  byGoal : DiscrTree Method := {}
  all : Array Method := #[]
  deriving Inhabited

private def insertByPriority (ms : Array Method) (m : Method) : Array Method :=
  let ms := ms.filter (· != m)
  let (before, after) := ms.partition (·.priority ≥ m.priority)
  before.push m ++ after

initialize methodExt :
    SimpleScopedEnvExtension (Method × Array (Array DiscrTree.Key)) MethodState ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun st (m, goals) =>
      let add (ms? : Option (Array Method)) := insertByPriority (ms?.getD #[]) m
      { byName := m.names.foldl (init := st.byName) fun map name =>
          map.alter (normalizePhrase name) (some <| add ·)
        byProof := m.explains.foldl (init := st.byProof) fun map proof =>
          map.insert proof (add (map.find? proof))
        byGoal := goals.foldl (·.insertKeyValue · m) st.byGoal
        all := add st.all }
  }

/-- The methods that a phrase names. -/
def methodsNamed (env : Environment) (phrase : String) : Array Method :=
  let st := methodExt.getState env
  ((phraseKeys phrase).findSome? (st.byName[·]?)).getD #[]

/-- The method that a proof by a certain kind of tactic, or by a certain theorem, uses. -/
def methodExplaining? (env : Environment) (proof : Name) : Option Method :=
  ((methodExt.getState env).byProof.find? proof).bind (·[0]?)

/-- The methods that can prove `goal` without being named. -/
def methodsFor (goal : Expr) : MetaM (Array Method) := do
  let found ← (methodExt.getState (← getEnv)).byGoal.getMatch (← instantiateMVars goal).consumeMData
  return found.foldl insertByPriority #[]

/-- Every method, the highest priority first. -/
def allMethods (env : Environment) : Array Method := (methodExt.getState env).all

/-! ## What tactics use inside -/

initialize tacticInternalsExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun entries => entries.flatten }

/-- `tactic_internals Lean.Omega` says that the theorems in this namespace belong to a tactic. They
mean nothing to a reader, so they are never cited. -/
elab "tactic_internals " names:ident+ : command => do
  for name in names do
    modifyEnv (tacticInternalsExt.addEntry · name.getId)

def isTacticInternal (env : Environment) (declName : Name) : Bool :=
  (tacticInternalsExt.getState env).any (·.isPrefixOf declName)

/-! ## Marking proofs

Extraction knows which tactic proved each part of a proof. It leaves a mark on the proof term, so
that planning only has to read the term. -/

private def methodKey : Name := `distill.method
private def goalKey : Name := `distill.goal

/-- Mark `proof` as made by a tactic of this kind, and perhaps with the goal that it was for. -/
def markMethod (tactic : Name) (proof : Expr) (goal? : Option MVarId := none) : Expr :=
  let mark := KVMap.empty.insert methodKey (.ofName tactic)
  .mdata (goal?.elim mark fun g => mark.insert goalKey (.ofName g.name)) proof

/-- The goal that tactics made this proof for. -/
def goalOfProof? : Expr → Option MVarId
  | .mdata data inner => match data.find goalKey with
    | some (.ofName goal) => some ⟨goal⟩
    | _ => goalOfProof? inner
  | _ => none

/-- Whether a tactic made this proof. -/
def isTacticProof : Expr → Bool
  | .mdata data inner => (data.find methodKey).isSome || isTacticProof inner
  | _ => false

/-- The kind of the tactic that made this proof. -/
def tacticOfProof? : Expr → Option Name
  | .mdata data inner => match data.find methodKey with
    | some (.ofName tactic) => some tactic
    | _ => tacticOfProof? inner
  | _ => none

/-- The method that a proof uses, from its mark or from the theorem that it starts with. -/
def methodOfProof? (env : Environment) (proof : Expr) : Option Method :=
  match proof with
  | .mdata data inner =>
    match data.find methodKey with
    | some (.ofName tactic) => methodExplaining? env tactic
    | _ => methodOfProof? env inner
  | _ => proof.getAppFn.consumeMData.constName?.bind (methodExplaining? env)

/-- A lemma that a tactic has made for itself, such as `x._proof_3` or `x._simp_1`. Its number says only how many there were before it. -/
private def isMadeByTactic : Name → Bool
  | .str _ last => last.startsWith "_"
  | _ => false

/-- A proof as a reader can follow it: with what a tactic's own lemmas prove in their place, and with a mark where `omega` found it, which is lost when a search puts
proofs together. -/
partial def readableProof (env : Environment) (proof : Expr) : Expr :=
  mark <| proof.replace fun e => do
    let .const c levels := e.getAppFn | none
    guard (isMadeByTactic c)
    let info ← env.find? c
    let value ← info.value? (allowOpaque := true)
    return readableProof env (value.instantiateLevelParams info.levelParams levels |>.beta e.getAppArgs)
where
  isInside (e : Expr) := (e.find? fun e => e.constName?.any (`Lean.Omega).isPrefixOf).isSome
  mark (proof : Expr) : Expr :=
    if !isInside proof then proof else proof.replace fun e =>
      if e.isAppOfArity ``Decidable.byContradiction 3 && isInside e.appArg! then some (markMethod ``Lean.Parser.Tactic.omega e) else none

open PrettyPrinter PrettyPrinter.Delaborator SubExpr in
/-- A proof that `omega` has found is read as `by omega`, and not as what `omega` does inside. That is only known of a tactic that a method
runs without any arguments. -/
@[delab mdata]
def delabMarked : Delab := do
  let e ← getExpr
  let some tactic := tacticOfProof? e | failure
  if ← getPPOption getPPExplicit then failure
  let some method := methodExplaining? (← getEnv) tactic | failure
  let some written := method.tactics.find? fun t => t.isOfKind tactic && atoms t == 1 | failure
  `(by $(⟨written⟩):tactic)
where
  atoms : Syntax → Nat
    | .node _ _ args => args.attach.foldl (fun n ⟨a, _⟩ => n + atoms a) 0
    | .missing => 0
    | _ => 1

/-! ## The command -/

declare_syntax_cat distill_method_option
syntax (name := methodCiteOnly) atomic("(" &"cite_only") ")" : distill_method_option
syntax (name := methodUnfolds) atomic("(" &"unfolds") ")" : distill_method_option
syntax (name := methodPriority) atomic("(" &"priority") " := " num ")" : distill_method_option
syntax (name := methodHeartbeats) atomic("(" &"heartbeats") " := " num ")" : distill_method_option
syntax (name := methodExplains) atomic("(" &"explains") " := " ident+ ")" : distill_method_option

syntax (name := proofMethodCmd) (docComment)? "proof_method " (distill_method_option ppSpace)*
  str,+ (" for " term,+)? " := " sepBy1(tactic, " | ") : command

/-- `stx` without its place in a file, so that it can be stored. -/
private partial def withoutPositions : Syntax → Syntax
  | .node _ kind args => .node .none kind (args.map withoutPositions)
  | .atom _ val => .atom .none val
  | .ident _ raw val pre => .ident .none raw.toString.toRawSubstring val pre
  | .missing => .missing

private def goalKeys (pattern : Syntax) : TermElabM (Array DiscrTree.Key) := do
  let goal ← Term.withSynthesize <| Term.withPatternElabConfig <|
    Term.elabTermEnsuringType pattern (mkSort .zero)
  let keys ← DiscrTree.mkPath (← instantiateMVars goal)
  let root : DiscrTree.Key := keys[0]?.getD .other
  if root == .star || root == .other then
    throwErrorAt pattern "this goal has no definite form"
  return keys

@[command_elab proofMethodCmd] def elabProofMethod : CommandElab := fun stx => do
  let tactics := stx[6].getSepArgs
  let mut m : Method := {
    names := stx[3].getSepArgs.filterMap (·.isStrLit?)
    tactics := tactics.map withoutPositions
    explains := (tactics.map (·.getKind)).toList.eraseDups.toArray }
  for option in stx[2].getArgs do
    match option.getKind with
    | ``methodCiteOnly => m := { m with citeOnly := true }
    | ``methodUnfolds => m := { m with unfolds := true }
    | ``methodPriority => m := { m with priority := option[3].isNatLit?.getD m.priority }
    | ``methodHeartbeats => m := { m with heartbeats := option[3].isNatLit?.getD m.heartbeats }
    | ``methodExplains =>
      let more ← option[3].getArgs.mapM fun id =>
        liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
      m := { m with explains := m.explains ++ more }
    | _ => throwUnsupportedSyntax
  let goals ← if stx[4].isNone then pure #[] else
    runTermElabM fun _ => stx[4][1].getSepArgs.mapM goalKeys
  if m.citeOnly && !goals.isEmpty then
    throwErrorAt stx[4] "a `cite_only` method is never tried by itself, so it cannot say when"
  methodExt.add (m, goals)

end Distill.Core
