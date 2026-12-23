import Distill.Informalize.Reasons

/-!
# Cases, induction, and objects that exist

`obtain`, `rcases`, `cases`, `induction` and `match` leave the same thing in a proof: an eliminator,
applied to what it takes apart (its *target*) and to a proof for each alternative. `elimination?`
reads one, whichever tactic, term or theorem it comes from. The types of its arguments say what each
alternative gives, and which of that is an induction hypothesis.
-/

namespace Distill.Informalize

open Lean Meta Elab Distill.Core

/-- One alternative of an eliminator, such as `fun k ih => …` for `n = k + 1`. -/
structure Alternative where
  /-- For each thing it introduces, whether that is an induction hypothesis. -/
  isHypothesis : Array Bool
  /-- What each target is here, as a function of the other things that it introduces. -/
  values : Array Expr
  /-- What is left to show, as a function of everything that it introduces. -/
  goal : Expr
  proof : Expr
  deriving Inhabited

structure Elimination where
  /-- What is taken apart: proofs or objects. None for whether something holds. -/
  targets : Array Expr
  alternatives : Array Alternative
  deriving Inhabited

def Elimination.isInduction (e : Elimination) : Bool :=
  e.alternatives.any (·.isHypothesis.contains true)

/-- Where the arguments of an eliminator are. -/
private structure Positions where
  motive : Nat
  targets : Array Nat

/-- The ones that Lean does not know as eliminators, because their motive is not a function. -/
private def plainEliminators : List (Name × Positions) :=
  [(``Or.elim, ⟨2, #[3]⟩), (``Exists.elim, ⟨2, #[3]⟩), (``And.elim, ⟨2, #[4]⟩),
   (``dite, ⟨0, #[]⟩), (``Decidable.byCases, ⟨1, #[]⟩), (``Classical.byCases, ⟨1, #[]⟩)]

private def hasBinder (name : Name) : Expr → Bool
  | .forallE x _ b _ => x.eraseMacroScopes == name || hasBinder name b
  | _ => false

private def positions? (c : Name) : MetaM (Option Positions) := do
  let env ← getEnv
  if let some p := plainEliminators.lookup c then return some p
  if let some info ← getMatcherInfo? c then
    return some { motive := info.numParams, targets := (Array.range info.numDiscrs).map (info.getFirstDiscrPos + ·) }
  -- For `cases n using e`, nothing marks `e`, but it has a `motive`, as every eliminator of Lean does.
  let hasMotive := (env.find? c).any fun info => info.type.getForallBody.getAppFn.isBVar && hasBinder `motive info.type
  unless hasMotive || isCasesOnRecursor env c || isRecCore env c || Term.elabAsElim.hasTag env c ||
      (← getCustomEliminators).map.toList.any (·.2 == c) do return none
  -- A substitution takes an equation apart, which has words of its own.
  if substitutions.contains c || c.getPrefix == ``Eq || c.getPrefix == ``HEq then return none
  let info ← try getElimInfo c catch _ => return none
  -- The others are only there because the type of the last one depends on them.
  return some { motive := info.motivePos, targets := info.targetsPos.back?.toArray }

/-- `n + 1` reads better than `n.succ`, and is the same. -/
private partial def withPlusOne (e : Expr) : Expr := e.replace fun e =>
  match count e with
  | (_, 0) => none
  | (n, k) => some (mkNatAdd (withPlusOne n) (mkNatLit k))
where count : Expr → Expr × Nat
  | .app (.const ``Nat.succ _) n => let (m, k) := count n; (m, k + 1)
  | e => (e, 0)

/-- Read `e` as an eliminator that is applied to all of its alternatives. -/
private def readElimination? (e : Expr) : MetaM (Option Elimination) := do
  let some c := e.getAppFn.constName? | return none
  let some at_ ← positions? c | return none
  let args := e.getAppArgs
  let some motive := args[at_.motive]? | return none
  -- The types of the arguments, with a variable for the motive to see where it is used.
  withLocalDeclD `motive (← inferType motive) fun m => do
    let mut type ← inferType e.getAppFn
    let mut alternatives := #[]
    for arg in args, i in [0:args.size] do
      let .forallE _ d b _ ← whnf type | break
      if i != at_.motive && !at_.targets.contains i then
        let read? ← forallTelescope d fun xs result => do
          if result.getAppFn != m then return none
          -- Lean adds an argument to an alternative that has none.
          let xs ← xs.filterM fun x => return !(← inferType x).isAppOf ``Unit && !(← inferType x).isAppOf ``PUnit
          let isHypothesis ← xs.mapM fun x => return (← inferType x).containsFVar m.fvarId!
          let objects := (xs.zip isHypothesis).filterMap fun (x, isH) => if isH then none else some x
          let values := result.getAppArgs
          let values ← (values.extract (values.size - at_.targets.size)).mapM (mkLambdaFVars objects ·)
          let goal := (result.replaceFVar m motive).headBeta
          let goal := withPlusOne ((← mkLambdaFVars xs goal).replaceFVar m motive)
          return some { isHypothesis, values := values.map withPlusOne, goal, proof := arg : Alternative }
        if let some read := read? then alternatives := alternatives.push read
      type := b.instantiate1 (if i == at_.motive then m else arg)
    if at_.targets.any (· ≥ args.size) then return none
    return some { targets := at_.targets.map (args[·]!), alternatives }

/-- The eliminator that `proof` starts with, after what it only gives a name. -/
partial def elimination? (proof : Expr) : MetaM (Option Elimination) := do
  if (methodOfProof? (← getEnv) proof).isSome then return none
  let proof := proof.consumeMData
  match proof with
  | .letE _ _ v b _ => elimination? (b.instantiate1 v)
  | _ =>
    if proof.isHeadBetaTarget then elimination? proof.headBeta
    else readElimination? proof

/-- The theorems that a proof by contradiction starts with. -/
def contradictions : Array Name :=
  #[``Classical.byContradiction, ``Decidable.byContradiction]

/-- The proofs that cannot both be right, in a proof that shows anything from them. -/
def contradicting? (proof : Expr) : Option (Array Expr) :=
  match proof.consumeMData.getAppFnArgs with
  | (``absurd, args) => if args.size ≥ 4 then some #[args[2]!, args[3]!] else none
  | (``Not.elim, args) => if args.size ≥ 4 then some #[args[3]!, args[2]!] else none
  | (``False.elim, args) => if args.size ≥ 2 then some #[args[1]!] else none
  | _ => none

/-- Every proposition that `statement` says holds or that another one does: `P`, `Q` for `P ∨ Q`. -/
partial def disjuncts (statement : Expr) : MetaM (Array Expr) := do
  let e := (← instantiateMVars statement).consumeMData
  if e.isAppOfArity ``Or 2 then return (← disjuncts e.appFn!.appArg!) ++ (← disjuncts e.appArg!)
  let unfolded ← whnf e
  if unfolded.isAppOfArity ``Or 2 then disjuncts unfolded else return #[e]

/-! ## What an existence statement gives -/

/-- The equations in a statement such as `∃ k, 0 < k ∧ n = 2 * k`, about these `objects`. After
`obtain ⟨k, hk, rfl⟩`, nothing else in the proof says that `n = 2 * k`. An object that Lean replaced
as well gets back its name. -/
partial def equationsIn (statement : Expr) (objects : Array Expr) : MetaM (Array Formula) :=
  return (← (go (← instantiateMVars statement)).run objects.toList).1
where
  go (e : Expr) : StateT (List Expr) MetaM (Array Formula) := do
    let e := e.consumeMData
    if e.isAppOfArity ``And 2 then return (← go e.appFn!.appArg!) ++ (← go e.appArg!)
    if e.isAppOfArity ``Eq 3 then return #[← Formula.of e]
    if e.isAppOfArity ``Exists 2 then
      let type := e.appFn!.appArg!
      if let x :: rest ← get then
        if ← isDefEq (← inferType x) type then
          set rest
          return ← go (mkApp e.appArg! x).headBeta
      let name := match e.appArg! with | .lam x .. => x | _ => `x
      return ← withLocalDeclD name type fun x => go (mkApp e.appArg! x).headBeta
    let unfolded ← whnf e
    if unfolded.isAppOfArity ``And 2 || unfolded.isAppOfArity ``Exists 2 then go unfolded else return #[]

end Distill.Informalize
