import Distill.Core.TimeLimit
import Distill.Core.Letters
import Distill.Core.Methods
import Distill.English.Recall

/-!
# Running a method

`proof_method` declares a method. Here one is run on a goal, and the tactic that worked is kept, so
that Code view can show it.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

register_option distill.uncitedMethods : Bool := {
  defValue := true
  descr := "Let Distill prove a claim that has no reason with a method such as arithmetic. The \
    method is then shown as a detail of the step."
}

register_option distill.namesClaim : Bool := {
  defValue := false
  descr := "Say which claim does not follow, in a sentence that makes several. Distill sets this itself."
}

register_option distill.directReasons : Bool := {
  defValue := false
  descr := "Do not prove a claim only from facts that contradict each other. Distill sets this itself \
    where it looks for a reason, and says so if there is no other."
}

register_option distill.usesAllCited : Bool := {
  defValue := false
  descr := "Look for a proof by logic that uses every fact that a sentence gives. Distill sets this itself for 'it suffices to show'."
}

private partial def conjuncts (e : Expr) : Array Expr :=
  match e.consumeMData.and? with | some (p, q) => conjuncts p ++ conjuncts q | none => #[e.consumeMData]

/-- Whether an equation is the sum or the difference of up to three of `facts`, which are equations, too. Then it follows
from them whatever else does: from n = 2 * a and n = 2 * b + 1, which cannot both be, 2 * a = 2 * b + 1 follows as
it does for any two sides. `close` is only asked for identities, without any fact. -/
private def isSumOf (claim : Expr) (facts : Array Expr) (close : MVarId → TacticM Bool) : TacticM Bool := do
  let some (type, l, r) := claim.eq? | return false
  let sides := (facts.flatMap conjuncts).filterMap fun f => f.eq?.bind fun (t, u, v) => if t == type then some (u, v) else none
  let holds (u v : Expr) : TacticM Bool := do
    let saved ← saveState
    -- l = r follows from u = v and l + v = r + u.
    let isIdentity ← try
        let goal ← mkFreshExprSyntheticOpaqueMVar (← mkEq (← mkAdd l v) (← mkAdd r u))
        let some goal ← observing? (goal.mvarId!.tryClearMany (← (← getLCtx).getFVarIds.filterM fun x => do isProp (← x.getType))) | return false
        close goal
      catch _ => pure false
    saved.restore
    return isIdentity
  let turned (sides : Array (Expr × Expr)) := sides ++ sides.map fun (u, v) => (v, u)
  -- Each sum with the number of the last fact in it, so that none is there twice
  let mut sums := (sides.zipIdx.flatMap fun (side, i) => (turned #[side]).map (·, i))
  for size in [1:4] do
    for ((u, v), _) in sums do if ← holds u v then return true
    if size == 3 then return false
    sums := (← sums.mapM fun ((u, v), i) => do
      (turned (sides.extract (i + 1) sides.size)).zipIdx.filterMapM fun ((u', v'), j) => do
        let rest := sides.size - (i + 1)
        try return some ((← mkAdd u u', ← mkAdd v v'), i + 1 + j % rest) catch _ => return none).flatten
  return false

/-- How often a proof has been refused since it would prove anything. Going back to an earlier state does not make it less, so whoever has looked for a
direct reason in vain sees whether there was another one. -/
initialize refusals : IO.Ref Nat ← IO.mkRef 0

/-- Whether `close` closes `g` for a reason that is about the claim. From facts that contradict each other
everything follows, but a writer who says "then a = 5" does not mean that. Where the facts do, it has to work
without one of them. -/
def closesDirectly (g : MVarId) (close : MVarId → TacticM Bool) : TacticM Bool := do
  let start ← saveState
  if !(← close g) then return false
  if !distill.directReasons.get (← getOptions) then return true
  if (← g.withContext do whnfR (← instantiateMVars (← g.getType))).isConstOf ``False then return true
  let done ← saveState
  let used := collectFVars {} (← instantiateMVars (.mvar g))
  start.restore
  let provesAnything (g : MVarId) : TacticM Bool := do
    let saved ← saveState
    let any ← try close (← g.exfalso) catch _ => pure false
    saved.restore
    return any
  let facts ← g.withContext do
    (← getLCtx).decls.toArray.filterMap id |>.filterM fun d => return !d.isImplementationDetail && (← isProp d.type)
  let facts := facts.map (·.fvarId)
  -- The last equations, also if the proof has used something else: with "n is even and odd" before it, "n = 2 * a" is not needed.
  let equations := (← g.withContext do facts.filterMapM fun f => do
    let type ← instantiateMVars (← f.getType)
    return if (conjuncts type).any (·.isEq) then some type else none).reverse.extract 0 4
  -- "a - b = 2 * x + 1" can be put into the claim, and then no fact is needed any more.
  let mut rules : SimpTheorems := {}
  for fact in facts do
    let type := (← g.withContext do instantiateMVars (← fact.getType)).consumeMData
    -- "-1 = 1 * -1" says nothing about an object, and rewriting with it does not end.
    if type.isEq && type.hasFVar then
      rules ← g.withContext do rules.add (.fvar fact) #[] (.fvar fact)
  let context ← Simp.mkContext (config := { maxSteps := 500 }) (simpTheorems := #[rules]) (congrTheorems := ← getSimpCongrTheorems)
  let written? ← tryCatchRuntimeEx (some <$> g.withContext do simpTarget g context) fun _ => return none
  if let some (some g, _) := written? then
    if ← close (← g.tryClearMany facts) then return true
  start.restore
  -- What the proof uses is enough for the claim. Is it also enough for anything?
  let (facts, others) := facts.partition used.fvarSet.contains
  let g ← g.tryClearMany others
  if !(← provesAnything g) then
    done.restore
    return true
  let start ← saveState
  for fact in facts.toList.take 6 do
    if let some g ← observing? (g.clear fact) then
      if !(← provesAnything g) then if ← close g then return true
    start.restore
  let known ← g.withContext do (facts.extract 0 4).mapM fun f => do instantiateMVars (← f.getType)
  refusals.modify (· + 1)
  let isSum ← g.withContext do
    (conjuncts (← instantiateMVars (← g.getType))).allM (isSumOf · (known ++ equations.filter (!known.contains ·)) close)
  if isSum then done.restore
  return isSum

/-- A method, and the tactic of it that proved a goal. -/
structure MethodRun where
  method : Method
  tactic : Syntax
  deriving Inhabited, TypeName

/-! ## Filling in `facts` -/

/-- Whether a tactic's syntax is only the word `facts`, however deeply Lean wraps it. -/
private partial def isFacts : Syntax → Bool
  | .ident _ _ val _ => val == `facts
  | .node _ _ args =>
    match args.filter (fun a => !a.isNone && !(a.isNodeOf nullKind 0)) with
    | #[a] => isFacts a
    | _ => false
  | _ => false

private def mentionsFacts (stx : Syntax) : Bool :=
  (stx.find? (· matches .ident _ _ `facts _)).isSome

private def fillWith (stx : Syntax) (fact : Ident) : Syntax :=
  Id.run <| stx.rewriteBottomUpM fun s => return if s.isIdent && isFacts s then fact.raw else s

/-- Put `facts` in the place that a tactic has for them: all of them if it is in a list, as in
`simp [facts]` or `simp at facts`, and otherwise the only one, as in `simpa using facts`. -/
private partial def fillFacts (stx : Syntax) (facts : Array Ident) (commas := true) :
    Option Syntax := do
  if !mentionsFacts stx then return stx
  if isFacts stx && !stx.isOfKind nullKind then
    let #[fact] := facts | none
    return fillWith stx fact
  let .node info kind args := stx | none
  let isComma (a : Syntax) := a matches .atom _ ","
  let isList := kind == nullKind && args.any isFacts && args.all fun a => isComma a || !a.isAtom
  if !isList then
    -- Only the names after `at` have no commas between them.
    let commas := kind != ``Lean.Parser.Tactic.locationHyp
    return .node info kind (← args.mapM (fillFacts · facts commas))
  guard !facts.isEmpty
  let items := (args.filter (!isComma ·)).flatMap fun a =>
    if isFacts a then facts.map (fillWith a) else #[a]
  return .node info kind (if commas then Syntax.mkSep items (mkAtom ",") |>.getArgs else items)

/-! ## Running -/

/-- The goal without the declaration that is being proved. A proof cannot use it, and `grind` does not
expect it in the contexts that Distill makes. -/
def withoutAuxDecls (g : MVarId) : MetaM MVarId := g.withContext do
  let auxiliary := (← getLCtx).decls.toArray.filterMap fun d? =>
    d?.bind fun d => if d.isAuxDecl then some d.fvarId else none
  g.tryClearMany auxiliary

/-- Run a tactic that must close the goal, without leaving any messages or information behind. -/
private def closesGoal (tactic : Syntax) (heartbeats? : Option Nat) : TacticM Bool := do
  let saved ← saveState
  let run : TacticM Bool := do
    replaceMainGoal [← withoutAuxDecls (← getMainGoal)]
    let messages ← Core.getMessageLog
    -- Mathlib's `ring` does nothing if information is turned off, so drop it afterwards.
    let info ← getInfoState
    Term.withoutErrToSorry <| withoutRecover <| evalTactic tactic
    setInfoState info
    Core.setMessageLog messages
    return (← getGoals).isEmpty
  let limited : TacticM Bool := match heartbeats? with
    | none => run
    -- A method says thousands.
    | some n => withTimeLimit (n * 1000) run
  -- A tactic that takes too long has only failed, too.
  let ok ← tryCatchRuntimeEx limited fun _ => return false
  if !ok then restoreState saved
  return ok

/-- Try to close the main goal with a method. `facts` are the ones that it may use by name, and
`theorems` the ones that the reason also names. -/
def runMethod? (method : Method) (facts : Array FVarId := #[]) (theorems : Array Name := #[])
    (heartbeats? : Option Nat := none) : TacticM (Option MethodRun) := do
  let g ← getMainGoal
  -- Without a limit of its own, whether it finds something depends on the time that is left.
  if heartbeats?.isNone then return ← search g
  let tactics := method.tactics.map fun t => (t.reprint.getD (toString t))
  let found? ← recalling s!"method {tactics} {theorems} {heartbeats?}" (facts.map (.fvar ·)) refusals g (search g)
  if found?.isSome then setGoals []
  return found?
where search (g : MVarId) : TacticM (Option MethodRun) := do
  let nameOf (fact : FVarId) : TacticM (Option Ident) := g.withContext do
    let some d := (← getLCtx).find? fact | return none
    return if d.userName.hasMacroScopes then none else some (mkIdent d.userName)
  let constants := theorems.map mkIdent
  let closes (tactic : Syntax) : TacticM Bool := do
    -- `omega` also takes apart facts such as "there are b and c with …", and then a reader is told that they were needed.
    if tactic.isOfKind ``Lean.Parser.Tactic.omega then
      let idle ← g.withContext do (← getLCtx).decls.toArray.filterMap id |>.filterM fun d => do
        return !d.isImplementationDetail && (← instantiateMVars d.type).consumeMData.isAppOfArity ``Exists 2
      if !idle.isEmpty then
        let before ← saveState
        let ok ← closesDirectly (← g.tryClearMany (idle.map (·.fvarId))) fun g => do setGoals [g]; closesGoal tactic heartbeats?
        if ok then
          setGoals []
          return true
        restoreState before
    let ok ← closesDirectly (← getMainGoal) fun g => do setGoals [g]; closesGoal tactic heartbeats?
    if ok then setGoals []
    return ok
  let attempt (tactic : Syntax) (names : Array Ident) : TacticM (Option Syntax) := do
    let some tactic := fillFacts tactic names | return none
    return if ← closes tactic then some tactic else none
  for tactic in method.tactics do
    let start ← saveState
    let some ran ← attempt tactic ((← facts.filterMapM nameOf) ++ constants) | continue
    if !mentionsFacts tactic then return some { method, tactic := ran }
    -- Name only the facts that it needed.
    let used := (collectFVars {} (← instantiateMVars (.mvar g))).fvarSet
    let needed := facts.filter used.contains
    if needed.size == facts.size then return some { method, tactic := ran }
    let finished ← saveState
    restoreState start
    if let some shorter ← attempt tactic ((← needed.filterMapM nameOf) ++ constants) then
      return some { method, tactic := shorter }
    restoreState finished
    return some { method, tactic := ran }
  -- A theorem that the reason names may have to be applied first.
  for thm in constants do
    for tactic in method.tactics do
      if mentionsFacts tactic then continue
      let tactic : TSyntax `tactic := ⟨tactic⟩
      let applied ← `(tactic| (apply $thm <;> first | assumption | $tactic:tactic))
      if ← closes applied then return some { method, tactic := applied }
  return none

/-- Try to close the main goal with a method that nobody named, if the document allows it. -/
def runUncitedMethod? (facts : Array FVarId := #[]) : TacticM (Option MethodRun) := do
  if !distill.uncitedMethods.get (← getOptions) then return none
  let goal ← (← getMainGoal).getType
  for method in ← withMainContext (methodsFor goal) do
    if let some run ← runMethod? method facts (heartbeats? := method.heartbeats) then return run
  return none

/-- The tactic as Lean text, where some of the facts have other names. It can have several lines. -/
def MethodRun.print (run : MethodRun) (rename : List (Name × Name) := []) : MetaM String := do
  let tactic := Id.run <| run.tactic.rewriteBottomUpM fun
    | s@(.ident info _ val _) => return match rename.lookup val with
      | some n => .ident info (toString n).toRawSubstring n []
      | none => s
    | s => return s
  -- A script that was found has its own lines.
  if tactic.isOfKind ``Lean.Parser.Tactic.paren then
    if let some text := tactic.reprint then
      let text := text.trimAscii.toString
      if text.contains '\n' || !text.contains ';' then
        let lines := ((text.drop 1).toString.dropEnd 1).toString.splitOn "\n"
        return "\n".intercalate (lines.map fun l => (if l.startsWith " " then (l.drop 1).toString else l))
  -- Lean cannot print every tactic that it can read: not `by a; b` inside of a term.
  let some text ← observing? (PrettyPrinter.ppCategory `tactic tactic) | return ((tactic.reprint).getD "").trimAscii.toString
  return " ".intercalate <| (text.pretty 1000).splitOn "\n" |>.map (·.trimAscii.toString)

end Distill.English
