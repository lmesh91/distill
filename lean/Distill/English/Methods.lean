import Distill.Core.Methods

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

/-- A method, and the tactic of it that proved a goal. -/
structure MethodRun where
  method : Method
  tactic : Syntax
  deriving Inhabited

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
private def withoutAuxDecls (g : MVarId) : MetaM MVarId := g.withContext do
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
    -- Lean counts in thousandths of what `maxHeartbeats` says, and a method says thousands.
    | some n => withCurrHeartbeats <|
      withTheReader Core.Context (fun c => { c with maxHeartbeats := n * 1000 * 1000 }) run
  -- A tactic that takes too long has only failed, too.
  let ok ← tryCatchRuntimeEx limited fun _ => return false
  if !ok then restoreState saved
  return ok

/-- Try to close the main goal with a method. `facts` are the ones that it may use by name, and
`theorems` the ones that the reason also names. -/
def runMethod? (method : Method) (facts : Array FVarId := #[]) (theorems : Array Name := #[])
    (heartbeats? : Option Nat := none) : TacticM (Option MethodRun) := do
  let g ← getMainGoal
  let nameOf (fact : FVarId) : TacticM (Option Ident) := g.withContext do
    let some d := (← getLCtx).find? fact | return none
    return if d.userName.hasMacroScopes then none else some (mkIdent d.userName)
  let constants := theorems.map mkIdent
  let attempt (tactic : Syntax) (names : Array Ident) : TacticM (Option Syntax) := do
    let some tactic := fillFacts tactic names | return none
    return if ← closesGoal tactic heartbeats? then some tactic else none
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
      if ← closesGoal applied heartbeats? then return some { method, tactic := applied }
  return none

/-- Try to close the main goal with a method that nobody named, if the document allows it. -/
def runUncitedMethod? (facts : Array FVarId := #[]) : TacticM (Option MethodRun) := do
  if !distill.uncitedMethods.get (← getOptions) then return none
  let goal ← (← getMainGoal).getType
  for method in ← withMainContext (methodsFor goal) do
    if let some run ← runMethod? method facts (heartbeats? := method.heartbeats) then return run
  return none

/-- The tactic as Lean text, where some of the facts have other names. -/
def MethodRun.print (run : MethodRun) (rename : List (Name × Name) := []) : MetaM String := do
  let tactic := Id.run <| run.tactic.rewriteBottomUpM fun
    | s@(.ident _ _ val _) => return ((rename.lookup val).map (mkIdent · |>.raw)).getD s
    | s => return s
  let text ← PrettyPrinter.ppCategory `tactic tactic
  return " ".intercalate <| (text.pretty 1000).splitOn "\n" |>.map (·.trimAscii.toString)

end Distill.English
