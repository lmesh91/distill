import Distill.Engine

/-!
# Testing what a proof looks like in English

    #guard_msgs in
    explain in
    theorem foo : A ∩ B ⊆ A := fun _ h => h.1

logs the English of the declaration. It is an error if a step is shown as Lean, or if Lean does not
accept that English as a complete proof of the same statement.

If English that is only read, not written back, is good enough for now, `explain (one_way) in` skips
the second check. `explain (partial) in` allows steps in Lean as well. Both fail when they are no
longer needed, so that a test cannot stay weaker than what works.

`explain (opened) in` logs only the proof, with what automation did inside its steps.
-/

namespace DistillMathlib

open Lean Meta Elab Command Distill Distill.Core

private partial def hasLeanStep (steps : Array InteractiveStep) : Bool :=
  steps.any fun s =>
    s.kind == .opaque || s.kind == .explanationUnavailable || hasLeanStep s.children

private partial def opened (steps : Array InteractiveStep) (indent := "") : List String :=
  steps.toList.flatMap fun s =>
    (indent ++ s.englishSource?.getD "") :: opened s.children (indent ++ "  ")

/-- Run `cmd` by itself, then `k` on its InfoTrees and errors while what it declared still exists.
Nothing of it remains afterwards, not even its messages. -/
private def withElabAlone (cmd : Syntax) (k : Array InfoTree → Array String → CommandElabM α) :
    CommandElabM α := do
  let before ← get
  modify fun s => { s with messages := {}, infoState := { enabled := true } }
  try
    withoutModifyingEnv do
      -- Otherwise a proof is checked in the background, and its errors come too late.
      withScope (fun s => { s with opts := Elab.async.set s.opts false }) do
        elabCommand cmd
      let after ← get
      let trees := (← liftIO <| IO.wait after.infoState.substituteLazy).trees.toArray
      let errors ← (after.messages.toArray.filter (·.severity == .error)).mapM (liftIO ·.toString)
      k trees errors
  finally
    modify fun s => { s with messages := before.messages, infoState := before.infoState }

/-- Whether `goal` is `known` with its variables and assumptions in another order, or a special case
of it: whether using `known` on what `goal` assumes gives its conclusion. Universes are ignored:
"Let f : α → β" allows more of them than most Lean theorems do. -/
private def follows (known goal : Expr) : MetaM Bool := do
  let anyLevels (e : Expr) : MetaM Expr := do
    let levels := (collectLevelParams {} e).params
    return e.instantiateLevelParamsArray levels (← levels.mapM fun _ => mkFreshLevelMVar)
  let known ← anyLevels known
  forallTelescope (← anyLevels goal) fun _ conclusion => do
    let (args, _, result) ← forallMetaTelescope known
    unless ← isDefEq result conclusion do return false
    -- Assumptions say which objects are meant, so match them first.
    let (assumptions, objects) := (← args.mapM fun a => return (a, ← isProof a)).partition (·.2)
    for (arg, _) in assumptions ++ objects do
      let arg := arg.mvarId!
      unless ← arg.isAssigned do
        unless ← arg.assumptionCore <||> synthesized arg do return false
    return true
where
  synthesized (goal : MVarId) : MetaM Bool := do
    let some inst ← try synthInstance? (← goal.getType) catch _ => pure none | return false
    isDefEq (.mvar goal) inst

/-- Whether two statements are the same, up to the order of their variables and assumptions. -/
private def sameStatement (a b : Expr) : MetaM Bool := do
  let assumptions (e : Expr) : MetaM Nat := forallTelescope e fun xs _ =>
    return (← xs.filterM fun x => do isProp (← inferType x)).size
  return (← assumptions a) == (← assumptions b) && (← follows a b) && (← follows b a)

/-- The declaration that the command itself makes. `@[to_additive]` makes another one from it. -/
private def writtenDecl? (trees : Array InfoTree) : CommandElabM (Option InteractiveDecl) := do
  let written := trees.foldl (init := #[]) fun names tree =>
    tree.foldInfo (init := names) fun ctx _ names => names ++ ctx.parentDecl?.toArray
  return (← liftIO <| inspectTrees trees).declarations.find? (written.contains ·.declName.toName)

/-- What is wrong with `english` as a complete proof of `statement`, if anything. -/
def readBack? (english : String) (statement : Expr) : CommandElabM (Option String) := do
  match Parser.runParserCategory (← getEnv) `command english with
  | .error e => return some e
  | .ok cmd => withElabAlone cmd fun trees errors => do
    if let some e := (errors[0]? : Option String) then return some e
    let some decl := ← writtenDecl? trees | return some "no declaration"
    if decl.verification.status != .verified then return some "the proof is not complete"
    let read := (← getConstInfo decl.declName.toName).type
    unless ← liftTermElabM (sameStatement read statement) do
      return some "it states something else"
    return none

syntax (name := explainCmd) "explain " ("(" (&"one_way" <|> &"partial" <|> &"opened") ")")? "in" ppLine command : command

@[command_elab explainCmd] def elabExplain : CommandElab := fun stx => do
  let allowed := (["one_way", "partial", "opened"].find? fun w => (stx[1].find? (·.isToken w)).isSome).getD ""
  let cmd := stx[3]
  let (decl, statement) ← withElabAlone cmd fun trees errors => do
    if let some e := (errors[0]? : Option String) then throwErrorAt cmd e
    let some decl := ← writtenDecl? trees
      | throwErrorAt cmd "there is no declaration to explain"
    return (decl, (← getConstInfo decl.declName.toName).type)
  if allowed == "opened" then
    logInfo ("\n".intercalate (opened decl.steps))
    return ← elabCommand cmd
  let english : String := decl.fullEnglish?.getD ""
  logInfo english
  if hasLeanStep decl.steps || decl.steps.isEmpty then
    if allowed != "partial" then throwErrorAt cmd "a step is shown as Lean"
  else
    if allowed == "partial" then throwErrorAt stx[1] "every step is explained now: remove '(partial)'"
    match ← readBack? english statement, allowed with
    | none, "" | some _, "one_way" => pure ()
    | none, _ => throwErrorAt stx[1] "this works now: remove '(one_way)'"
    | some e, _ => throwErrorAt cmd "the English is not accepted: {e}"
  elabCommand cmd

end DistillMathlib
