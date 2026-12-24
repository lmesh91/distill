import Distill
import Distill.Core.SameTheorem
import Survey.Corpus

/-!
# How much ordinary mathematical English is read

Every sentence of the corpus is given to Distill, and what it did is compared with what the corpus
says it should mean. So a sentence that is misread is counted apart from one that is not read.
-/

open Lean Elab Meta Command Distill Distill.Core

namespace Survey

inductive Outcome where
  /-- Distill did what the author meant. -/
  | understood
  /-- Distill has no sentence of this form. -/
  | unread
  /-- The sentence is read, but Lean could not carry it out. -/
  | failed (why : String)
  /-- It says less than the author meant, and Distill says so and asks. -/
  | asked
  /-- Distill took it to mean something else. -/
  | misread (how : String)
  deriving Inhabited

/-- The outcome when Lean reports `error`. Words that are taken for the names of functions, as in
"every element", were not read. -/
def Outcome.ofError (error : String) : Outcome :=
  if error.startsWith "Unknown identifier" || error.startsWith "Unknown constant" then .unread
  else .failed error

def Outcome.isUnderstood : Outcome → Bool
  | .understood => true
  | _ => false

structure SentenceResult where
  topic : String
  needs : Array String
  line : Nat
  text : String
  outcome : Outcome
  deriving Inhabited

structure ProofResult where
  topic : String
  needs : Array String
  line : Nat
  theorem_ : String
  statement : Outcome
  /-- `understood` if Lean accepts the whole proof, whatever Distill says about its reasons. -/
  proof : Outcome
  /-- The author's statement and proof together, as one theorem. `understood` if the author would see "Verified". -/
  document : Outcome
  /-- Lean accepts the document, and it is the theorem that was meant. That is less than `document`. -/
  isAccepted : Bool
  sentences : Nat
  /-- The sentences that Distill has no form for. -/
  unread : Array String

/-- Run `x`, and return its first error if it has one. -/
private def capture (x : TermElabM α) : CommandElabM (Except String α) := do
  let saved ← get
  try
    let a ← liftTermElabM do
      let a ← x
      if let some m := (← Core.getMessageLog).toList.find? (·.severity == .error) then
        throwError m.data
      return a
    return .ok a
  catch e => return .error (← e.toMessageData.toString)
  finally set saved

private def parseCommand (source : String) : CommandElabM (Except String Syntax) := do
  return Parser.runParserCategory (← getEnv) `command source

/-- Whether a part of the proof was not read. -/
private def unreadLines (stx : Syntax) : Array Syntax :=
  if stx.isOfKind ``Distill.English.dtUnparseableLine then #[stx]
  else match stx with
    | .node _ _ args => args.attach.flatMap fun ⟨a, _⟩ => unreadLines a
    | _ => #[]
termination_by stx

private def countSentences (stx : Syntax) : Nat :=
  if stx.isOfKind ``Distill.English.dtUnparseableLine then 1
  else match stx with
    | .node _ k args =>
      args.attach.foldl (fun n ⟨a, _⟩ => n + countSentences a)
        (if k == ``Distill.English.dtSentence then 1 else 0)
    | _ => 0
termination_by stx

/-- `example binders : type := by proof`, taken apart. -/
private def parseGoal (binders type : String) (proof := "trivial") :
    CommandElabM (Except String (Array Syntax × Syntax × Syntax)) := do
  match ← parseCommand s!"example {binders} : {type} := by\n  {proof}" with
  | .error e => return .error e
  | .ok stx =>
    let signature := stx[1][1]
    return .ok (signature[0].getArgs, signature[1][0][1], stx[1][2][1])

/-- `binders ⊢ type` -/
private def splitGoal (s : String) : String × String :=
  match s.splitOn "⊢" with
  | [target] => ("", target)
  | binders :: rest => (binders, "⊢".intercalate rest)
  | [] => ("", "")

private def withGoal (binders : Array Syntax) (type : Syntax) (k : Expr → TermElabM α) : TermElabM α :=
  Term.withAutoBoundImplicit <| Term.elabBinders binders fun _ => do
    let e ← Term.elabType type
    Term.synthesizeSyntheticMVarsNoPostponing
    Term.withoutAutoBoundImplicit (k (← instantiateMVars e))

/-- Report a mistake in the corpus itself, so that it does not count against Distill. -/
private def checkGoal (binders : Array Syntax) (type : Syntax) : CommandElabM Unit := do
  if let .error e ← capture (withGoal binders type fun _ => pure ()) then
    throwError "the corpus has a mistake: {e}"

/-- A type in the corpus. A number without a type is a natural number, as in Lean. -/
private def elabWholeType (stx : Syntax) : TermElabM Expr := do
  let e ← Term.elabType stx
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

/-- The parts of `P ∧ Q ∧ R`. -/
private partial def conjuncts (e : Expr) : Array Expr :=
  if e.isAppOfArity ``And 2 then conjuncts e.appFn!.appArg! ++ conjuncts e.appArg! else #[e]

/-- Whether two propositions say the same. The order of what "and" joins does not matter: "a prime
factor of n" says that it is prime and that it divides `n`, or the other way round. -/
private partial def same (a b : Expr) : MetaM Bool := do
  if ← withNewMCtxDepth (isDefEq a b) then return true
  match a.consumeMData, b.consumeMData with
  | .forallE x s p _, .forallE _ t q _ => under x s t p q
  | a, b =>
    if a.isAppOfArity ``Exists 2 && b.isAppOfArity ``Exists 2 then
      let (.lam x s p _, .lam _ t q _) := (a.appArg!, b.appArg!) | return false
      return ← under x s t p q
    let parts := conjuncts a
    let mut left := conjuncts b
    if parts.size == 1 || parts.size != left.size then return false
    for part in parts do
      let some i ← left.findIdxM? (same part) | return false
      left := left.eraseIdxIfInBounds i
    return true
where
  under (x : Name) (s t p q : Expr) : MetaM Bool := do
    unless ← same s t do return false
    withLocalDeclD x s fun v => same (p.instantiate1 v) (q.instantiate1 v)

/-- Whether a fact is there already. A fact that follows by definition is new: `x ∈ A` and `x ∈ B`
after `x ∈ A ∩ B`. -/
private def isSameFact (a b : Expr) : MetaM Bool := withNewMCtxDepth (withReducible (isDefEq a b))

/-- Whether `goal` is `expected`, which names the facts and objects that are new. If not, why. -/
private def compareGoal (before : Array Expr) (goal : MVarId) (expected : Array Syntax × Syntax) :
    TermElabM (Option String) := goal.withContext do
  for binder in expected.1 do
    for name in binder[1].getArgs do
      let type ← elabWholeType binder[2][1]
      let facts := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail)
      if ← Meta.isProp type then
        -- A corpus entry can repeat what was known before.
        if ← before.anyM (isSameFact · type) then continue
        let new ← facts.filterM fun d => return !(← before.anyM (isSameFact · d.type))
        unless ← new.anyM fun d => same d.type type do
          return some s!"does not give {← ppExpr type}"
      else
        let some d := facts.reverse.find? (·.userName.eraseMacroScopes == name.getId)
          | return some s!"does not introduce {name.getId}"
        unless ← same d.type type do return some s!"{name.getId} is not in {← ppExpr type}"
  let target ← elabWholeType expected.2
  if ← same (← goal.getType) target then return none
  return some s!"leaves {← ppExpr (← instantiateMVars (← goal.getType))}"

/-- Why the goals that are left are not the ones that were expected, if they are not. -/
private def compareGoals (before : Array Expr) (target : Expr) (announces : Bool) (goals : List MVarId)
    (expected : Array (Array Syntax × Syntax)) : TermElabM (Option String) := do
  -- A sentence that says all that is to be shown ends the proof, so there is nothing to name.
  if goals.isEmpty then
    if ← expected.allM fun e => return (← observing? (elabWholeType e.2)).any (· == target) then return none
  -- "There are two cases" does nothing by itself. The cases come after it, and split the goal.
  if let ([g], true) := (goals, announces && expected.size > 1) then
    if (← g.getType) == target then return none
  if goals.length != expected.size then
    return some s!"leaves {goals.length} goals, not {expected.size}"
  let mut left := goals
  for e in expected do
    let mut why := none
    let mut found := none
    for g in left do
      match ← withoutModifyingState (compareGoal before g e) with
      | none => found := some g; break
      | some w => why := why <|> some w
    let some g := found | return why
    left := left.filter (· != g)
  return none

private def checkStep (objects before : String) (outcomes : Array (Array String)) (sentence : String) :
    CommandElabM Outcome := do
  let (binders, type) := splitGoal before
  let (binders, type, proof) ← match ← parseGoal s!"{objects} {binders}" type sentence with
    | .ok g => pure g
    | .error e => throwError "{before}: {e}"
  checkGoal binders type
  if !(unreadLines proof).isEmpty then return .unread
  -- Distill ends every block with a check that nothing is left. A single step may leave something.
  let skip ← `(tactic| skip)
  let proof ← proof.replaceM fun s =>
    return if s.isOfKind ``Distill.English.dtEndOfProofCheck then some skip.raw else none
  let outcomes ← outcomes.mapM fun leaves => leaves.mapM fun l => do
    let (bs, t) := splitGoal l
    match ← parseGoal bs t with
    | .ok (bs, t, _) => pure (bs, t)
    | .error e => throwError "{l}: {e}"
  let env ← getEnv
  let announces := (proof.find? fun s => s.isOfKind ``English.dtSentence && (English.readHeader? env s[0] fun
    | .cases none _ => some ()
    | _ => none).isSome).isSome
  let result ← capture <| Term.withDeclName `survey_step <| withGoal binders type fun type => do
    let known ← (← getLCtx).decls.toArray.filterMap id |>.mapM fun d => instantiateMVars d.type
    let goal ← mkFreshExprSyntheticOpaqueMVar type
    let goals ← Tactic.run goal.mvarId! (Tactic.evalTactic proof[1])
    let mut why := none
    for expected in outcomes do
      match ← observing? (compareGoals known type announces goals expected) with
      | some none => return none
      | some reason => why := why <|> reason
      | none => why := why <|> some "leaves goals that do not have the expected objects"
    return why
  return match result with
    | .error e => .ofError e
    | .ok none => .understood
    | .ok (some how) => .misread how

/-- Leave out the objects that `meaning` is not about. A sentence that names one of them says something
about every such object: "if n is even, then n * n is even". -/
private def withObjectsOf (meaning : Expr) (k : TermElabM α) : TermElabM α := do
  let mut needed := collectFVars {} meaning
  let lctx ← getLCtx
  for d in lctx.decls.toArray.filterMap id |>.reverse do
    if needed.fvarSet.contains d.fvarId then needed := collectFVars needed (← instantiateMVars d.type)
  let others := lctx.decls.toArray.filterMap id |>.filter fun d =>
    !d.isImplementationDetail && !d.type.isSort && !needed.fvarSet.contains d.fvarId
  withLCtx (others.foldl (init := lctx) fun l d => l.erase d.fvarId) (← getLocalInstances) k

/-- A sentence, as the claim that it makes: no full stop, and no capital unless it is a name. -/
private def asClaim (sentence : String) : String :=
  let s := (sentence.dropSuffix ".").toString
  let first := (s.takeWhile (·.isAlpha)).toString
  if first.length > 1 && (first.drop 1).toString.all (·.isLower) then s.decapitalize else s

private def checkClaim (objects meaning sentence : String) : CommandElabM Outcome := do
  let (binders, type, _) ← match ← parseGoal objects meaning with
    | .ok g => pure g
    | .error e => throwError "{meaning}: {e}"
  checkGoal binders type
  let .ok claim := Parser.runParserCategory (← getEnv) `distill_prop (asClaim sentence) | return .unread
  let result ← capture <| withGoal binders type fun type => withObjectsOf type do
    let read ← Term.elabType (← English.distillPropToTerm claim)
    Term.synthesizeSyntheticMVarsNoPostponing
    let read ← instantiateMVars read
    if ← same read type then return none
    return some s!"{← ppExpr read}"
  return match result with
    | .error e => .ofError e
    | .ok none => .understood
    | .ok (some how) => .misread how

/-- Declare a theorem, and return its type if Lean accepts it. -/
private def declare (stx : Syntax) (name : Name) : CommandElabM (Except String Expr) := do
  modify fun s => { s with messages := {} }
  try elabCommand stx catch e => return .error (← e.toMessageData.toString)
  if let some m := (← get).messages.toList.find? (·.severity == .error) then
    return .error (← m.data.toString)
  let some info := (← getEnv).find? name | return .error "was not declared"
  return .ok info.type

/-- What the author would be told about a document that Lean accepts: nothing, if the badge says "Verified". It is
translated and judged by what the application uses. -/
private def unfinishedInEditor? (source : String) : CommandElabM (Option String) := do
  let state := { ← get with messages := {}, infoState := { enabled := true } }
  let input := Parser.mkInputContext source "document.lean"
  let checked ← IO.processCommandsIncrementally input {} state none
  let commands := CheckedCommand.allFrom input.fileMap checked.initialSnap
  let inspection := (← ({} : TranslatedDocument).update commands).inspection
  if inspection.isVerified then return none
  let warning? := checked.commandState.messages.toList.find? (·.severity == .warning)
  let why ← match warning? with
    | some m => m.data.toString
    | none => pure (inspection.unfinished?.getD "it is not verified")
  return some why

private def checkProof (b : Block) (statement proof : String) (theorem_ : String) (means? : Option String) :
    CommandElabM ProofResult := do
  let saved ← get
  let main := `survey_theorem
  let expected ← match ← parseCommand s!"theorem {main} {theorem_} := by\n  sorry" with
    | .error e => throwError "{theorem_}: {e}"
    | .ok stx => match ← declare stx main with
      | .ok type => pure type
      | .error e => throwError "{theorem_}: {e}"
  let meant ← match means? with
    | none => pure expected
    | some said => match ← parseCommand s!"theorem survey_meaning {said} := by\n  sorry" with
      | .error e => throwError "{said}: {e}"
      | .ok stx => match ← declare stx `survey_meaning with
        | .ok type => pure type
        | .error e => throwError "{said}: {e}"
  let meantName := if means?.isSome then `survey_meaning else main
  -- What the author's words state, with `proof` under them.
  let stateWith (name : Name) (proof : String) : CommandElabM Outcome := do
    let title := name.toString.replace "_" " "
    let .ok stx ← parseCommand s!"distill theorem {title}\n{statement}\nproof\n{proof}" | return .unread
    let type ← match ← declare stx name with
      | .error e => return .failed e
      | .ok type => pure type
    let asks := (← get).messages.toList.any (·.data.hasTag (· == English.unsaidNumbersTag))
    liftTermElabM do
      let fresh (n : Name) (e : Expr) := do
        let ps := ((← getEnv).find? n).elim [] (·.levelParams)
        return e.instantiateLevelParams ps (← mkFreshLevelMVars ps.length)
      let isMeant ← sameTheorem (← fresh meantName meant) (← fresh name type) (sameClaim := same)
      -- That Lean guessed right is no merit of the statement: the author is asked all the same.
      if asks then return .asked
      if isMeant then return .understood
      return .misread s!"{← ppExpr type}"
  let stated ← stateWith `survey_statement "  Proof omitted."
  -- The document as its author has it: the proof is about what the words above it say.
  let outcome ← stateWith `survey_document proof
  let isAccepted ← match outcome with
    | .understood => pure <| (← liftCoreM (collectAxioms `survey_document)).all isAllowedAxiom
    | _ => pure false
  -- The author has nothing else in the document.
  set saved
  let document ← do
    if !outcome.isUnderstood then pure outcome
    else if !isAccepted then pure (.failed "a step is not proved")
    else match ← unfinishedInEditor? s!"distill theorem survey document\n{statement}\nproof\n{proof}" with
      | none => pure .understood
      | some why => pure (.failed s!"not verified in the editor: {why}")
  set saved
  let stx ← match ← parseCommand s!"theorem {main} {theorem_} := by\n{proof}" with
    | .error e => throwError "{theorem_}: {e}"
    | .ok stx => pure stx
  let unread := (unreadLines stx).map fun s =>
    ((s.getPos?.bind fun p => s.getTailPos?.map fun q =>
      String.Pos.Raw.extract s!"theorem {main} {theorem_} := by\n{proof}" p q).getD "")
  let outcome ←
    if !unread.isEmpty then pure .unread
    else match ← declare stx main with
      | .error e => pure (.failed e)
      | .ok _ =>
        let axioms ← liftCoreM (collectAxioms main)
        if axioms.all isAllowedAxiom then pure .understood
        else pure (.failed "a step is not proved")
  set saved
  return { topic := b.topic, needs := b.needs, line := b.line, theorem_
           statement := stated, proof := outcome, document, isAccepted, sentences := countSentences stx, unread }

/-- Check one block. -/
def checkBlock (b : Block) : CommandElabM (Array SentenceResult × Array ProofResult) := do
  let result (text : String) (outcome : Outcome) : SentenceResult :=
    { topic := b.topic, needs := b.needs, line := b.line, text, outcome }
  match b.body with
  | .claim meaning sentences =>
    return (← sentences.mapM fun s => return result s (← checkClaim b.objects meaning s), #[])
  | .step before outcomes sentences =>
    return (← sentences.mapM fun s => return result s (← checkStep b.objects before outcomes s), #[])
  | .proof theorem_ statement proof means? =>
    return (#[], #[← checkProof b statement ("\n".intercalate proof.toList) theorem_ means?])

/-- The state after Lean has read the definitions that the corpus talks about. -/
def prepare (env : Environment) (preliminaries : System.FilePath) : IO Command.State := do
  let input := Parser.mkInputContext (← IO.FS.readFile preliminaries) preliminaries.toString
  let (_, parserState, messages) ← Parser.parseHeader input
  let opts := Elab.async.set {} false
  let s ← IO.processCommands input parserState (Command.mkState env messages opts)
  if let some m := s.commandState.messages.toList.find? (·.severity == .error) then
    throw <| IO.userError s!"{← m.toString}"
  return { s.commandState with messages := {} }

def checkCorpus (state : Command.State) (file : System.FilePath) :
    IO (Array SentenceResult × Array ProofResult) := do
  let text ← IO.FS.readFile file
  let blocks ← IO.ofExcept ((parseCorpus text).mapError fun e => s!"{file}: {e}")
  let mut sentences := #[]
  let mut proofs := #[]
  for b in blocks do
    let context := { fileName := file.toString, fileMap := FileMap.ofString text, snap? := none, cancelTk? := none }
    match ← ((checkBlock b).run context |>.run state).toIO' with
    | .ok ((s, p), _) => sentences := sentences ++ s; proofs := proofs ++ p
    | .error e => throw <| IO.userError s!"{file}:{b.line}: {← e.toMessageData.toString}"
  return (sentences, proofs)

end Survey
