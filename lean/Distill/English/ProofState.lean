import Distill.Core.Context
import Distill.Core.DetailsOnDemand
import Distill.Core.Document
import Distill.Core.Formula
import Distill.Core.LeanForms
import Distill.English.Methods
import Distill.English.PropElab
import Distill.English.Script
import Distill.English.Suggest

/-!
# What is known about a proof while it is read

Every sentence reads and changes the same state: which goals are open, what has been recorded for the reader, and what a fact or
a reason stands for. How a claim is justified is another question, and `Automation.lean` answers it. That changes often, so what
only needs the state does not depend on it.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

/-! ## 1. Rollback-Safe Per-Proof Tracking State -/

/-- A case that is done with. In the cases after it, `fact` says that `supposed` is not so. -/
structure RuledOut where
  fact : FVarId
  supposed : Expr
  /-- How many numbered cases are around it -/
  level : Nat
  /-- "Case 1: n = 2." -/
  heading : Syntax
  deriving Inhabited

/-- Per-step elaboration tracking state stored inside `GoalTrackingExt` during a `distill` block. -/
structure GoalTrackingState where
  declName? : Option Name := none
  rootGoal? : Option MVarId := none
  lastClosedGoal? : Option MVarId := none
  /-- The goals that this sentence is a part of the proof of, as far as sentences have stood at them, the outermost one first. The last one is its own goal. -/
  above : Array MVarId := #[]
  /-- What was `above` the sentence that has shown `lastClosedGoal?` -/
  aboveClosed : Array MVarId := #[]
  /-- The indented blocks around this sentence, by their numbers, the innermost one last -/
  blocks : Array Nat := #[]
  /-- How many blocks there have been -/
  blockCount : Nat := 0
  /-- In which block a sentence has stood at a goal first, for all goals outside of every block 0: after that block, what the goal supposes is gone. -/
  blockOf : Std.HashMap MVarId Nat := {}
  /-- Something was closed since the last sentence began. -/
  hasClosed : Bool := false
  /-- What was left to show when the last part was closed, and whether it was awaited then. As long as this is so, nobody has begun it. -/
  ahead? : Option (MVarId × Bool) := none
  /-- The cases whose block is over -/
  casesOver : Array MVarId := #[]
  /-- Lean's number of the goal of the case that was begun last -/
  lastCase : Nat := 0
  /-- This sentence is about all cases: "In both cases, n > 0." -/
  isAboutAllCases : Bool := false
  pendingSubgoals : Array (MVarId × Expr) := #[]
  closedSubgoalTypes : Array (MVarId × Expr) := #[]
  /-- Goals about all objects, before a step introduced them. -/
  generalGoals : Array MVarId := #[]
  /-- Goals that were divided into cases. One sentence can introduce an object and the cases for it, and "in both cases" is about what is known between the two. -/
  divided : Array MVarId := #[]
  /-- The claims with steps of their own that these steps are in, the innermost one last: what "We claim that P" announces, until it is shown -/
  announced : Array MVarId := #[]
  /-- What the author has claimed to exist, each with the last fact that was known then: if that is known, the claim is about the same part of the proof. -/
  existences : Array (Expr × Option FVarId) := #[]
  /-- The goal that the claim which is being read is a step to. -/
  goalOfClaim? : Option MVarId := none
  localLemmas : Array FVarId := #[]
  admittedFVars : Std.HashMap FVarId Nat := {}
  currentStepIdx : Nat := 0
  inDetailValidation : Bool := false
  restatedFVars : Std.HashSet (FVarId × String) := {}
  suppressTacticRecording : Bool := false
  /-- The steps of an indented block are done, and what they leave to the reader is added to its sentence. -/
  isAtBlockEnd : Bool := false
  caseBranchGoals : Std.HashSet MVarId := {}
  /-- The last claim that became a fact, if it is in the block that is being read. -/
  lastClaim? : Option FVarId := none
  /-- Cases that were left before the goal was shown, with their first sentences. "In both cases, P" can still
  finish them. -/
  leftCases : Array (MVarId × Syntax) := #[]
  /-- How many cases the last "We consider two cases." said, until the first of them. -/
  caseCount? : Option Nat := none
  /-- The goals of an induction, with whether each is a step rather than a base case, and with the
  objects that Distill has named in it. -/
  inductionGoals : Array (MVarId × Bool × Array FVarId) := #[]
  /-- What "both sides" and "the statement" are in the sentence that is read. -/
  sides? : Option (Expr × Expr) := none
  goal? : Option Expr := none
  /-- "P or Q", which was the last fact of this form, for "the first is false". -/
  options? : Option (Expr × Expr) := none
  /-- The two objects that the last sentence with two was about, for "their sum" and "both are even". -/
  pair? : Option (Syntax × Syntax) := none
  /-- What the last sentence was about, for "it". -/
  subject? : Option Syntax := none
  /-- What says that some objects were chosen to be as small as possible, and these objects: see `Solutions.lean`. -/
  smallest : List (FVarId × Array FVarId) := []
  /-- Those of them that were chosen on the way to a contradiction. Only then is a solution a counterexample. -/
  refuting : Array FVarId := #[]
  /-- Lean that is recorded in one piece, for a claim with a proof in the same sentence. -/
  captured? : Option (Array String) := none
  /-- What a counterexample has to do. The writer can leave it to the reader if it is routine. -/
  owed : Array Expr := #[]
  /-- The last goal was closed by a claim that says it in other words: `n ∣ a - b` for `a ≡ b (mod n)`. -/
  closedInOtherWords : Bool := false
  /-- The last goal once more, with what it knew when it was closed in other words, and what was said since. The writer does not see that the proof is
  complete, and goes on to the goal as it was stated: "Then x ∈ A and x ∉ B. So x ∈ Bᶜ. Hence x ∈ A ∩ Bᶜ." See `inClosedPart`. -/
  afterClosed? : Option MVarId := none
  /-- A sentence has opened another part of the proof since the last goal was closed, so nothing is about that goal any more. -/
  isPartOver : Bool := false
  /-- "Case 1." was said, and the next sentence says what is supposed in it. -/
  caseOpens? : Option Nat := none
  /-- The case that the steps are in, if they are not indented: its first sentence, how many goals there
  were with it, and what was known. -/
  flatCase? : Option (Syntax × Nat × LocalContext) := none
  /-- Cases that no sentence has begun yet, and the goal that a contradiction has left. "Hence Q" after the first case only says again what that
  has shown, and does not show the next one. After a contradiction, it can be what remains. -/
  awaitedCases : Std.HashSet MVarId := {}
  /-- The steps of inductions, as they were when the induction began, with the objects that they are about. One that somebody has begun is not in it any more. See `stepNotBegun?`. -/
  stepsAhead : Array (MVarId × Array FVarId) := #[]
  afterContradiction? : Option MVarId := none
  /-- What a split has ruled out in the later cases -/
  ruledOut : Array RuledOut := #[]
  /-- The last sentence that was carried out -/
  lastSentence? : Option Syntax := none
  /-- "Suppose that n is even", where nothing says so: the other case has to come later. If it does not, the sentence only looked at a special case, and
  this is what it is told. -/
  supposedCases : Array (MVarId × Syntax × MessageData) := #[]
  /-- The facts "if P, then Q" that sentences gave, with the numbers of these sentences, for "otherwise". -/
  conditionals : Array (FVarId × Nat × Syntax) := #[]
  /-- What a strong induction is on. The sentence after it can give that another name. -/
  strongObjects : Array FVarId := #[]
  /-- What the sentence that is carried out has claimed so far -/
  claims : Array Expr := #[]
  /-- The facts that it gives as reasons -/
  cited : Array Expr := #[]
  /-- What each induction is on, and what that is in the base cases. -/
  inductionObjects : Array (Name × Array String) := #[]
  /-- What was known before each of the last sentences that added something, the latest first. -/
  knownBefore : List LocalContext := []
  /-- The number of the last "Case 1:" at this indentation and at those around it, or 0. -/
  caseNumbers : List Nat := [0]
  /-- Failed steps reported so far, so unfinished blocks do not also warn about them. -/
  stepErrors : Nat := 0
  /-- Declarations that `dataVariables` has looked at, and those of them that are not facts. -/
  knownDecls : FVarIdSet := {}
  dataVars : Array FVarId := #[]
  deriving Inhabited

initialize goalTrackingExt : EnvExtension GoalTrackingState ←
  registerEnvExtension (pure {}) (asyncMode := .local)

/-- Read the current `GoalTrackingState` from the environment extension. -/
def getGoalTracking : MetaM GoalTrackingState := do
  return goalTrackingExt.getState (← getEnv)

/-- The fact that the chosen solution is the smallest one, with the objects that it consists of: the last one that was chosen, and is known in this case -/
def smallest? : MetaM (Option (LocalDecl × Array FVarId)) := do
  let lctx ← getLCtx
  return (← getGoalTracking).smallest.findSome? fun (h, objects) => do
    let d ← lctx.find? h
    guard (objects.all lctx.contains)
    return (d, objects)

/-- Replace the current `GoalTrackingState` in the environment extension. -/
def setGoalTracking (st : GoalTrackingState) : TacticM Unit :=
  modifyEnv fun env => goalTrackingExt.setState env st

/-- What a sentence says about the goal without repeating it: "both sides are 0", "the statement is true". -/
@[term_elab Distill.English.goalWordTerm] def elabGoalWord : Term.TermElab := fun stx _ => do
  let st ← getGoalTracking
  let x := stx[0].getId
  let e? := if x == leftSide then st.sides?.map (·.1) else if x == rightSide then st.sides?.map (·.2)
    else if x == theFirst then st.options?.map (·.1) else if x == theSecond then st.options?.map (·.2) else st.goal?
  let some e := e? | throwErrorAt stx "there is nothing here that this could be about"
  unless (collectFVars {} e).fvarIds.all (← getLCtx).contains do throwErrorAt stx "it is not clear what this is about"
  return e

/-- Undo what was tried, and also what it recorded. `restoreState` keeps the Lean and the details of a step
that did not work out. -/
def undo (saved : Tactic.SavedState) : TacticM Unit := saved.restore (restoreInfo := true)

/-- Apply a pure state transformer to the current `GoalTrackingState`. -/
def modifyGoalTracking (f : GoalTrackingState → GoalTrackingState) : TacticM Unit :=
  modifyEnv fun env => goalTrackingExt.modifyState env f

/-- `whole` is divided into `cases`. Every way to do that has to say so here. -/
def divideGoal (whole : MVarId) (cases : List MVarId) : TacticM Unit :=
  modifyGoalTracking fun gt => { gt with divided := gt.divided.push whole, caseBranchGoals := cases.foldl (·.insert ·) gt.caseBranchGoals }

/-! ## 2. InfoTree Recording (Implicit Details, Recorded Lean, Admitted Dependencies) -/

/-- The sentence that is carried out claims this. See `OnlyClaims`. -/
def noteClaim (claim : Expr) : TacticM Unit := do
  let last? := (← getLCtx).foldl (init := none) fun last? d => if d.isImplementationDetail then last? else some d.fvarId
  let claim ← instantiateMVars claim
  modifyGoalTracking fun gt => { gt with
    claims := gt.claims.push claim
    existences := if claim.consumeMData.isAppOf ``Exists then gt.existences.push (claim, last?) else gt.existences }

/-- Append an implicit child step (unfold, projection, or justification) to the current step's trace. What it claims is in `claims`, if it says one of the
claims of the step again: nothing can be told from its words later. -/
def recordImplicitDetail (kind : StepKind) (summary : Phrase) (leanTactic : String)
    (depth : Nat := 0) (isRead : Bool := false) (about? : Option Syntax := none) (claims : Array Expr := #[]) : TacticM Unit := do
  let step : InteractiveStep := {
    id := "", kind, text := summary.text, leanSpans := (about?.bind (syntaxRpcSpan? (← getFileMap))).toArray, nestingDepth := depth,
    tactic? := some leanTactic, sourceMode := .english, origin := .generated, folded := true,
    englishSource? := some summary.source, leanSource? := some leanTactic, isRead
  }
  Elab.pushInfoLeaf (.ofCustomInfo { stx := ← getRef, value := Dynamic.mk step })
  unless claims.isEmpty do
    Elab.pushInfoLeaf (.ofCustomInfo { stx := ← getRef, value := Dynamic.mk ({ claims := ← claims.mapM instantiateMVars } : SaidClaims) })

/-- How something goes in words, one sentence after another, each with the Lean that does it, or with all of it -/
structure InWords where
  sentences : Array (Phrase × Option String)

instance : Coe Phrase InWords := ⟨fun said => ⟨#[(said, none)]⟩⟩
instance : Coe String InWords := ⟨fun said => ⟨#[((said : Phrase), none)]⟩⟩

def InWords.record (how : InWords) (lean : String) : TacticM Unit :=
  for (said, own?) in how.sentences do recordImplicitDetail .justification said (own?.getD lean)

/-- The proof of `goal` as it is now. What a tactic has put into lemmas of its own is in it, since these are gone when Distill goes back to where it was. -/
def foundProof (goal : MVarId) : MetaM Expr := return readableProof (← getEnv) (← instantiateMVars (.mvar goal))

/-- What ends a proof or a case without a word of the author. It is about the last sentence, also if the next case has begun. -/
def recordAtEnd (summary : Phrase) (leanTactic : String) (claims : Array Expr := #[]) : TacticM Unit := do
  recordImplicitDetail .detail summary leanTactic (claims := claims) (about? := (← getGoalTracking).lastSentence?)

/-- Parse and elaborate a generated Distill English detail sentence against `stateForValidation?`.
If validation fails and a structured `fallbackSentence?` (e.g. without an unparsed reason clause)
is supplied, validates that before falling back to `explanation_unavailable`. Returns the sentence that
was valid. -/
def recordValidatedEnglishDetail (kind : StepKind) (engSentence : Phrase)
    (leanTactic : String) (stateForValidation? : Option Tactic.SavedState := none)
    (fallbackSentence? : Option Phrase := none) : TacticM (Option Phrase) := do
  if (← getGoalTracking).inDetailValidation then return none
  let env ← getEnv
  let saved ← saveState
  let savedMsgs ← Core.getMessageLog
  let savedInfo ← getInfoState
  let proofOf (sent : String) : TacticM (Option DetailProof) := do
    match Parser.runParserCategory env `distill_sentence sent with
    | .error _ => return none
    | .ok stx =>
      try
        Elab.withEnableInfoTree false do
          if let some st := stateForValidation? then restoreState st
          modifyGoalTracking fun gt => { gt with inDetailValidation := true, claims := #[] }
          Core.setMessageLog {}
          let goal ← getMainGoal
          evalTactic (Syntax.node .none ``dtSentence #[stx])
          let msgs ← Core.getMessageLog
          if msgs.toList.any fun m => m.severity == .error || m.severity == .warning then return none
          return some { sentence := sent, lctx := (← goal.getDecl).lctx, found := ← foundProof goal, claims := (← getGoalTracking).claims, isOfPassage := false }
      catch _ => return none
      finally
        restoreState saved
        setInfoState savedInfo
        Core.setMessageLog savedMsgs
  for sentence in #[engSentence] ++ fallbackSentence?.toArray do
    if let some found ← proofOf sentence.source then
      recordImplicitDetail kind sentence leanTactic (isRead := true)
      Elab.pushInfoLeaf (.ofCustomInfo { stx := ← getRef, value := Dynamic.mk found })
      return sentence
  recordImplicitDetail .explanationUnavailable
    s!"Explanation unavailable (Lean evidence: {leanTactic})" leanTactic
  return none

/-- Keep what `say` records for the reader as a detail of the current step, and find it when somebody opens the step: see `DetailsOnDemand`. Nothing in the
proof can depend on it. -/
def sayOnDemand (say : TacticM Unit) (about? : Option (Expr × Array Expr) := none) : TacticM Unit := do
  if (← getGoalTracking).inDetailValidation then return
  let (tacticCtx, termCtx, metaCtx, coreCtx) := (← readThe Tactic.Context, ← readThe Term.Context, ← readThe Meta.Context, ← readThe Core.Context)
  let (tactic, term, «meta», core) := (← getThe Tactic.State, ← getThe Term.State, ← getThe Meta.State, ← getThe Core.State)
  -- The step is over by then. So what is known of it stays, and not its messages, its time, or that it was stopped.
  let core := { core with messages := {}, infoState := { enabled := true }, snapshotTasks := #[], traceState := {} }
  let recorded : TacticM FoundDetails := do
    say
    let found := (← getInfoTrees).toArray.filterMap fun
      | .node (.ofCustomInfo { value, .. }) _ => some value
      | _ => none
    return { steps := found.filterMap (·.get? InteractiveStep), proofs := found.filterMap (·.get? DetailProof), claims := found.filterMap (·.get? SaidClaims) }
  let find : IO FoundDetails := do
    let recorded := withTimeLimit (coreCtx.maxHeartbeats / 1000) recorded (isLater := true)
    try (·.1) <$> (((recorded tacticCtx).run' tactic |>.run' termCtx term).run' metaCtx «meta» |>.toIO coreCtx core)
    catch _ =>
      let what := "Explanation unavailable"
      let step : InteractiveStep := {
        id := "", kind := .explanationUnavailable, text := #[.text what], leanSpans := #[], sourceMode := .english, origin := .generated, folded := true
        englishSource? := some what
      }
      return { steps := #[step] }
  Elab.pushInfoLeaf (.ofCustomInfo { stx := ← getRef, value := Dynamic.mk (← DetailsOnDemand.of find (← about?.mapM fun (claim, facts) => return (← instantiateMVars claim, ← facts.mapM instantiateMVars))) })

/-- A sentence of a passage, with what explains it -/
structure Explained where
  sentence : Phrase
  why : Array Explained := #[]
  deriving Inhabited

/-- Record these sentences as details of the current step, if Lean accepts them one after another from `start` on. Otherwise nothing is recorded: what is left
of a passage would have a gap. Returns whether they were recorded. Each sentence is read without what is below it, since an author can take it without that. And
what is below it is a passage in the same place, which is left out by itself if Lean does not accept it. -/
partial def recordPassage (kind : StepKind) (sentences : Array Explained) (start : Tactic.SavedState) (depth : Nat := 0) (about? : Option Syntax := none) : TacticM Bool := do
  if (← getGoalTracking).inDetailValidation then return false
  let env ← getEnv
  let saved ← saveState
  let savedMsgs ← Core.getMessageLog
  let savedInfo ← getInfoState
  let read : TacticM (Option (Array (String × Tactic.SavedState × DetailProof))) := do
    restoreState start
    -- What is to be shown is not for these sentences to show.
    let goal ← withMainContext (mkFreshExprSyntheticOpaqueMVar (mkConst ``False))
    setGoals [goal.mvarId!]
    modifyGoalTracking fun gt => { gt with goalOfClaim? := none }
    let mut lean := #[]
    for sentence in sentences do
      let .ok stx := Parser.runParserCategory env `distill_sentence sentence.sentence.source | return none
      let place ← saveState
      modifyGoalTracking fun gt => { gt with inDetailValidation := true, captured? := some #[], claims := #[] }
      Core.setMessageLog {}
      let goal ← getMainGoal
      evalTactic (Syntax.node .none ``dtSentence #[stx])
      if (← Core.getMessageLog).toList.any fun m => m.severity == .error || m.severity == .warning then return none
      lean := lean.push ("\n".intercalate ((← getGoalTracking).captured?.getD #[]).toList, place,
        ({ sentence := sentence.sentence.source, lctx := (← goal.getDecl).lctx, found := ← foundProof goal, claims := (← getGoalTracking).claims } : DetailProof))
    return lean
  let lean? ← try Elab.withEnableInfoTree false read catch _ => pure none
  restoreState saved
  setInfoState savedInfo
  Core.setMessageLog savedMsgs
  let some lean := lean? | return false
  for { sentence, why } in sentences, (text, place, found) in lean do
    recordImplicitDetail kind sentence text depth (isRead := true) about?
    Elab.pushInfoLeaf (.ofCustomInfo { stx := ← getRef, value := Dynamic.mk found })
    if !why.isEmpty then
      place.restore
      modifyGoalTracking fun gt => { gt with inDetailValidation := false }
      let here ← saveState
      restoreState saved
      discard <| recordPassage kind why here (depth + 1) about?
  return true

/-- Mark the current step as depending on an admitted hypothesis if `pf` references any admitted fvar. -/
def recordAdmittedDependency (pf : Expr) : TacticM Unit := do
  let admMap := (← getGoalTracking).admittedFVars
  if admMap.isEmpty then return ()
  let fvs := (Lean.collectFVars {} (← instantiateMVars pf)).fvarSet
  let mut deps : Array Nat := #[]
  for (fv, stepIdx) in admMap.toList do
    if fvs.contains fv && !deps.contains stepIdx then deps := deps.push stepIdx
  if !deps.isEmpty then
    Elab.pushInfoLeaf (.ofCustomInfo {
      stx := ← getRef
      value := Dynamic.mk (AdmittedDependency.mk (deps.qsort (· < ·)))
    })

/-- Record a concrete Lean tactic string emitted while elaborating the current English step. `place`
matters for a step with an indented section under it. -/
def recordLeanTactic (tac : String) (place : TacticPlace := .first) : TacticM Unit := do
  let gt ← getGoalTracking
  if gt.suppressTacticRecording then return ()
  let t := tac.trimAscii.toString
  if let some lines := gt.captured? then
    unless t.isEmpty do modifyGoalTracking fun gt => { gt with captured? := some (lines.push t) }
    return
  let place := if gt.isAtBlockEnd && place == .first then .last else place
  if !t.isEmpty then
    Elab.pushInfoLeaf (.ofCustomInfo {
      stx := ← getRef
      value := Dynamic.mk (RecordedLeanTactic.mk #[t] place)
    })

/-- Record the Lean for a move. See `Distill.Core.LeanForms`. -/
def recordMove (form : Name) (slots : List (String × String) := []) (place : TacticPlace := .first) :
    TacticM Unit := do
  recordLeanTactic (writeLean (← getEnv) form slots) place

/-- Record the Lean section wrapper (`·` or `have ... := by`) on an indented English section. -/
def recordSectionWrapper (w : RecordedSectionWrapper) : TacticM Unit := do
  if (← getGoalTracking).suppressTacticRecording then return ()
  Elab.pushInfoLeaf (.ofCustomInfo {
    stx := ← getRef
    value := Dynamic.mk w
  })

/-! ## 3. Justification Interface Types & Helpers -/

/-- A cited fact resolved to its syntax, elaborated proposition, proof term, and contributing fvars. -/
structure ResolvedFact where
  stx : Syntax
  prop : Expr
  pf : Expr
  fvarIds : Array FVarId
  /-- How Lean says the proof, if tactics found it. The proof itself can mention what only Lean has a name for. -/
  lean? : Option String := none
  deriving Inhabited

/-- What the words after "by" refer to. -/
inductive ResolvedReason where
  | none
  /-- "By injectivity of f" is also about the fact `about?`, which says that `f` is injective. -/
  | definition (stx : Syntax) (declName : Name) (about? : Option FVarId := .none)
  | theoremRef (stx : Syntax) (declName : Name)
  /-- "By the definition of S", for an `S` of this proof. One of these facts says what it is. -/
  | nameOf (stx : Syntax) (name : Name) (facts : Array FVarId)
  /-- A method such as arithmetic. Several can have the same name, and are tried in turn. -/
  | method (stx : Syntax) (phrase : String) (methods : Array Method)
  /-- "by the definition of subset and arithmetic" -/
  | several (parts : Array ResolvedReason)
  /-- Theorems that have the same name, such as `Nat.zero_add` and `Nat.add_zero`. One of them is meant. -/
  | choice (options : Array ResolvedReason)
  deriving Inhabited, BEq

partial def ResolvedReason.parts : ResolvedReason → Array ResolvedReason
  | .none => #[]
  | .several parts | .choice parts => parts.flatMap (·.parts)
  | r => #[r]

/-- Every way to choose one theorem for each name. -/
partial def ResolvedReason.readings : ResolvedReason → Array ResolvedReason
  | .choice options => options
  | .several parts => (parts.foldl (init := #[#[]]) fun out part =>
      out.flatMap fun before => part.readings.map (before.push ·)).map .several
  | r => #[r]

/-- The method that the reason names, and where. -/
def ResolvedReason.method? (r : ResolvedReason) : Option (Syntax × String × Array Method) :=
  r.parts.findSome? fun | .method stx phrase ms => some (stx, phrase, ms) | _ => Option.none

def ResolvedReason.theorems (r : ResolvedReason) : Array Name :=
  r.parts.filterMap fun | .theoremRef _ n => some n | _ => Option.none

/-- Output of the justification engine: kernel-checked proof term, facts/defs used,
and the derived Lean source (`Sum.inl termStr` or `Sum.inr tacticScript`). -/
structure JustificationResult where
  pf : Expr
  usedFVars : FVarIdSet
  usedDefs : Array Name
  recordedLean : Sum String String

/-- Collect all free-variable IDs referenced anywhere in `e`. -/
def exprFVarIds (e : Expr) : FVarIdSet :=
  (Lean.collectFVars {} e).fvarSet

/-- `HMul.hMul Int …` works on integers. -/
private def operationOn? (e : Expr) : Option (Name × Name) :=
  match e.getAppFn, e.getAppArgs[0]? with
  | .const operation _, some (Expr.const type _) =>
    if e.getAppNumArgs > 2 && operation != ``Eq then some (operation, type) else none
  | _, _ => none

/-- The operations in `e` that work on one type, such as multiplication of integers. -/
private partial def operationsOn (e : Expr) (found : Array (Name × Name) := #[]) : Array (Name × Name) :=
  match (e.find? fun s => (operationOn? s).any (!found.contains ·)).bind operationOn? with
  | some new => operationsOn e (found.push new)
  | none => found

/-- "transitive" for "transitivity", "disjoint" for "disjointness", "congruent" for "congruence" -/
def adjectivesOf (noun : String) : List String :=
  let ends (a b : String) := (noun.dropSuffix? a).map (·.toString ++ b)
  [ends "ence" "ent", ends "ivity" "ive", ends "etry" "etric", ends "ness" "", ends "ality" "al", ends "ility" "le",
    ends "ity" "", ends "ity" "e"].filterMap id

/-- Resolve a user-written "by the definition of X" or "by Y" phrase: a name in the registry, a
method, a Lean name, or several of these joined by "and". -/
partial def resolveReasonPhrase (stx : Syntax) (phrase : String) (isDef : Bool) :
    TacticM ResolvedReason := do
  let pLow := normalizePhrase phrase
  if pLow == "assumption" || pLow == "the assumption" || pLow == "hypothesis" ||
     pLow == "the hypothesis" || pLow == "the inductive hypothesis" ||
     pLow == "the induction hypothesis" || pLow == "induction hypothesis" ||
     pLow == "inductive hypothesis" || pLow == "our assumption" || pLow == "our hypothesis" then
    return .none
  if isDef then if let some reason ← byNameHere? phrase then return reason
  if let some reason ← resolveOne? phrase isDef then return reason
  -- "The definition of an odd number" is the definition of "odd", and says what is odd.
  if isDef then
    let words := phrase.splitOn " " |>.filter (!·.isEmpty)
    let words := if words.head?.any ["a", "an", "the"].contains then words.drop 1 else words
    if words.getLast?.any (endsNoun (← getEnv) ·) then
      if let some reason ← resolveOne? (" ".intercalate words.dropLast) isDef then return reason
    if let some reason ← resolveOne? (" ".intercalate words) isDef then return reason
    for word in adjectivesOf (" ".intercalate words) do
      if let some reason ← resolveOne? word isDef then return reason
  -- A name can have "and" in it, so look for the longest name first.
  let parts := phrase.splitOn " and "
  for i in (List.range parts.length).drop 1 |>.reverse do
    let first := " and ".intercalate (parts.take i)
    if let some first ← (do if let some here ← (if isDef then byNameHere? first else return none) then return some here else resolveOne? first isDef) then
      let rest := " and ".intercalate (parts.drop i)
      let name := ["the definition of ", "definition of "].findSome? (rest.dropPrefix? ·)
      let isName := (← withMainContext getLCtx).usesUserName (.mkSimple rest.trimAscii.toString)
      let rest ← resolveReasonPhrase stx ((name.map (·.toString)).getD rest) (name.isSome || (isDef && isName))
      -- "The definition of S and T" is the definition of both.
      return .several (first.parts ++ rest.parts)
  if let some reason ← byProperty? phrase then return reason
  -- "By definition of divides": Lean has no definition to unfold here that a reader would know. What the
  -- step needs is shown as a detail.
  if isDef then
    let nodes := (getConcepts (← getEnv)).nodes
    if (phrase :: adjectivesOf phrase).any fun word => [WordClass.verb, .adjective, .noun].any fun c =>
        nodes.contains (nextWord c.key word) then return .none
  if isDef && (← withMainContext getLCtx).usesUserName (.mkSimple phrase.trimAscii.toString) then
    throwErrorAt stx "nothing here says what '{phrase}' is"
  throwErrorAt stx "unknown Distill concept or theorem '{phrase}'"
where
  /-- "By the definition of S", after "Let S = {x ∈ A | x > 0}", "f(x) = x + 1 for all x" or "x ∈ S if and only if x > 0". -/
  byNameHere? (phrase : String) : TacticM (Option ResolvedReason) := do
    let g :: _ ← getGoals | return none
    g.withContext do
      let name := Name.mkSimple phrase.trimAscii.toString
      let some d := (← getLCtx).findFromUserName? name | return none
      if d.isImplementationDetail then return none
      let x := d.toExpr
      -- `S`, `f y` and `y ∈ S`
      let isAbout (e : Expr) : Bool := e == x || e.getAppFn == x || (e.isAppOfArity ``Membership.mem 5 && e.getArg! 3 == x)
      let facts ← ((← getLCtx).decls.toArray.filterMap id).filterM fun h => do
        if h.isImplementationDetail || !(← isProp h.type) then return false
        let rec saysWhat (said : Expr) : Bool :=
          let said := said.consumeMData.getForallBody.consumeMData
          if let some (p, q) := said.and? then saysWhat p || saysWhat q else
          match (said.eq?.map (·.2)) <|> said.iff? with
          | some (a, b) => (isAbout a && !b.containsFVar d.fvarId) || (isAbout b && !a.containsFVar d.fvarId)
          | none => false
        return saysWhat (← instantiateMVars h.type)
      if facts.isEmpty && !d.isLet then return none
      return some (.nameOf stx name (facts.map (·.fvarId)))
  /-- "By transitivity" is by the definition of "transitive", or by a theorem such as "transitivity of the
  order". "By injectivity of f" also says that `f` is injective, which has to be known. -/
  byProperty? (phrase : String) : TacticM (Option ResolvedReason) := do
    let env ← getEnv
    let name :: of_ := phrase.splitOn " of " | return none
    let known ← match ← getGoals with
      | [] => pure #[]
      | g :: _ => g.withContext do
        let facts := (← getLCtx).decls.toArray.filterMap (·.map (·.type))
        reachableConcepts env <$> (facts.push (← g.getType)).mapM (instantiateMVars ·)
    for adjective in adjectivesOf name do
      let decls := (conceptsSaid env (nextWord WordClass.adjective.key adjective)).filterMap (·.decl?)
      let decls := decls ++ (findByPhrase env adjective).map (·.declName)
      let known? := decls.find? known.contains
      let some decl := known? <|> (if of_.isEmpty then none else decls[0]?) | continue
      let mut about? := none
      unless of_.isEmpty do
        let said := s!"{" of ".intercalate of_} is {adjective}"
        let .ok claim := Parser.runParserCategory env `distill_prop said | return none
        let elaborated := withMainContext <| Term.withoutErrToSorry do
          Tactic.elabTermEnsuringType (← distillPropToTerm claim) (mkSort Level.zero)
        -- "By commutativity of addition" is not about something here that is commutative.
        let some claim ← (if known?.isSome then some <$> elaborated else observing? elaborated) | continue
        let holds ← withMainContext do
          (← getLCtx).findDeclRevM? fun d => do
            return if !d.isImplementationDetail && (← withReducible (isDefEq d.type claim)) then some d else none
        let some fact := holds | throwErrorAt stx "nothing here says that {said}"
        about? := some fact.fvarId
      addConstInfo stx decl
      return some (.definition stx decl about?)
    if !of_.isEmpty then return none
    let theorems := (nameRegistryExt.getState env).byPhrase.fold (init := #[]) fun found key entries =>
      if key.startsWith s!"{normalizePhrase name} of " then
        found ++ (entries.filter (·.kind.isTheorem)).map (·.declName) else found
    return if theorems.isEmpty then none else some (.choice (theorems.map (.theoremRef stx ·)))
  resolveOne? (phrase : String) (isDef : Bool) : TacticM (Option ResolvedReason) := do
    let env ← getEnv
    let entries := findByPhrase env phrase
    let meant ← if entries.size ≤ 1 then pure entries else pickMeaning entries
    if meant.size > 1 then return some (.choice (meant.map (.theoremRef stx ·.declName)))
    if let some entry := meant[0]? then
      addConstInfo stx entry.declName
      if isDef then return some (.definition stx entry.declName)
      return some (if entry.kind.isTheorem then .theoremRef stx entry.declName else .definition stx entry.declName)
    if !isDef then
      let methods := methodsNamed env phrase
      if !methods.isEmpty then return some (.method stx phrase methods)
    -- "The definition of field" for `class Field`: a name is a word here, as it is everywhere.
    let words := (phrase.splitOn " ").filter (!·.isEmpty) |>.mapIdx fun i w => if i == 0 then w.decapitalize else w
    let named := namesOfWords env (wordNamespaces (← getCurrNamespace) (← getOpenDecls)) words
    if named.size > 1 then
      throwErrorAt stx "'{phrase}' can mean {" or ".intercalate (named.toList.map (toString ·.1))}. Write that name to say which one."
    if let some (decl, _) := named[0]? then
      addConstInfo stx decl
      return some (.definition stx decl)
    -- A theorem without a name in English has the words of its Lean name: "union comm" is `union_comm`.
    let trimmed := phrase.trimAscii.toString.replace " " "_"
    if !trimmed.isEmpty then
      try
        let resolved ← resolveGlobalConstNoOverload (mkIdent trimmed.toName)
        addConstInfo stx resolved
        if isDef then return some (.definition stx resolved)
        return match ← classifyDeclKindM resolved with
          | .theorem => some (.theoremRef stx resolved)
          | _ => some (.definition stx resolved)
      catch _ => pure ()
    return none
  /-- Of several things with the same name, the one that the goal and the known facts are about. If those
  are several theorems, the step says which one: the one that proves it. -/
  pickMeaning (entries : Array NameEntry) : TacticM (Array NameEntry) := do
    let env ← getEnv
    let known ← match ← getGoals with
      | [] => pure #[]
      | g :: _ => g.withContext do
        let facts := (← getLCtx).decls.toArray.filterMap (·.map (·.type))
        (facts.push (← g.getType)).mapM (instantiateMVars ·)
    let concepts := reachableConcepts env known
    let constants := known.flatMap (·.getUsedConstants)
    let isRelevant (e : NameEntry) : Bool :=
      if e.kind.isTheorem then
        let about := (saidBy? env e.declName).elim #[] fun ci => reachableConcepts env #[ci.type]
        about.all concepts.contains
      else concepts.contains e.declName || constants.contains e.declName
    let relevant := entries.filter isRelevant
    if relevant.size == 1 then return relevant
    -- "associativity of multiplication" is about the numbers that are multiplied here, or else about
    -- the numbers that are here.
    let operations (es : Array Expr) := (es.flatMap (operationsOn ·)).toList
    let typesOf (e : NameEntry) := (saidBy? env e.declName).elim #[] fun ci => operationsOn ci.type
    let here := operations known
    let types := known.flatMap (·.getUsedConstants)
    for fits in [fun e => (typesOf e).all here.contains, fun e => (typesOf e).all (types.contains ·.2)] do
      let fitting := relevant.filter fun e => !(typesOf e).isEmpty && fits e
      if fitting.size == 1 || (!fitting.isEmpty && fitting.size ≤ 8 && fitting.all (·.kind.isTheorem)) then
        return fitting
    do
      let names := " or ".intercalate (entries.toList.map (toString ·.declName))
      throwErrorAt stx "'{phrase}' can mean {names}. Write that name to say which one."

end Distill.English
