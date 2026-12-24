import Distill.English.FalseFor
import Lean
import Distill.Core.Registry
import Distill.Core.Context
import Distill.Core.Document
import Distill.Core.Formula
import Distill.English.PropElab
import Distill.English.Methods
import Distill.English.Routine
import Distill.English.Suggest
import Distill.Core.LeanForms

/-!
# Distill English Automation & Justification Interface

Domain-agnostic, bounded proof-step justification in three clean layers:
1. **Direct match / projection** from context or cited facts (`tryDirectMatch`).
2. **Explicitly cited definition unfolding / theorem application** (`applyCitedReason`).
3. **Bounded closer** (registry-tracked `dsimp`, concrete closing tactics, local universal lemmas,
   registered `@[distill_ext]`).
4. **Methods** that a library brings (`Distill.English.Methods`), if none was cited.

A reason that names a method runs that method instead of all this.

Returns `JustificationResult` (proof `Expr`, used `FVarId`s, used definitions, and derived
recorded Lean term/tactic), enforcing `must_use` citation checks and rollback-safe tracking.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

/-! ## 1. Rollback-Safe Per-Proof Tracking State -/

/-- Per-step elaboration tracking state stored inside `GoalTrackingExt` during a `distill` block. -/
structure GoalTrackingState where
  declName? : Option Name := none
  rootGoal? : Option MVarId := none
  lastClosedGoal? : Option MVarId := none
  pendingSubgoals : Array (MVarId × Expr) := #[]
  closedSubgoalTypes : Array (MVarId × Expr) := #[]
  /-- Goals about all objects, before a step introduced them. -/
  generalGoals : Array MVarId := #[]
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
  /-- Lean that is recorded in one piece, for a claim with a proof in the same sentence. -/
  captured? : Option (Array String) := none
  /-- What a counterexample has to do. The writer can leave it to the reader if it is routine. -/
  owed : Array Expr := #[]
  /-- The last goal was closed by a claim that says it in other words: `n ∣ a - b` for `a ≡ b (mod n)`. -/
  closedInOtherWords : Bool := false
  /-- "Case 1." was said, and the next sentence says what is supposed in it. -/
  caseOpens? : Option Nat := none
  /-- The case that the steps are in, if they are not indented: its first sentence, how many goals there
  were with it, and what was known. -/
  flatCase? : Option (Syntax × Nat × LocalContext) := none
  /-- The facts "if P, then Q" that sentences gave, with the numbers of these sentences, for "otherwise". -/
  conditionals : Array (FVarId × Nat × Syntax) := #[]
  /-- What a strong induction is on. The sentence after it can give that another name. -/
  strongObjects : Array FVarId := #[]
  /-- What each induction is on, and what that is in the base cases. -/
  inductionObjects : Array (Name × Array String) := #[]
  /-- What was known before each of the last sentences that added something, the latest first. -/
  knownBefore : List LocalContext := []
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

/-! ## 2. InfoTree Recording (Implicit Details, Recorded Lean, Admitted Dependencies) -/

/-- Append an implicit child step (unfold, projection, or justification) to the current step's trace. -/
def recordImplicitDetail (kind : StepKind) (summary : Phrase) (leanTactic : String)
    (depth : Nat := 0) : TacticM Unit := do
  let step : InteractiveStep := {
    id := "", kind, text := summary.text, leanSpans := #[], nestingDepth := depth,
    tactic? := some leanTactic, sourceMode := .english, origin := .generated, folded := true,
    englishSource? := some summary.source, leanSource? := some leanTactic
  }
  Elab.pushInfoLeaf (.ofCustomInfo { stx := ← getRef, value := Dynamic.mk step })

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
  let tryValidate (sent : String) : TacticM Bool := do
    match Parser.runParserCategory env `distill_sentence sent with
    | .error _ => return false
    | .ok stx =>
      try
        Elab.withEnableInfoTree false do
          if let some st := stateForValidation? then restoreState st
          modifyGoalTracking fun gt => { gt with inDetailValidation := true }
          Core.setMessageLog {}
          evalTactic (Syntax.node .none ``dtSentence #[stx])
          let msgs ← Core.getMessageLog
          return msgs.toList.all fun m => m.severity != .error && m.severity != .warning
      catch _ => return false
      finally
        restoreState saved
        setInfoState savedInfo
        Core.setMessageLog savedMsgs
  if ← tryValidate engSentence.source then
    recordImplicitDetail kind engSentence leanTactic
    return engSentence
  if let some fb := fallbackSentence? then
    if ← tryValidate fb.source then
      recordImplicitDetail kind fb leanTactic
      return fb
  recordImplicitDetail .explanationUnavailable
    s!"Explanation unavailable (Lean evidence: {leanTactic})" leanTactic
  return none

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

/-! ## 3. Proof Term Formatting & Cleaning -/

private def finalizeRecordedProof (pf : Expr) (recordedTac? : Option String) :
    MetaM (Sum String String) := do
  let cleanPf := stripDistillCites (← instantiateMVars pf)
  if ← isSimpleProofExpr cleanPf then
    let pfStr ← try formatCleanProofTerm cleanPf catch _ => pure ""
    if !pfStr.isEmpty then return .inl pfStr
  match recordedTac? with
  | some tac => return .inr tac
  | none =>
    if ← isCleanProofExpr cleanPf then
      let pfStr ← try formatCleanProofTerm cleanPf catch _ => pure ""
      if !pfStr.isEmpty then return .inl pfStr
    return .inr "assumption"

/-! ## 4. Justification Interface Types & Helpers -/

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

/-- The variables of the current context that are not facts, such as `x` and `A`. Every
declaration is only looked at once per proof: new ones come last, so stop at the first known one. -/
private def dataVariables : TacticM (Array FVarId) := do
  let lctx ← getLCtx
  let known := (← getGoalTracking).knownDecls
  let mut new : Array LocalDecl := #[]
  let mut i := lctx.decls.size
  while i > 0 do
    i := i - 1
    if let some d := lctx.decls[i]! then
      if known.contains d.fvarId then break
      new := new.push d
  let isData ← new.filterM fun d => return d.isImplementationDetail || !(← isProp d.type)
  modifyGoalTracking fun gt => { gt with
    knownDecls := new.foldl (·.insert ·.fvarId) gt.knownDecls
    dataVars := gt.dataVars ++ isData.reverse.map (·.fvarId) }
  return (← getGoalTracking).dataVars.filter lctx.contains

/-- The goal `g` without the facts that are neither in `keep` nor mentioned by what is left. -/
private def clearUncited (g : MVarId) (keep : Array FVarId) : TacticM MVarId := g.withContext do
  let target ← instantiateMVars (← g.getType)
  let lctx := relevantLCtx (← getLCtx) target (keep ++ (← dataVariables))
  let insts := (← getLocalInstances).filter (lctx.contains ·.fvar.fvarId!)
  let g' ← mkFreshExprMVarAt lctx insts target .syntheticOpaque (← g.getTag)
  g.assign g'
  return g'.mvarId!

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

/-- "transitive" for "transitivity", "disjoint" for "disjointness" -/
def adjectivesOf (noun : String) : List String :=
  let ends (a b : String) := (noun.dropSuffix? a).map (·.toString ++ b)
  [ends "ivity" "ive", ends "etry" "etric", ends "ness" "", ends "ality" "al", ends "ility" "le",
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
  if let some reason ← resolveOne? phrase isDef then return reason
  -- "The definition of an odd number" is the definition of "odd", and says what is odd.
  if isDef then
    let words := phrase.splitOn " " |>.filter (!·.isEmpty)
    let words := if words.head?.any ["a", "an", "the"].contains then words.drop 1 else words
    if words.getLast?.any (endsNoun (← getEnv) ·) then
      if let some reason ← resolveOne? (" ".intercalate words.dropLast) isDef then return reason
    if let some reason ← resolveOne? (" ".intercalate words) isDef then return reason
  -- A name can have "and" in it, so look for the longest name first.
  let parts := phrase.splitOn " and "
  for i in (List.range parts.length).drop 1 |>.reverse do
    let first := " and ".intercalate (parts.take i)
    if let some first ← resolveOne? first isDef then
      let rest := " and ".intercalate (parts.drop i)
      let name := ["the definition of ", "definition of "].findSome? (rest.dropPrefix? ·)
      let rest ← resolveReasonPhrase stx ((name.map (·.toString)).getD rest) name.isSome
      return .several (first.parts ++ rest.parts)
  if let some reason ← byProperty? phrase then return reason
  -- "By definition of divides": Lean has no definition to unfold here that a reader would know. What the
  -- step needs is shown as a detail.
  if isDef then
    let nodes := (getConcepts (← getEnv)).nodes
    if (phrase :: adjectivesOf phrase).any fun word => [WordClass.verb, .adjective, .noun].any fun c =>
        nodes.contains (nextWord c.key word) then return .none
  throwErrorAt stx "unknown Distill concept or theorem '{phrase}'"
where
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
        found ++ (entries.filter (·.kind == .theorem)).map (·.declName) else found
    return if theorems.isEmpty then none else some (.choice (theorems.map (.theoremRef stx ·)))
  resolveOne? (phrase : String) (isDef : Bool) : TacticM (Option ResolvedReason) := do
    let env ← getEnv
    let entries := findByPhrase env phrase
    let meant ← if entries.size ≤ 1 then pure entries else pickMeaning entries
    if meant.size > 1 then return some (.choice (meant.map (.theoremRef stx ·.declName)))
    if let some entry := meant[0]? then
      addConstInfo stx entry.declName
      if isDef then return some (.definition stx entry.declName)
      return match entry.kind with
        | .theorem => some (.theoremRef stx entry.declName)
        | _ => some (.definition stx entry.declName)
    if !isDef then
      let methods := methodsNamed env phrase
      if !methods.isEmpty then return some (.method stx phrase methods)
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
      if e.kind == .theorem || e.kind == .lemma_ then
        let about := (env.find? e.declName).elim #[] fun ci => reachableConcepts env #[ci.type]
        about.all concepts.contains
      else concepts.contains e.declName || constants.contains e.declName
    let relevant := entries.filter isRelevant
    if relevant.size == 1 then return relevant
    -- "associativity of multiplication" is about the numbers that are multiplied here, or else about
    -- the numbers that are here.
    let operations (es : Array Expr) := (es.flatMap (operationsOn ·)).toList
    let typesOf (e : NameEntry) := (env.find? e.declName).elim #[] fun ci => operationsOn ci.type
    let here := operations known
    let types := known.flatMap (·.getUsedConstants)
    for fits in [fun e => (typesOf e).all here.contains, fun e => (typesOf e).all (types.contains ·.2)] do
      let fitting := relevant.filter fun e => !(typesOf e).isEmpty && fits e
      if fitting.size == 1 || (!fitting.isEmpty && fitting.size ≤ 8 && fitting.all (·.kind == .theorem)) then
        return fitting
    do
      let names := " or ".intercalate (entries.toList.map (toString ·.declName))
      throwErrorAt stx "'{phrase}' can mean {names}. Write that name to say which one."

/-- Check whether `declName` was actually unfolded/used by `pf : claimType`. -/
private partial def stripIdAndBeta (e : Expr) : Expr :=
  let e := e.headBeta
  if e.isAppOfArity ``id 2 then stripIdAndBeta e.appArg! else e

/-- Return `true` if `declName` (or one of its unfolded helpers) appears in `pf`, `claimType`, or local types. -/
def isDefUsedInProof (declName : Name) (pf claimType : Expr) : MetaM Bool := do
  let pf := stripIdAndBeta (← instantiateMVars pf)
  let claimType ← instantiateMVars claimType
  if pf.getUsedConstants.any (·.getPrefix == declName) then return true
  withCanUnfoldPred (fun cfg info =>
    if info.name == declName then pure false else Meta.canUnfoldDefault cfg info) do
    resetCache
    try
      check pf
      return !(← isDefEq (← inferType pf) claimType)
    catch _ => return true

/-- Collect constants used by `pf`, transitively expanding private/auxiliary helper definitions. -/
def usedConstantsUnfoldingAux (env : Environment) (pf : Expr) : Array Name := Id.run do
  let mut out : Array Name := #[]
  let mut seen : NameSet := {}
  let mut work : List Name := pf.getUsedConstants.toList
  let mut fuel := 64
  while !work.isEmpty && fuel > 0 do
    fuel := fuel - 1
    match work with
    | [] => break
    | c :: rest =>
      work := rest
      if seen.contains c then continue
      seen := seen.insert c
      let short := match c with | .str _ tail => tail | _ => c.toString
      if short.startsWith "_proof_" then
        if let some ci := env.find? c then
          let val? := match ci with
            | .thmInfo ti => some ti.value
            | .defnInfo di => some di.value
            | _ => none
          if let some v := val? then work := v.getUsedConstants.toList ++ work
      else out := out.push c
  return out

/-- Infer the English phrase and definition flag for the primary reason actually used by `pf`. -/
def inferUsedReason? (reason : ResolvedReason) (exprs : Array Expr) (claimType pf : Expr) :
    MetaM (Option (String × Bool)) := do
  let env ← getEnv
  let pfConsts := usedConstantsUnfoldingAux env pf
  match reason with
  | .theoremRef _ dn =>
    if pfConsts.contains dn then
      if let some e := findByDecl? env dn then return some (e.phrase, false)
  | .definition _ dn _ =>
    if ← isDefUsedInProof dn pf claimType then
      if let some e := findByDecl? env dn then return some (e.phrase, true)
  | _ => pure ()
  for c in pfConsts do
    if let some e := findByDecl? env c then
      if e.kind == .theorem then return some (e.phrase, false)
  let mut allC := pfConsts
  for e in exprs do allC := allC ++ e.getUsedConstants
  let mut seen : Array Name := #[]
  for c in allC do
    let cand? : Option (Name × String) :=
      match findByDecl? env c with
      | some e =>
        let isTypeCtor := match env.find? c with
          | some ci =>
            let rec endsInSort : Expr → Bool
              | .sort _ => true
              | .forallE _ _ b _ => endsInSort b
              | _ => false
            endsInSort ci.type
          | none => false
        if e.kind == .definition && !isTypeCtor then some (c, e.phrase) else none
      | none => (instanceConcept? env c).map fun e => (e.declName, e.phrase)
    if let some (dn, phrase) := cand? then
      if !seen.contains dn then
        seen := seen.push dn
        if ← isDefUsedInProof dn pf claimType then return some (phrase, true)
  return none

/-- The parts of `h : P ∧ Q` that `pf` uses, such as `h.2`, or `h` itself if it is used as a whole. -/
private partial def usedPartsOf (pf h : Expr) : Array Expr := Id.run do
  let isPart (e : Expr) : Bool := e.isAppOfArity ``And.left 3 || e.isAppOfArity ``And.right 3 || e.isProj
  let rec root (e : Expr) : Expr := match e with
    | .proj _ _ e => root e
    | e => if isPart e then root e.appArg! else e
  let mut parts := #[]
  let mut rest := #[pf]
  let mut seen : Std.HashSet Expr := {}
  while !rest.isEmpty do
    let e := rest.back!
    rest := rest.pop
    if seen.contains e || !e.hasFVar then continue
    seen := seen.insert e
    if e == h || isPart e && root e == h then parts := parts.push e; continue
    rest := rest ++ match e with
      | .app f a => #[f, a]
      | .lam _ t b _ | .forallE _ t b _ => #[t, b]
      | .letE _ t v b _ => #[t, v, b]
      | .mdata _ e | .proj _ _ e => #[e]
      | _ => #[]
  return if parts.contains h then #[h] else parts

/-- The hypotheses used in `pf`, by what they say. Each is given once. -/
def usedFacts (pf : Expr) : MetaM (Array Formula) := do
  let pf ← instantiateMVars pf
  let mut facts : Array Formula := #[]
  let mut said : Array String := #[]
  for ld in usedDecls (← getLCtx) pf do
    if !ld.isImplementationDetail && (← try isProp ld.type catch _ => pure false) then
      let types ← if ld.type.consumeMData.isAppOfArity ``And 2 then
          (usedPartsOf pf ld.toExpr).mapM fun part => do instantiateMVars (← inferType part)
        else pure #[ld.type]
      for type in types do
        let fact ← Formula.of type
        let source ← fact.print
        if !source.isEmpty && !said.contains source then
          said := said.push source
          facts := facts.push fact
  return facts

/-- Record how `claim` follows from `facts` as a detail of the current step. `reason?` is a name, and
whether it is of a definition. If it does not make a sentence, a detail says less, unless it `needsReason`.
Returns the detail. -/
def recordDetail (kind : StepKind) (facts : Array Formula) (claim : Expr)
    (reason? : Option (String × Bool)) (derivation : String) (stateBefore : Tactic.SavedState)
    (needsReason := false) : TacticM (Option Phrase) := do
  let said ← (← Formula.of claim).asClaim
  if said.source.isEmpty then return none
  -- "Since x ∈ C, we have that x ∈ C" explains nothing.
  if reason?.isNone && facts.any (·.expr == claim) then return none
  let known ← sayFacts facts
  let sentence (by_ : String) : Phrase := Phrase.oneLine <|
    say (if facts.isEmpty then "We have that {claim}{by}." else "Since {facts}, we have that {claim}{by}.")
      [("facts", known), ("claim", said), ("by", by_)]
  let lean := s!"have : {← ppExprOneLine claim} := {derivation}"
  match reason? with
  | none => recordValidatedEnglishDetail kind (sentence "") lean (some stateBefore)
  | some (name, isDef) =>
    let by_ := if isDef then s!" by the definition of {name}" else s!" by {name}"
    recordValidatedEnglishDetail kind (sentence by_) lean (some stateBefore)
      (if needsReason then none else some (sentence ""))

/-- Record how `claim` follows from `facts` by the proof `pf`. -/
def recordDerivation (kind : StepKind) (facts : Array Formula) (claim pf : Expr)
    (reason : ResolvedReason) (stateBefore : Tactic.SavedState) : TacticM Unit := do
  let reason? ← inferUsedReason? reason ((facts.map (·.expr)).push claim) claim pf
  let term ← try formatCleanProofTerm pf catch _ => pure "assumption"
  discard <| recordDetail kind facts claim reason? term stateBefore

/-! ## 5. Layer 1: Direct Match & Projection -/

private def matchExprForProp (hExpr hType target : Expr) (depth : Nat := 3) :
    MetaM (Option Expr) := do
  if ← isDefEq hType target then return some hExpr
  let ty ← whnf hType
  if ty.isAppOfArity ``And 2 then
    let lhs := ty.appFn!.appArg!
    let rhs := ty.appArg!
    if ← isDefEq lhs target then return some (← mkAppM ``And.left #[hExpr])
    if ← isDefEq rhs target then return some (← mkAppM ``And.right #[hExpr])
    if depth > 0 then
      let leftPf ← mkAppM ``And.left #[hExpr]
      if let some pL ← matchExprForProp leftPf lhs target (depth - 1) then return some pL
      let rightPf ← mkAppM ``And.right #[hExpr]
      if let some pR ← matchExprForProp rightPf rhs target (depth - 1) then return some pR
  if ty.isAppOfArity ``Eq 3 then
    let symmPf ← mkAppM ``Eq.symm #[hExpr]
    if ← isDefEq (← inferType symmPf) target then return some symmPf
  return none

/-- Find a single hypothesis in `lctx` matching `target`, preferring direct match over projection
and non-admitted over admitted hypotheses. -/
private def findLocalMatch (target : Expr) :
    MetaM (Option (Expr × Array FVarId × Option Expr)) := do
  let admMap := (← getGoalTracking).admittedFVars
  let target ← instantiateMVars target
  -- Usually the fact was stated in the same words, which is much cheaper to check.
  let sameWords := (← getLCtx).findDeclRev? fun d =>
    if d.type == target && !d.isImplementationDetail && !admMap.contains d.fvarId then some d else none
  if let some d := sameWords then return some (mkFVar d.fvarId, #[d.fvarId], none)
  let decls := (← getLCtx).decls.toList.reverse.filterMap id |>.filter (!·.isImplementationDetail)
  let groups := [decls.filter (!admMap.contains ·.fvarId), decls.filter (admMap.contains ·.fvarId)]
  for group in groups do
    for decl in group do
      if ← isDefEq decl.type target then
        return some (mkFVar decl.fvarId, #[decl.fvarId], none)
  for group in groups do
    for decl in group do
      if let some pf ← matchExprForProp (mkFVar decl.fvarId) decl.type target 3 then
        return some (pf, #[decl.fvarId], some decl.type)
  return none

/-- Fast 1-step direct proof attempts: `exact`, `False.elim`, `And.intro`, modus ponens,
`And.left`/`right`, `Or.inl`/`inr`, cited theorem application, and bounded `And`/`Or`/`Exists`. -/
private def tryDirectMatch (factExprs : Array Expr) (reason : ResolvedReason) (g : MVarId)
    (fuel : Nat := 2) : TacticM Bool :=
  g.withContext do
    let target ← g.getType
    for fe in factExprs do
      let ty ← inferType fe
      if ← isDefEq ty target then g.assign fe; return true
      if (← whnf ty).isConstOf ``False then
        g.assign (← mkAppOptM ``False.elim #[some target, some fe]); return true
    -- The part `f x = f x` of a fact with a witness holds without a reason.
    if let some (_, a, b) := target.eq? then
      if ← withReducible (isDefEq a b) then g.assign (← mkEqRefl a); return true
    if factExprs.size >= 2 then
      -- "P and Q" from a fact for each part.
      if let some (p, q) := (← whnf target).and? then
        let factFor? (part : Expr) : TacticM (Option Expr) := factExprs.findM? fun fe => do isDefEq (← inferType fe) part
        if let some hp ← factFor? p then
          if let some hq ← factFor? q then
            g.assign (mkApp4 (mkConst ``And.intro) p q hp hq)
            return true
      for f1 in factExprs do
        let f1Ty ← whnf (← inferType f1)
        if f1Ty.isForall then
          for f2 in factExprs do
            let f2Ty ← inferType f2
            let s2 ← saveState
            try
              let xMvar ← mkFreshExprMVar (some f1Ty.bindingDomain!)
              let body1 ← whnf (f1Ty.bindingBody!.instantiate1 xMvar)
              if body1.isForall then
                if ← isDefEq body1.bindingDomain! f2Ty then
                  if ← isDefEq (body1.bindingBody!.instantiate1 f2) target then
                  let cand ← instantiateMVars (mkAppN f1 #[xMvar, f2])
                  if !cand.hasExprMVar then g.assign cand; return true
            catch _ => pure ()
            restoreState s2
            let s3 ← saveState
            try
              if ← isDefEq f1Ty.bindingDomain! f2Ty then
                if ← isDefEq (f1Ty.bindingBody!.instantiate1 f2) target then
                  let cand ← instantiateMVars (mkApp f1 f2)
                  if !cand.hasExprMVar then g.assign cand; return true
            catch _ => pure ()
            restoreState s3
    for fe in factExprs do
      for fn in [``And.left, ``And.right, ``Or.inl, ``Or.inr] do
        let s ← saveState
        try
          let cand ← mkAppM fn #[fe]
          if ← isDefEq (← inferType cand) target then
            let cand ← instantiateMVars cand
            if !cand.hasExprMVar then g.assign cand; return true
        catch _ => pure ()
        restoreState s
    if let .theoremRef _ declName := reason then
      let s ← saveState
      try
        let cand ← mkAppM declName factExprs
        if ← isDefEq (← inferType cand) target then
          let cand ← instantiateMVars cand
          if !cand.hasExprMVar then g.assign cand; return true
      catch _ => pure ()
      restoreState s
    let tgtWhnf ← whnf target
    if h : fuel > 0 then
      if tgtWhnf.isAppOfArity ``And 2 then
        let s ← saveState
        try
          let mL ← mkFreshExprMVar tgtWhnf.appFn!.appArg!
          let mR ← mkFreshExprMVar tgtWhnf.appArg!
          if (← tryDirectMatch factExprs .none mL.mvarId! (fuel - 1)) &&
             (← tryDirectMatch factExprs .none mR.mvarId! (fuel - 1)) then
            let cand ← mkAppM ``And.intro #[← instantiateMVars mL, ← instantiateMVars mR]
            if !cand.hasExprMVar then g.assign cand; return true
        catch _ => pure ()
        restoreState s
      if tgtWhnf.isAppOfArity ``Or 2 then
        for (ctor, side) in [(``Or.inl, tgtWhnf.appFn!.appArg!), (``Or.inr, tgtWhnf.appArg!)] do
          let s ← saveState
          try
            let mS ← mkFreshExprMVar side
            if ← tryDirectMatch factExprs .none mS.mvarId! (fuel - 1) then
              let cand ← mkAppM ctor #[← instantiateMVars mS]
              if ← isDefEq (← inferType cand) target then
                let cand ← instantiateMVars cand
                if !cand.hasExprMVar then g.assign cand; return true
          catch _ => pure ()
          restoreState s
      if tgtWhnf.isAppOfArity ``Exists 2 then
        let pred := tgtWhnf.appArg!
        for decl in (← getLCtx).decls.toList.reverse.filterMap id do
          if !decl.isImplementationDetail && !(← isProp decl.type) then
            let w := mkFVar decl.fvarId
            let s ← saveState
            try
              let m ← mkFreshExprSyntheticOpaqueMVar (mkApp pred w).headBeta
              if ← tryDirectMatch factExprs reason m.mvarId! (fuel - 1) then
                let bodyPf ← instantiateMVars m
                let cand ← mkAppOptM ``Exists.intro #[none, some pred, some w, some bodyPf]
                if ← isDefEq (← inferType cand) target then
                  let cand ← instantiateMVars cand
                  if !cand.hasExprMVar then g.assign cand; return true
            catch _ => pure ()
            restoreState s
    return false
termination_by fuel

/-! ## 6. Layer 2 & Layer 3: Cited Unfolding/Theorem + Bounded Closer -/

/-- Run `dsimpGoalWithRegistryTracked` and discard the list of unfolded definition names. -/
def dsimpGoalWithRegistry (g : MVarId) : TacticM MVarId :=
  return (← dsimpGoalWithRegistryTracked g).1

private def runConcreteCloser : TacticM String := do
  let tryTac (mkStx : TacticM (TSyntax `tactic)) : TacticM Bool := do
    let s ← saveState
    let messages ← Core.getMessageLog
    try
      evalTactic (← mkStx)
      -- What Lean says about the tactic is not about the sentence.
      Core.setMessageLog messages
      if (← getGoals).isEmpty then return true
      restoreState s; return false
    catch _ => restoreState s; return false
  if ← tryTac `(tactic| assumption) then return "assumption"
  if ← tryTac `(tactic| rfl) then return "rfl"
  if ← tryTac `(tactic| (left; assumption)) then return "left; assumption"
  if ← tryTac `(tactic| (right; assumption)) then return "right; assumption"
  if ← tryTac `(tactic| (constructor <;> assumption)) then return "constructor <;> assumption"
  if !distill.directReasons.get (← getOptions) then
    if ← tryTac `(tactic| (exfalso; assumption)) then return "exfalso; assumption"
  for d in (← getLCtx).decls.toList.reverse.filterMap id do
    if !d.isImplementationDetail && !d.userName.hasMacroScopes && d.type.isAppOfArity ``Eq 3 then
      let hId := mkIdent d.userName
      if ← tryTac `(tactic| rw [$hId:ident]) then return s!"rw [{d.userName}]"
      if ← tryTac `(tactic| rw [← $hId:ident]) then return s!"rw [← {d.userName}]"
      if ← tryTac `(tactic| (rw [$hId:ident]; assumption)) then
        return s!"rw [{d.userName}]; assumption"
  throwError "this does not follow in one step"

private def clearAdmittedHyps (mvarId : MVarId) : MetaM MVarId := do
  let admMap := (← getGoalTracking).admittedFVars
  if admMap.isEmpty then return mvarId
  let mut g := mvarId
  for d in (← mvarId.withContext getLCtx).decls.toList.reverse.filterMap id do
    if !d.isImplementationDetail && admMap.contains d.fvarId then
      try g ← g.clear d.fvarId catch _ => pure ()
  return g

/-- Layer 2: Unfold an explicitly cited definition or apply/rewrite an explicitly cited theorem. -/
private partial def applyCitedReason (allFactExprs : Array Expr) (reason : ResolvedReason) :
    TacticM (Array String × Array Name) := do
  let env ← getEnv
  match reason with
  | .none | .method .. => return (#[], #[])
  | .choice options =>
    for option in options do
      let s ← saveState
      let done ← applyCitedReason allFactExprs option
      if !done.1.isEmpty then return done
      restoreState s
    return (#[], #[])
  | .several parts =>
    -- Unfold the definitions first, so that a theorem can be applied to what they mean.
    let mut done := (#[], #[])
    for part in parts.filter (· matches .definition ..) ++ parts.filter (· matches .theoremRef ..) do
      if (← getGoals).isEmpty then break
      let (steps, defs) ← applyCitedReason allFactExprs part
      done := (done.1 ++ steps, done.2 ++ defs)
    return done
  | .definition _ declName _ =>
    let label := (findByDecl? env declName).map (·.phrase) |>.getD (toString declName)
    let unfoldNames := expandUnfoldNames env declName
    let mut didUnfold := false
    try
      let mut simpThms : SimpTheorems := {}
      for u in unfoldNames do try simpThms ← simpThms.addDeclToUnfold u catch _ => pure ()
      let ctx ← Simp.mkContext (config := {}) (simpTheorems := #[simpThms])
        (congrTheorems := ← getSimpCongrTheorems)
      let cur ← getMainGoal
      let (tgt', _) ← cur.withContext (Meta.dsimp (← cur.getType) ctx)
      let mut cur' ← cur.replaceTargetDefEq tgt'
      for decl in (← cur'.withContext getLCtx).decls.toList.filterMap id do
        if !decl.isImplementationDetail then
          let (ty', _) ← cur'.withContext (Meta.dsimp decl.type ctx)
          try cur' ← cur'.replaceLocalDeclDefEq decl.fvarId ty' catch _ => pure ()
      let tgtWhnf ← cur'.withContext (whnf (← cur'.getType))
      if tgtWhnf.isAppOfArity ``And 2 || tgtWhnf.isAppOfArity ``Or 2 ||
         tgtWhnf.isAppOfArity ``Exists 2 || tgtWhnf.isForall || tgtWhnf.isConstOf ``False then
        cur' ← cur'.replaceTargetDefEq tgtWhnf
      replaceMainGoal [cur']
      didUnfold := true
    catch _ =>
      for u in unfoldNames do
        try replaceMainGoal [← unfoldTarget (← getMainGoal) u]; didUnfold := true catch _ => pure ()
        try
          let mut cur' ← getMainGoal
          for decl in (← cur'.withContext getLCtx).decls.toList.filterMap id do
            if !decl.isImplementationDetail then
              try cur' ← unfoldLocalDecl cur' decl.fvarId u; didUnfold := true catch _ => pure ()
          replaceMainGoal [cur']
        catch _ => pure ()
    if didUnfold then
      let uList := String.intercalate ", " (unfoldNames.map toString)
      recordImplicitDetail .unfold s!"By the definition of {label}." s!"unfold {declName}"
      return (#[s!"dsimp only [{uList}] at *"], unfoldNames.toArray)
    return (#[], #[])
  | .theoremRef _ declName =>
    let label := (findByDecl? env declName).map (·.phrase) |>.getD (toString declName)
    let s ← saveState
    try
      let subgoals ← (← getMainGoal).apply (← mkConstWithFreshMVarLevels declName)
      recordImplicitDetail .apply s!"Apply {label}." s!"apply {declName}"
      if subgoals.isEmpty then setGoals []; return (#[s!"exact {declName}"], #[declName])
      let mut closers : Array String := #[]
      for sg in subgoals do
        setGoals [sg]
        if ← tryDirectMatch allFactExprs .none sg then
          if !closers.contains "assumption" then closers := closers.push "assumption"
        else
          let c ← try runConcreteCloser catch e =>
            let some run ← runUncitedMethod? (allFactExprs.filterMap (·.fvarId?)) | throw e
            let lean ← run.print
            let needed ← sg.withContext do (← Formula.of (← sg.getType)).asClaim
            recordImplicitDetail .justification
              (say "This needs that {claim}, which holds by {method}." [("claim", needed), ("method", run.method.name)]) lean
            pure lean
          if !closers.contains c then closers := closers.push c
      setGoals []
      let chain := if closers.isEmpty then "assumption"
        else if closers.size == 1 then closers[0]!
        else "first | " ++ String.intercalate " | " closers.toList
      return (#[s!"apply {declName} <;> {chain}"], #[declName])
    catch _ => restoreState s
    let dnId := mkIdent declName
    for (rev, tacStr) in [(false, s!"rw [{declName}]"), (true, s!"rw [← {declName}]")] do
      let sRw ← saveState
      try
        if rev then
          evalTactic (← `(tactic| rw [← $dnId:ident]))
        else
          evalTactic (← `(tactic| rw [$dnId:ident]))
        let rwCloser? ← if (← getGoals).isEmpty then pure none else some <$> runConcreteCloser
        if (← getGoals).isEmpty then
          recordImplicitDetail .apply s!"Apply {label}." tacStr
          let full := match rwCloser? with | none => tacStr | some c => s!"{tacStr}; {c}"
          return (#[full], #[declName])
        restoreState sRw
      catch _ => restoreState sRw
    return (#[], #[])

/-- A proof, and how it was found. -/
private structure Justified where
  pf : Expr
  /-- The tactics that find it again, before the method if there is one. -/
  script : Array String := #[]
  defs : Array Name := #[]
  method? : Option MethodRun := none

/-- Prove a goal with the method that the reason names. -/
private def justifyByMethod (factExprs : Array Expr) (reason : ResolvedReason) (mvarId : MVarId) :
    TacticM (Option Justified) := do
  let some (stx, phrase, methods) := reason.method? | return none
  setGoals [mvarId]
  let definitions := reason.parts.filter (· matches .definition ..)
  let (script, defs) ← applyCitedReason factExprs (.several definitions)
  for method in methods do
    if method.tactics.any (·.isOfKind ``routineTactic) then
      if let some run ← runRoutine? mvarId then
        return some { pf := ← instantiateMVars (.mvar mvarId), script, defs, method? := run }
      continue
    if let some run ← runMethod? method (factExprs.filterMap (·.fvarId?)) reason.theorems then
      return some { pf := ← instantiateMVars (.mvar mvarId), script, defs, method? := run }
  -- "By definition" does not say of what, so it can be any that the claim and the facts are about.
  if methods.any (·.unfolds) then
    if let some run ← runRoutine? mvarId then
      return some { pf := ← instantiateMVars (.mvar mvarId), script, defs, method? := run }
  let claim ← mvarId.withContext do ppExprOneLine (← mvarId.getType)
  throwErrorAt stx "'{claim}' does not follow by {phrase} from the facts given here. Say which \
    facts it needs with \"since\", or add a step before it."

/-- Three-layer justification engine on a single metavariable `mvarId`. -/
private def justifyGoalCore (factExprs : Array Expr) (reason : ResolvedReason)
    (mvarId : MVarId) : TacticM Justified := do
  let savedGoals ← getGoals
  setGoals [mvarId]
  try
    if let some byMethod ← justifyByMethod factExprs reason mvarId then
      setGoals savedGoals
      return byMethod
    -- Layer 1a: Direct match using cited facts
    if ← tryDirectMatch factExprs reason mvarId then
      let pf ← instantiateMVars (.mvar mvarId)
      if !pf.hasExprMVar && !pf.hasSorry then setGoals savedGoals; return { pf }
    -- Collect ambient Prop hypotheses (non-admitted first)
    let admMap := (← getGoalTracking).admittedFVars
    let ambient := (← mvarId.withContext getLCtx).decls.toList.reverse.filterMap id
      |>.filter (!·.isImplementationDetail)
    let mut allFactExprs := factExprs
    let groups := [
      ambient.filter (!admMap.contains ·.fvarId),
      ambient.filter (admMap.contains ·.fvarId)
    ]
    for group in groups do
      for decl in group do
        if ← mvarId.withContext (isProp decl.type) then
          let fv := mkFVar decl.fvarId
          if !allFactExprs.contains fv then allFactExprs := allFactExprs.push fv
    -- Layer 1b: Direct match using cited + ambient facts
    if ← tryDirectMatch allFactExprs reason mvarId then
      let pf ← instantiateMVars (.mvar mvarId)
      if !pf.hasExprMVar && !pf.hasSorry then setGoals savedGoals; return { pf }
    -- Layer 1c: Direct registered @[distill_ext] closure for Eq goals
    let goal ← mvarId.withContext (whnf (← mvarId.getType))
    if goal.isAppOfArity ``Eq 3 then
      for extName in ← mvarId.withContext (extLemmasFor goal) do
        let sExt ← saveState
        try
          let sgs ← mvarId.apply (← mkConstWithFreshMVarLevels extName)
          let mut allClosed := true
          for sg in sgs do
            if !(← tryDirectMatch allFactExprs .none sg) then allClosed := false; break
          if allClosed then
            let pf ← instantiateMVars (.mvar mvarId)
            if !pf.hasExprMVar && !pf.hasSorry then
              setGoals savedGoals
              return { pf, defs := #[extName] }
          restoreState sExt
        catch _ => restoreState sExt
    -- Layer 2: Explicitly cited definition unfolding or theorem application
    setGoals [mvarId]
    let (rec0, defs0) ← applyCitedReason allFactExprs reason
    let mut recordedParts := rec0
    let mut usedDefs := defs0
    let mut method? : Option MethodRun := none
    -- Layer 3: Bounded closer
    if !(← getGoals).isEmpty then
      if ← tryDirectMatch factExprs .none (← getMainGoal) then
        recordedParts := #[]
      else
        let mut closed := false
        -- 3a: Registry-tracked dsimp + concrete closer
        let s ← saveState
        try
          let (curD, usedUnfolds) ← dsimpGoalWithRegistryTracked (← getMainGoal)
          replaceMainGoal [curD]
          let closedBy ← runConcreteCloser
          -- Lean may see through the definitions by itself.
          let done ← saveState
          restoreState s
          let .ok closer := Parser.runParserCategory (← getEnv) `tactic (asOneTactic (closedBy.replace "; " "\n"))
            | throwError "not a tactic"
          let isPlain ← try evalTactic closer; pure (← getGoals).isEmpty catch _ => pure false
          restoreState done
          if !usedUnfolds.isEmpty && !isPlain then
            let uList := String.intercalate ", " (usedUnfolds.toList.map toString)
            let dsimpStr := s!"dsimp only [{uList}] at *"
            if !recordedParts.contains dsimpStr then recordedParts := recordedParts.push dsimpStr
            usedDefs := usedDefs ++ usedUnfolds
          recordedParts := recordedParts.push closedBy
          closed := true
        catch _ => restoreState s
        -- 3b: Universally quantified local lemma hypothesis
        if !closed then
          let cur ← getMainGoal
          for decl in (← cur.withContext getLCtx).decls.toList.reverse.filterMap id do
            if closed then break
            if !decl.isImplementationDetail then
              let isUniv ← cur.withContext do
                pure ((← isProp decl.type) && (← whnf decl.type).isForall)
              if isUniv then
                let sLoc ← saveState
                try
                  let sgs ← cur.apply (mkFVar decl.fvarId)
                  for sg in sgs do
                    setGoals [sg]
                    if !(← tryDirectMatch allFactExprs .none sg) then
                      let (sgD, _) ← dsimpGoalWithRegistryTracked sg
                      replaceMainGoal [sgD]
                      let _ ← runConcreteCloser
                  setGoals []
                  recordedParts := recordedParts.push <| if sgs.isEmpty then s!"apply {decl.userName}" else
                    s!"apply {decl.userName} <;> first | assumption | rfl | (and_intros <;> assumption) | simp_all"
                  closed := true
                catch _ => restoreState sLoc
        -- 3c: Registered @[distill_ext] fallback (only when subgoals already hold in context)
        if !closed then
          let cur ← getMainGoal
          for extName in ← cur.withContext (cur.getType >>= (extLemmasFor ·)) do
            if !closed then
              let sExt ← saveState
              try
                let sgs ← (← getMainGoal).apply (← mkConstWithFreshMVarLevels extName)
                let mut usedFallback := false
                for sg in sgs do
                  setGoals [sg]
                  if !(← tryDirectMatch allFactExprs .none sg) then
                    usedFallback := true
                    evalTactic (← `(tactic| first | assumption | rfl))
                setGoals []
                let extTac := if usedFallback then s!"apply {extName} <;> first | assumption | rfl"
                  else s!"apply {extName} <;> assumption"
                recordedParts := recordedParts.push extTac
                usedDefs := usedDefs.push extName
                recordImplicitDetail .split "We apply extensionality." s!"apply {extName}"
                closed := true
              catch _ => restoreState sExt
        -- 4: a method that a library brings
        if !closed then
          let run? ← runUncitedMethod? (allFactExprs.filterMap (·.fvarId?))
          method? := run?
          closed := run?.isSome
        -- 5: definitions, objects that are known to exist, and algebra
        if !closed && distill.uncitedMethods.get (← getOptions) then
          let run? ← runRoutine? (← getMainGoal)
          method? := run?
          closed := run?.isSome
        if !closed then
          let found? ← try mvarId.withContext do falseFor? (← mvarId.getType) catch _ => pure none
          let hint := found?.getD m!"Say which facts it follows from with 'since', or add a step before it"
          throwError m!"Distill cannot see that this follows from what is known so far. {hint}"
    let pf ← instantiateMVars (.mvar mvarId)
    if pf.hasExprMVar || pf.hasSorry then throwError "this step leaves something to show"
    setGoals savedGoals
    return { pf, script := recordedParts, defs := usedDefs, method? }
  catch e =>
    setGoals savedGoals
    throw e

/-- Prefer non-admitted hypotheses first; fall back to admitted hypotheses only when needed. -/
private def justifyGoal (factExprs : Array Expr) (reason : ResolvedReason)
    (mvarId : MVarId) : TacticM Justified := do
  let admMap := (← getGoalTracking).admittedFVars
  let citedUsesAdm := factExprs.any fun fe =>
    let fvs := exprFVarIds fe
    admMap.toList.any fun (fv, _) => fvs.contains fv
  if !admMap.isEmpty && !citedUsesAdm then
    let saved ← saveState
    try
      return ← justifyGoalCore factExprs reason (← clearAdmittedHyps mvarId)
    catch _ => restoreState saved
  justifyGoalCore factExprs reason mvarId

/-! ## 7. Public Entrypoints (`proveClaimWithAudit` & `resolveCitedFact`) -/

/-- What a reader calls it: "union" for `Distill.Set.Union`. -/
private def named (declName : Name) : CoreM String :=
  return ((findByDecl? (← getEnv) declName).map (·.phrase)).getD (toString declName)

def auditReason (claimType : Expr) (reason : ResolvedReason) (pf : Expr) :
    TacticM Unit := do
  for part in reason.parts do match part with
  | .theoremRef rStx declName =>
    if !pf.getUsedConstants.contains declName then
      Elab.pushInfoLeaf (.ofCustomInfo { stx := rStx, value := Dynamic.mk CitationWarning.mk })
      let claimPp ← inWords claimType
      logWarningAt rStx m!"This gives '{← named declName}' as the reason that {claimPp}, but it is not needed for that."
  | .definition rStx declName about? =>
    if let some fact := about? then
      if !(exprFVarIds pf).contains fact then
        Elab.pushInfoLeaf (.ofCustomInfo { stx := rStx, value := Dynamic.mk CitationWarning.mk })
        logWarningAt rStx m!"This gives as a reason that {← inWords (← fact.getType)}, but that is not needed to see that {← inWords claimType}."
        continue
    if !(← isDefUsedInProof declName pf claimType) then
      Elab.pushInfoLeaf (.ofCustomInfo { stx := rStx, value := Dynamic.mk CitationWarning.mk })
      let claimPp ← inWords claimType
      logWarningAt rStx m!"This gives the definition of {← named declName} as the reason that {claimPp}, but it is not needed for that."
  | _ => pure ()

/-- The Lean text for a proof. `facts` are the ones that the sentence cites: the proof was found
with other names for them, and those that are not in scope as they are said have to be stated. -/
private def Justified.lean (just : Justified) (facts : Array (FVarId × Name × ResolvedFact) := #[]) :
    TacticM (Sum String String) := do
  let cites (i : Nat) := just.script.any fun line => (line.splitOn s!"_distill_cite_{i}").length > 1
  if just.method?.isNone && !((List.range facts.size).any cites) then
    let script? := if just.script.isEmpty then none else some ("\n".intercalate just.script.toList)
    let found ← finalizeRecordedProof just.pf script?
    -- `assumption` in a script can mean a fact that the sentence says first, and that nothing else states.
    unless found matches .inr _ && !just.script.isEmpty && facts.any (·.2.2.pf.fvarId?.isNone) do return found
  let mut rename : List (Name × Name) := []
  let mut stated : Array String := #[]
  let mut avoid : Array Name := #[]
  -- The script can have names of its own.
  let isUsed (name : String) := just.script.any (hasName name) || just.method?.any fun m =>
    (m.tactic.find? fun s => s.isIdent && s.getId == .mkSimple name).isSome
  for (name, fact) in facts.map (·.2) do
    let known? ← fact.pf.fvarId?.mapM (·.getUserName)
    -- If the script takes both the fact and its copy apart, it needs both.
    let known? := known?.filter (!isUsed ·.toString)
    if let some known := known? then rename := (name, known) :: rename
    else
      let mut i := 1
      while (← getLCtx).usesUserName (.mkSimple s!"h{i}") || avoid.contains (.mkSimple s!"h{i}") || isUsed s!"h{i}" do
        i := i + 1
      let new := Name.mkSimple s!"h{i}"
      avoid := avoid.push new
      rename := (name, new) :: rename
      stated := stated.push <| writeLean (← getEnv) `claim [("name", toString new),
        ("type", ← ppExprOneLine fact.prop), ("proof", ← fact.lean?.getDM (formatCleanProofTerm fact.pf))]
  let script := just.script.map fun line => rename.foldl (init := line) fun line (old, new) =>
    line.replace (toString old) (toString new)
  let last ← just.method?.mapM (·.print rename)
  return .inr <| "\n".intercalate (stated ++ script ++ last.toArray).toList
where
  hasName (name line : String) : Bool :=
    (line.split fun c => !isIdRest c).toStringList.contains name

/-- What a detail gives as the reason for a proof, and whether it is "the definition of" that. -/
private def Justified.reason? (just : Justified) (cited : ResolvedReason) (exprs : Array Expr)
    (claimType : Expr) : MetaM (Option (String × Bool)) := do
  let env ← getEnv
  let some run := just.method? | inferUsedReason? cited exprs claimType just.pf
  let some (_, phrase, _) := cited.method? | return some (run.method.name, false)
  let names := (cited.parts.filterMap fun
    | .definition _ n _ => (findByDecl? env n).map (·.phrase, true)
    | .theoremRef _ n => (findByDecl? env n).map (·.phrase, false)
    | _ => none).push (phrase, false)
  let words := names.mapIdx fun i (name, isDef) => if isDef && i > 0 then s!"the definition of {name}" else name
  return some (" and ".intercalate words.toList, names[0]!.2)

/-- How much a step may leave unsaid. -/
inductive StepSize where
  /-- A step has to name what it uses, as in a first course on proofs. What the sentence before it said is still in the reader's
  mind, and a calculation explains itself. -/
  | small
  /-- Facts that are known can be left out, but not theorems, and nothing is left to the reader. -/
  | medium
  /-- Distill fills in what it can, and shows it as a detail. -/
  | large
  deriving BEq

register_option distill.stepSize : String := {
  defValue := "large"
  descr := "How much a step may leave unsaid. \"small\": what the last sentence said, and calculations. \"medium\": also facts \
    from further above. \"large\": also theorems and routine steps. What is left unsaid is always shown as a detail."
}

def getStepSize : CoreM StepSize := do
  match distill.stepSize.get (← getOptions) with
  | "small" => return .small
  | "medium" => return .medium
  | "large" => return .large
  | other => throwError "distill.stepSize is \"{other}\", but it can only be \"small\", \"medium\" or \"large\""

/-- "f x = 2 * x for every x" and "x R y if and only if P" say what `f` and `R` are. -/
private partial def saysWhatItIs (fact : Expr) : Bool := match fact.consumeMData with
  | .forallE _ _ b _ => saysWhatItIs b
  | e => (e.eq?.map (·.2.1) <|> e.iff?.map (·.1)).any fun l => l.isApp && l.getAppFn.isFVar

/-- A sentence was read: what it adds is what the next one can use without saying so. -/
def beginSentence : TacticM Unit := do
  if (← getGoals).isEmpty then return
  withMainContext do
    let now ← getLCtx
    modifyGoalTracking fun gt =>
      let last := gt.knownBefore.headD {}
      if now.any fun d => !last.contains d.fvarId then { gt with knownBefore := (now :: gt.knownBefore).take 3 } else gt

/-- What `pf` uses that was said before the last two sentences, and that the step does not name. In a calculation, the reader
sees which value of a variable was put in its place. -/
private def factsFromAbove (pf : Expr) (named : FVarIdSet) (isCalculation : Bool) : TacticM (Array Expr) := do
  -- Before the first sentences, there is only the statement.
  let [now, _, before] := (← getGoalTracking).knownBefore | return #[]
  let mut found := #[]
  for d in usedDecls (← getLCtx) pf do
    if d.isImplementationDetail || named.contains d.fvarId || !(← isProp d.type) then continue
    let type ← instantiateMVars d.type
    if isCalculation && (type.eq?.any fun (_, l, r) => l.isFVar || r.isFVar) then continue
    if !before.contains d.fvarId || !now.contains d.fvarId || saysWhatItIs type then continue
    found := found.push d.type
  return found

/-- Whether a routine step is more than to use definitions and logic, and to compare numbers. If the step names all that it uses, the
reader knows what to look at. -/
private def isLeap (run : MethodRun) (pf : Expr) (named : FVarIdSet) : MetaM Bool := do
  let script := toString run.tactic
  unless ["grind", "grobner", "mul_pos", "mul_nonneg"].any fun t => (script.splitOn t).length > 1 do return false
  for d in usedDecls (← getLCtx) pf do
    if !d.isImplementationDetail && !named.contains d.fvarId && (← isProp d.type) then return true
  return named.isEmpty

/-- Show what a proof used that the sentence does not say, as a detail of the step, and point it out if
the steps of this document should be smaller. -/
private def recordUnsaid (kind : StepKind) (just : Justified) (cited : ResolvedReason) (named : FVarIdSet)
    (claimType : Expr) (stateBefore : Tactic.SavedState) (lean : Sum String String) :
    TacticM Unit := do
  let facts ← usedFacts just.pf
  let reason? ← just.reason? cited ((facts.map (·.expr)).push claimType) claimType
  let derivation ← match just.method?, lean with
    | some _, .inr tactic => pure (byBlock tactic)
    | _, _ => try formatCleanProofTerm just.pf catch _ => pure "assumption"
  let detail? ← recordDetail kind facts claimType reason? derivation stateBefore (needsReason := just.method?.isSome)
  let size ← getStepSize
  if size == .large || (← getGoalTracking).inDetailValidation then return
  let ref ← getRef
  if let some run := just.method? then
    if run.method.tactics.any (·.isOfKind ``routineTactic) then
      if ← isLeap run just.pf named then
        logWarningAt ref m!"This leaves to the reader why {← inWords claimType}. Say it in more detail"
        return
  let unsaid? := if !cited.parts.isEmpty || just.method?.isSome then none else
    reason?.bind fun (name, isDef) => if isDef then none else some name
  let above ← if size == .small then factsFromAbove just.pf named just.method?.isSome else pure #[]
  if unsaid?.isNone && above.isEmpty then return
  let facts := ", and that ".intercalate (← above.toList.mapM (inWords ·))
  let what : MessageData := match unsaid? with
    | some name => name
    | none => m!"that {facts}, which was said further above"
  let mut message := m!"This step uses {what}."
  if let some detail := detail? then
    message := m!"This step uses {what}. It could say:\n  {detail.source}"
    offerReading ref detail.source
  logWarningAt ref message

/-- What facts such as `P ↔ Q` add to the others: `Q` if `P` is one of them, and `Q → P`. -/
private partial def throughEquivalences (facts : Array Expr) : MetaM (Array Expr) := do
  let mut found := #[]
  let mut ways := #[]
  for h in facts do
    let some (p, q) := (← instantiateMVars (← inferType h)).iff? | continue
    for (way, needed) in [(← mkAppM ``Iff.mp #[h], p), (← mkAppM ``Iff.mpr #[h], q)] do
      ways := ways.push way
      if let some pf ← known? needed then found := found.push (mkApp way pf)
  return found ++ ways
where
  /-- `needed` as one of the facts, or as "P and Q" from two of them. -/
  known? (needed : Expr) : MetaM (Option Expr) := do
    for fact in facts do
      if ← withReducible (isDefEq (← inferType fact) needed) then return some fact
    let some (p, q) := needed.and? | return none
    let some hp ← known? p | return none
    let some hq ← known? q | return none
    return some (← mkAppM ``And.intro #[hp, hq])

/-- The theorem that says `prop`, applied to the objects in it: "x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B" is
`Set.mem_union x A B`. Nothing is left to show, so `prop` is an instance of what the theorem says. -/
def statedInLibrary? (prop : Expr) : MetaM (Option Expr) := do
  let saved ← saveState
  try
    let goal ← mkFreshExprSyntheticOpaqueMVar prop
    -- `a = a` is not worth a theorem.
    if ← withReducible <| (observing? goal.mvarId!.refl) <&> (·.isSome) then
      saved.restore
      return none
    let whole (goals : List MVarId) : MetaM (List MVarId) := do
      unless goals.isEmpty do throwError "the theorem says something else"
      return []
    if (← LibrarySearch.librarySearch goal.mvarId! whole (includeStar := false)).isNone then
      let pf ← instantiateMVars goal
      if !pf.hasExprMVar && !pf.hasSorry then return some pf
  catch _ => pure ()
  saved.restore
  return none

/-- Synthesize a proof of `claimType` from `facts` and `reason`, enforcing `must_use` warnings,
admitted-dependency tracking, validated detail recording, and derived Lean recording. -/
private def proveReading (claimType : Expr) (facts : Array ResolvedFact) (reason : ResolvedReason) :
    TacticM JustificationResult := withMainContext do
  let stateBefore ← saveState
  if facts.isEmpty then
    let mvar ← mkFreshExprSyntheticOpaqueMVar claimType
    let mut ctxFacts : Array Expr := #[]
    for d in (← getLCtx).decls.toList.reverse.filterMap id do
      if !d.isImplementationDetail && (← isProp d.type) then
        ctxFacts := ctxFacts.push (mkFVar d.fvarId)
    let just ← justifyGoal ctxFacts reason mvar.mvarId!
    let pf := just.pf
    auditReason claimType reason pf
    recordAdmittedDependency pf
    let recordedLean ← just.lean
    let usesFacts := !(← usedFacts pf).isEmpty
    if usesFacts || (just.method?.isSome && reason.method?.isNone) then
      recordUnsaid .justification just reason {} claimType stateBefore recordedLean
    return { pf := pf, usedFVars := exprFVarIds pf, usedDefs := just.defs, recordedLean }
  let wrappedType := facts.reverse.foldl (init := claimType) fun acc f =>
    mkForall `_distill_cite .default f.prop acc
  let outerMVar ← mkFreshExprSyntheticOpaqueMVar wrappedType
  let mut curGoal := outerMVar.mvarId!
  let mut freshIds : Array FVarId := #[]
  let mut freshNames : Array Name := #[]
  for i in [:facts.size] do
    let name := Name.mkSimple s!"_distill_cite_{i}"
    let (fid, nextGoal) ← curGoal.intro name
    freshIds := freshIds.push fid
    freshNames := freshNames.push name
    curGoal := nextGoal
  let freshExprs := freshIds.map mkFVar
  let just ← do
    let saved ← saveState
    try
      justifyGoal freshExprs reason (← clearUncited curGoal freshIds)
    catch _ =>
      restoreState saved
      try justifyGoal freshExprs reason curGoal catch e =>
        let more ← curGoal.withContext (throughEquivalences freshExprs)
        if more.isEmpty then throw e
        restoreState saved
        justifyGoal (more ++ freshExprs) reason curGoal
  let usedInner := exprFVarIds just.pf
  for i in [:facts.size] do
    let f := facts[i]!
    let fid := freshIds[i]!
    let usedOrig := f.pf.isFVar && usedInner.contains f.pf.fvarId!
    -- "Since P and Q" also cites a fact that says both.
    let usedInConjunction ← usedInner.toArray.anyM fun fv => do
      -- Facts that were only introduced for this proof are not in context here.
      let some d := (← getLCtx).find? fv | return false
      return ((← Formula.of d.type).conjuncts).contains (← instantiateMVars f.prop)
    let isUsed := usedInner.contains fid || usedOrig || usedInConjunction
    -- What a library says is no claim of the writer, and Lean may know it in another way.
    if isUsed then continue
    let isTheorem ← if f.fvarIds.isEmpty && !f.pf.isFVar then pure (← statedInLibrary? f.prop).isSome else pure false
    if !isTheorem then
      Elab.pushInfoLeaf (.ofCustomInfo { stx := f.stx, value := Dynamic.mk CitationWarning.mk })
      let factPp ← inWords f.prop
      let claimPp ← inWords claimType
      logWarningAt f.stx m!"This gives as a reason that {factPp}, but that is not needed to see that {claimPp}."
  let finalPf ← instantiateMVars (mkAppN (← instantiateMVars outerMVar) (facts.map (·.pf)))
  if finalPf.hasExprMVar || finalPf.hasSorry then throwError "this step leaves something to show"
  let cited := (freshIds.zip (freshNames.zip facts)).filter (usedInner.contains ·.1)
  let just := { just with pf := finalPf }
  auditReason claimType reason finalPf
  recordAdmittedDependency finalPf
  let citedFvs : FVarIdSet := facts.foldl (init := {}) fun acc f =>
    let a := f.fvarIds.foldl (init := acc) (·.insert ·)
    if f.pf.isFVar then a.insert f.pf.fvarId! else a
  let usedFinal := exprFVarIds finalPf
  let mut hasUncitedHyp := false
  for ld in usedDecls (← getLCtx) finalPf do
    if !ld.isImplementationDetail && !citedFvs.contains ld.fvarId then
      if ← isProp ld.type then hasUncitedHyp := true
  let recordedLean ← just.lean cited
  if hasUncitedHyp || (just.method?.isSome && reason.method?.isNone) then
    recordUnsaid .justification just reason citedFvs claimType stateBefore recordedLean
  return { pf := finalPf, usedFVars := usedFinal, usedDefs := just.defs, recordedLean }

/-- `proveReading`, with a warning if the claim follows only because the facts contradict each other. -/
private def proveDirectly (claimType : Expr) (facts : Array ResolvedFact) (reason : ResolvedReason) :
    TacticM JustificationResult := do
  let saved ← saveState
  try
    withOptions (distill.directReasons.set · true) <|
      proveReading claimType facts reason
  catch e =>
    let failed ← saveState
    restoreState saved
    let some proved ← observing? (proveReading claimType facts reason) | failed.restore; throw e
    logWarning "This follows only because the facts so far contradict each other, and from those everything \
      follows. Say which facts it comes from with \"since\", or say that this is a contradiction."
    return proved

@[inherit_doc proveReading]
def proveClaimWithAudit (claimType : Expr) (facts : Array ResolvedFact) (reason : ResolvedReason) :
    TacticM JustificationResult := do
  let readings := reason.readings
  if let #[reading] := readings then return ← proveDirectly claimType facts reading
  let mut failure? : Option Exception := none
  for reading in readings do
    let s ← saveState
    try
      let proved ← proveDirectly claimType facts reading
      if reading.theorems.all proved.pf.getUsedConstants.contains then
        for part in reading.parts do if let .theoremRef stx declName := part then addConstInfo stx declName
        return proved
      restoreState s
    catch e =>
      restoreState s
      failure? := some e
  throw (failure?.getD (.error .missing "none of the theorems with this name proves this step"))

/-- Resolve a cited fact in the current local context (direct match, conjunction/projection,
or bounded closer). -/
def resolveCitedFact (stx : Syntax) : TacticM ResolvedFact := withMainContext do
  let stateBefore ← saveState
  let prop ← Term.withoutErrToSorry <| Term.elabTermEnsuringType (← distillPropToTerm stx) (some (mkSort Level.zero))
  if prop.hasSorry then return { stx, prop, pf := ← mkSorry prop true, fvarIds := #[] }
  let mut matched? ← findLocalMatch prop
  if matched?.isNone then
    let s ← saveState
    try
      let propWhnf ← whnf prop
      if propWhnf.isAppOfArity ``And 2 then
        if let some (pfL, fvsL, _) ← findLocalMatch propWhnf.appFn!.appArg! then
          if let some (pfR, fvsR, _) ← findLocalMatch propWhnf.appArg! then
            let conj ← mkAppM ``And.intro #[pfL, pfR]
            if ← isDefEq (← inferType conj) prop then
              matched? := some (conj, fvsL ++ fvsR, none)
    catch _ => restoreState s
  Term.synthesizeSyntheticMVarsNoPostponing
  let prop ← instantiateMVars prop
  if let some (pf, fvs, projSrc?) := matched? then
    let pf ← instantiateMVars pf
    if let some srcTy := projSrc? then
      -- "P and Q" already says `P`. Only a part that a definition hides is worth a detail.
      let source ← Formula.of srcTy
      unless source.conjuncts.contains prop do recordDerivation .projection #[source] prop pf .none stateBefore
    return { stx, prop, pf := pf, fvarIds := fvs }
  let s ← saveState
  try
    let m ← mkFreshExprSyntheticOpaqueMVar prop
    let just ← justifyGoal #[] .none m.mvarId!
    let pf ← instantiateMVars just.pf
    if !pf.hasExprMVar && !pf.hasSorry then
      let lean ← just.lean
      recordUnsaid .inferredFact { just with pf } .none {} prop stateBefore lean
      return { stx, prop, pf := pf, fvarIds := #[], lean? := match lean with | .inr tac => some (if tac.contains '\n' then byBlock tac else s!"(by {tac})") | _ => none }
    restoreState s
  catch _ => restoreState s
  if let some pf ← statedInLibrary? prop then
    recordAdmittedDependency pf
    return { stx, prop, pf, fvarIds := #[] }
  throwErrorAt stx "it has not been shown that {← inWords prop}"

end Distill.English
