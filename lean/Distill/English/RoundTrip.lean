import Lean
import Distill.Definitions.Sets
import Distill.English.Notation
import Distill.English.Errors
import Distill.English.Tactics
import Distill.Informalizer.IR
import Distill.Informalizer.Pipeline
import Distill.Informalizer.Extract.Frontend

/-!
# Distill.English.RoundTrip

Informalizer → `Distill.English` tactic syntax printer and kernel-checked round-trip verifier.

Pipeline:
```
Lean proof ─▶ InfoTree ─▶ ProofIR ─▶ PresentedDecl ─▶ Distill.English syntax ─▶ Re-elaborate in fresh env
```
Every round-trip check asserts **0 errors** and **0 `sorry`** (`sorryAx` absent from the kernel
proof term).
-/

namespace Distill.English

open Lean Meta Elab
open Distill.Informalizer Distill.Informalizer.IR Distill.Informalizer.Extract

/-! ## Pretty-Printing Helpers -/

private def englishPPOpts : Options :=
  ((({} : Options)
    |>.setBool `pp.unicode.fun true)
    |>.setBool `pp.explicit false)
    |>.setBool `pp.notation true

/-- Runs `x` in the local context of `goal?` if available in the current `MetavarContext`,
so sibling branches that bind the same variable name `x` print cleanly as `x` rather than `x✝`. -/
private def withStepGoalContext (goal? : Option MVarId) (x : MetaM α) : MetaM α := do
  match goal? with
  | some g =>
    if (← getMCtx).decls.contains g then
      g.withContext x
    else
      x
  | none => x

/-- Formats a Lean `Expr` as clean, single-line Lean term syntax suitable for `Distill.English`. -/
private def ppEnglishExpr (e : Expr) (goal? : Option MVarId := none) : MetaM String :=
  withStepGoalContext goal? <| withOptions (fun _ => englishPPOpts) do
    let e ← instantiateMVars e
    let fmt ← ppExpr e
    let s := fmt.pretty 1000
    let parts := s.splitOn "\n" |>.map (fun line => line.trimAscii.toString)
                  |>.filter (fun line => !line.isEmpty)
    -- Strip any inaccessible-name dagger `✝` that might still appear in hygienic names
    return (String.intercalate " " parts).replace "✝" ""

/-- Returns a clean user-facing identifier if `n` is a simple, non-hygienic name. -/
private def cleanIdent? (n : Name) : Option String :=
  if n.isAnonymous || n.hasMacroScopes || n.isInternal then
    none
  else
    let s := (toString n).replace "✝" ""
    if s.isEmpty || s.startsWith "_" || (s.splitOn ".").length > 1 then
      none
    else
      some s

/-- Looks up a clean hypothesis name for a `Claim` in `ProofIR`. -/
private def claimHypName? (ir : ProofIR) (c : Claim) : Option String :=
  match c.hyp? with
  | some fv =>
    match ir.hyps.get? fv with
    | some info => cleanIdent? info.userName
    | none => none
  | none => none

/-- Extracts `setExpr` if `prop` is `x ∈ S` where `x` is `fvar`. -/
private def asMembershipOf? (fvar : FVarId) (prop : Expr) : MetaM (Option Expr) := do
  let prop ← instantiateMVars prop
  if prop.isAppOfArity ``Membership.mem 5 then
    let setExpr := prop.getArg! 3
    let elemExpr := prop.getArg! 4
    if elemExpr == .fvar fvar then
      return some setExpr
  return none

/-- Formats `Reason`s into a comma-separated justification string for `by J` (if helpful). -/
private def formatReasons (claimNames : Std.HashMap Nat String)
    (reasons : Array Reason) : Option String := Id.run do
  let mut parts : Array String := #[]
  for r in reasons do
    match r with
    | .fact id _ =>
      if let some name := claimNames.get? id then
        if !parts.contains name then
          parts := parts.push name
    | .lemma decl _ =>
      if !decl.isInternal && !decl.hasMacroScopes then
        let s := toString decl
        let skip := [
          "And.intro", "And.left", "And.right", "Or.inl", "Or.inr", "Or.elim",
          "Iff.intro", "Iff.mp", "Iff.mpr", "Exists.intro", "Exists.elim",
          "False.elim", "True.intro", "Eq.refl", "rfl", "id",
          "Distill.Set.ext", "Set.ext"
        ]
        if !skip.contains s && !parts.contains s then
          parts := parts.push s
    | .definition _ | .term _ | .automation _ =>
      pure ()
  if parts.isEmpty then none
  else some (String.intercalate ", " parts.toList)

/-! ## `PresentedDecl` / `ProofIR` → `Distill.English` Syntax Printer -/

private structure PrintState where
  lines : Array String := #[]
  claimNames : Std.HashMap Nat String := {}

private abbrev PrintM := StateT PrintState MetaM

private def emitLine (indent : String) (line : String) : PrintM Unit :=
  modify fun st => { st with lines := st.lines.push (indent ++ line) }

private def registerClaim (ir : ProofIR) (c : Claim) : PrintM (Option String) := do
  let name? := claimHypName? ir c
  if let some name := name? then
    modify fun st => { st with claimNames := st.claimNames.insert c.id name }
  return name?

private def formatNamedProp (name? : Option String) (propStr : String) : String :=
  match name? with
  | some n => s!"{n} : {propStr}"
  | none => propStr

private def isGoalSetEq (e : Expr) : MetaM Bool := do
  let e ← whnf e
  match e.eq? with
  | some (ty, _, _) => return (← whnf ty).isAppOf ``Distill.Set
  | none => return false

/-- Inspects a split step's actual Lean goal (via `evidence` or `goal?`) to determine whether
the goal is a `Set` equality (`By extensionality`), a conjunction (`We split the conjunction`),
a biconditional (`We prove both directions`), or a disjunction hypothesis case split (`By cases on h`). -/
private def classifySplitGoal (ir : ProofIR) (step : ProofStep) (kind : IR.SplitKind) :
    MetaM (String × Bool) := do
  -- 1. Check ProofIR origin nodes directly for exact tactic intent (`destruct` / `Set.ext`)
  for nodeIdx in step.origin.nodes do
    if let some node := ir.node? nodeIdx then
      let preGoal? := node.goalsBefore[0]?
      match node.detail with
      | .destruct (some src) _ =>
        let srcStr ← ppEnglishExpr src preGoal?
        return (s!"By cases on {srcStr}", true)
      | .destruct none _ =>
        if let some g := preGoal? then
          if let some gInfo := ir.goals.get? g then
            for fv in gInfo.context.reverse do
              if let some hInfo := ir.hyps.get? fv then
                let hWhnf ← withStepGoalContext (some g) (whnf hInfo.type)
                if hWhnf.isAppOfArity ``Or 2 then
                  if let some n := cleanIdent? hInfo.userName then
                    return (s!"By cases on {n}", true)
      | _ =>
        if let some g := preGoal? then
          if let some gInfo := ir.goals.get? g then
            if ← withStepGoalContext (some g) (isGoalSetEq gInfo.target) then
              return ("By extensionality", false)
            let tWhnf ← withStepGoalContext (some g) (whnf gInfo.target)
            if !tWhnf.isAppOfArity ``And 2 && !tWhnf.isAppOfArity ``Iff 2 then
              for fv in gInfo.context.reverse do
                if let some hInfo := ir.hyps.get? fv then
                  let hWhnf ← withStepGoalContext (some g) (whnf hInfo.type)
                  if hWhnf.isAppOfArity ``Or 2 then
                    if let some n := cleanIdent? hInfo.userName then
                      return (s!"By cases on {n}", true)
  -- 2. Fall back to Presentation IR `SplitKind` and step goal
  let goalMVar? := step.evidence[0]?.map (·.goal)
  match kind with
  | .iff => return ("We prove both directions", false)
  | .cases on? =>
    match on? with
    | some e =>
      let eStr ← ppEnglishExpr e.expr goalMVar?
      return (s!"By cases on {eStr}", true)
    | none =>
      return ("By cases on _", true)
  | .conjunction =>
    if let some gTy := step.goal? then
      if ← withStepGoalContext goalMVar? (isGoalSetEq gTy) then
        return ("By extensionality", false)
    if ← isGoalSetEq ir.statement.conclusion then
      return ("By extensionality", false)
    return ("We split the conjunction", false)
  | .induction _ => return ("", false)

mutual

private partial def printBlock (ir : ProofIR) (blk : Block) (indent : String) : PrintM Unit := do
  let n := blk.steps.size
  for i in [:n] do
    let step := blk.steps[i]!
    -- Skip a trailing `.conclude` immediately after a `.split` that already closed all branches
    if i > 0 then
      match blk.steps[i - 1]!.kind, step.kind with
      | .split _ _, .conclude _ => continue
      | _, _ => pure ()
    printStep ir step indent

private partial def printBranch (ir : ProofIR) (br : Branch) (indent : String)
    (isCaseBranch : Bool) : PrintM Unit := do
  let brGoal? := br.body.steps[0]?.bind (fun s => s.evidence[0]?.map (·.goal))
  -- Check if the branch body begins with a `.derive` or `.assume` introducing the case hyp
  if isCaseBranch then
    if br.objects.isEmpty && br.assumptions.size == 1 then
      let c := br.assumptions[0]!
      let name? ← registerClaim ir c
      let pStr ← liftM <| ppEnglishExpr c.prop.expr brGoal?
      emitLine indent s!"Case {formatNamedProp name? pStr} =>"
      printBlock ir br.body (indent ++ "  ")
      return
    else if br.objects.isEmpty && br.assumptions.isEmpty && !br.body.steps.isEmpty then
      -- Informalizer sometimes places the branch hypothesis as the first `.derive` / `.assume` step
      match br.body.steps[0]!.kind with
      | .derive facts =>
        if facts.size == 1 then
          let c := facts[0]!
          let name? ← registerClaim ir c
          let pStr ← liftM <| ppEnglishExpr c.prop.expr brGoal?
          emitLine indent s!"Case {formatNamedProp name? pStr} =>"
          let rest : Block := { br.body with steps := br.body.steps.extract 1 br.body.steps.size }
          printBlock ir rest (indent ++ "  ")
          return
      | .assume facts _ =>
        if facts.size == 1 then
          let c := facts[0]!
          let name? ← registerClaim ir c
          let pStr ← liftM <| ppEnglishExpr c.prop.expr brGoal?
          emitLine indent s!"Case {formatNamedProp name? pStr} =>"
          let rest : Block := { br.body with steps := br.body.steps.extract 1 br.body.steps.size }
          printBlock ir rest (indent ++ "  ")
          return
      | _ => pure ()
  emitLine indent "·"
  let subIndent := indent ++ "  "
  for obj in br.objects do
    let xName := (cleanIdent? obj.name).getD "x"
    emitLine subIndent s!"Let {xName}"
    for prop in obj.properties do
      let hName? ← registerClaim ir prop
      let pStr ← liftM <| ppEnglishExpr prop.prop.expr brGoal?
      emitLine subIndent s!"Assume {formatNamedProp hName? pStr}"
  for c in br.assumptions do
    let hName? ← registerClaim ir c
    let pStr ← liftM <| ppEnglishExpr c.prop.expr brGoal?
    emitLine subIndent s!"Assume {formatNamedProp hName? pStr}"
  printBlock ir br.body subIndent

private partial def printStep (ir : ProofIR) (step : ProofStep) (indent : String) : PrintM Unit := do
  let st ← get
  let goalMVar? := step.evidence[0]?.map (·.goal)
  let just? := formatReasons st.claimNames step.reasons
  let bySuffix := match just? with
    | some j => s!" by {j}"
    | none => ""
  match step.kind with
  | .fix objects =>
    for obj in objects do
      let xName := (cleanIdent? obj.name).getD "x"
      if obj.properties.size == 1 then
        let prop := obj.properties[0]!
        match ← liftM <| asMembershipOf? obj.fvar prop.prop.expr with
        | some setExpr =>
          let hName? ← registerClaim ir prop
          let sStr ← liftM <| ppEnglishExpr setExpr goalMVar?
          match hName? with
          | some h => emitLine indent s!"Let {xName} ∈ {sStr} as {h}"
          | none => emitLine indent s!"Let {xName} ∈ {sStr}"
        | none =>
          emitLine indent s!"Let {xName}"
          let hName? ← registerClaim ir prop
          let pStr ← liftM <| ppEnglishExpr prop.prop.expr goalMVar?
          emitLine indent s!"Assume {formatNamedProp hName? pStr}"
      else
        emitLine indent s!"Let {xName}"
        for prop in obj.properties do
          let hName? ← registerClaim ir prop
          let pStr ← liftM <| ppEnglishExpr prop.prop.expr goalMVar?
          emitLine indent s!"Assume {formatNamedProp hName? pStr}"

  | .assume facts purpose =>
    for c in facts do
      let hName? ← registerClaim ir c
      let pStr ← liftM <| ppEnglishExpr c.prop.expr goalMVar?
      match purpose with
      | .forContradiction =>
        emitLine indent s!"Suppose for contradiction {formatNamedProp hName? pStr}"
      | .forImplication =>
        emitLine indent s!"Assume {formatNamedProp hName? pStr}"

  | .derive facts =>
    for c in facts do
      let hName? ← registerClaim ir c
      let pStr ← liftM <| ppEnglishExpr c.prop.expr goalMVar?
      emitLine indent s!"We have {formatNamedProp hName? pStr}{bySuffix}"

  | .obtain objects facts =>
    if objects.size == 1 && facts.size ≥ 1 then
      let xName := (cleanIdent? objects[0]!.name).getD "x"
      let c := facts[0]!
      let hName := (← registerClaim ir c).getD s!"h{xName}"
      let pStr ← liftM <| ppEnglishExpr c.prop.expr goalMVar?
      match just? with
      | some src => emitLine indent s!"Obtain {xName} with {hName} : {pStr} from {src}"
      | none => emitLine indent s!"We have {hName} : {pStr}"
    else
      for c in facts do
        let hName? ← registerClaim ir c
        let pStr ← liftM <| ppEnglishExpr c.prop.expr goalMVar?
        emitLine indent s!"We have {formatNamedProp hName? pStr}{bySuffix}"

  | .claim fact proof =>
    let hName? ← registerClaim ir fact
    let pStr ← liftM <| ppEnglishExpr fact.prop.expr goalMVar?
    if proof.steps.isEmpty then
      emitLine indent s!"We have {formatNamedProp hName? pStr}{bySuffix}"
    else
      emitLine indent s!"We claim {formatNamedProp hName? pStr}"
      emitLine indent "·"
      printBlock ir proof (indent ++ "  ")

  | .suffices _ =>
    -- Goal-unfolding / `Set.ext` restatements are handled directly by the following tactic
    pure ()

  | .witness values _ =>
    for v in values do
      let vStr ← liftM <| ppEnglishExpr v.expr goalMVar?
      emitLine indent s!"Witness {vStr}"

  | .calc result _ =>
    let hName? ← registerClaim ir result
    let pStr ← liftM <| ppEnglishExpr result.prop.expr goalMVar?
    emitLine indent s!"We have {formatNamedProp hName? pStr}{bySuffix}"

  | .split kind branches =>
    let (header, isCaseBranch) ← liftM <| classifySplitGoal ir step kind
    let header :=
      if header == "By cases on _" then
        match just? with
        | some j => s!"By cases on {j}"
        | none => "We prove both directions"
      else
        header
    if !header.isEmpty then
      emitLine indent header
    for br in branches do
      printBranch ir br indent (isCaseBranch := isCaseBranch)

  | .contradiction =>
    emitLine indent "Contradiction"

  | .conclude goal =>
    let pStr ← liftM <| ppEnglishExpr goal.prop.expr goalMVar?
    emitLine indent s!"We conclude {pStr}{bySuffix}"

  | .gap _ _ =>
    emitLine indent "sorry"

  | .untranslated _ =>
    if let some g := step.goal? then
      let pStr ← liftM <| ppEnglishExpr g goalMVar?
      emitLine indent s!"We conclude {pStr}{bySuffix}"

end

/-- Prints a `PresentedDecl` (paired with its `ProofIR`) as valid `Distill.English` tactic lines
(indented by 2 spaces, ready to follow `:= by`). -/
def printPresentedAsEnglishSyntax (ir : ProofIR) (d : PresentedDecl) : MetaM String :=
  ir.withContext <| d.withLocals do
    let mut initMap : Std.HashMap Nat String := {}
    for h in d.hypotheses do
      if let some name := claimHypName? ir h then
        initMap := initMap.insert h.id name
    for grp in d.objects do
      for obj in grp.objects do
        for prop in obj.properties do
          if let some name := claimHypName? ir prop then
            initMap := initMap.insert prop.id name
    let (_, st) ← (printBlock ir d.proof "  ").run { claimNames := initMap }
    return String.intercalate "\n" st.lines.toList

/-- Informalizes a `ProofIR` and prints it as valid `Distill.English` tactic syntax. -/
def printProofAsEnglishSyntax (ir : ProofIR) : MetaM String := do
  let res ← informalize ir
  printPresentedAsEnglishSyntax ir res.presented

/-! ## Round-Trip Verification -/

/-- Outcome of round-tripping a Lean proof through `Distill.English` syntax and re-elaborating it
in a fresh Lean environment. -/
structure RoundTripResult where
  ok : Bool
  englishProof : String
  reconstructedSource : String
  errors : Array PlainEnglishError
  hasSorry : Bool
  deriving Inhabited, Repr

/-- Splits a single theorem/lemma/example source string at the first `:= by` into its header. -/
private def splitTheoremHeader (src : String) : Option String :=
  match src.splitOn ":= by" with
  | header :: _ :: _ => some header
  | _ => none

/-- Checks whether a declaration in `env` depends on `sorryAx` directly in its proof term. -/
private def declUsesSorry (env : Environment) (declName : Name) : Bool :=
  match env.find? declName with
  | some info =>
    match info.value? (allowOpaque := true) with
    | some val => val.getUsedConstants.any (fun c => c == ``sorryAx)
    | none => false
  | none => false

/-- Extracts `PlainEnglishError`s and `hasSorry` from a `MessageLog` + `Environment`. -/
private def collectErrorsAndSorry (messages : MessageLog) (env : Environment)
    (declNames : Array Name) : IO (Array PlainEnglishError × Bool) := do
  let mut errs : Array PlainEnglishError := #[]
  let mut hasSorry : Bool := false
  for msg in messages.toList do
    let text ← msg.toString
    if msg.severity == .error then
      errs := errs.push (translateLeanError text)
    if (text.splitOn "declaration uses 'sorry'").length > 1 then
      hasSorry := true
  for d in declNames do
    if declUsesSorry env d then
      hasSorry := true
  return (errs, hasSorry)

/-- Round-trips a Lean theorem/lemma/example (given as `leanTheoremSrc`, e.g.
`theorem foo ... := by ...`) against `baseEnv`:
1. Elaborates the original proof and extracts its `ProofIR`.
2. Prints it as `Distill.English` tactic syntax via `printProofAsEnglishSyntax`.
3. Re-elaborates the printed English proof against the exact original theorem header in a fresh
   run on `baseEnv`.
4. Asserts **0 errors** and **0 `sorry`**. -/
def verifyRoundTrip (baseEnv : Environment) (leanTheoremSrc : String) : IO RoundTripResult := do
  let some header := splitTheoremHeader leanTheoremSrc
    | return {
        ok := false
        englishProof := ""
        reconstructedSource := leanTheoremSrc
        errors := #[translateLeanError "Could not locate `:= by` in theorem source."]
        hasSorry := false
      }
  -- Step 1: Elaborate original theorem & extract ProofIR
  let (trees, origMsgs, origEnv) ← elabBodyWithEnv baseEnv leanTheoremSrc "<roundtrip-orig>"
  let (origErrs, _) ← collectErrorsAndSorry origMsgs origEnv #[]
  if !origErrs.isEmpty then
    return {
      ok := false
      englishProof := ""
      reconstructedSource := leanTheoremSrc
      errors := origErrs
      hasSorry := false
    }
  -- Step 2: Find first proof and print as Distill.English syntax
  let mut printed? : Option (String × Name) := none
  for tree in trees do
    let some ctx := commandContext? tree (some origEnv) | continue
    let proofs ← extractProofs tree
    if let some ir := proofs[0]? then
      let english ← ctx.runMetaM {} (printProofAsEnglishSyntax ir)
      printed? := some (english, ir.decl)
      break
  let some (englishProof, declName) := printed?
    | return {
        ok := false
        englishProof := ""
        reconstructedSource := leanTheoremSrc
        errors := #[translateLeanError "No proof extracted from theorem source."]
        hasSorry := false
      }
  -- Step 3: Re-elaborate English proof against original header in fresh baseEnv
  let reconstructed := s!"{header}:= by\n{englishProof}\n"
  let (_, rtMsgs, rtEnv) ← elabBodyWithEnv baseEnv reconstructed "<roundtrip-english>"
  let (rtErrs, hasSorry) ← collectErrorsAndSorry rtMsgs rtEnv #[declName]
  return {
    ok := rtErrs.isEmpty && !hasSorry
    englishProof
    reconstructedSource := reconstructed
    errors := rtErrs
    hasSorry
  }

end Distill.English
