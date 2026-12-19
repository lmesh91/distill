import Lean
import Distill.Core.Registry
import Distill.Core.Document

/-!
# Distill.Informalize.Extract

Direct `InfoTree` + `MetavarContext` extraction for both Lean-authored and English-authored
(`distill theorem` / mixed-language) proofs.

Uses `InfoTree` traversal with container-kind recursion (including `cdot`, `case`, `cases`,
`induction`, `match`) and atomic-step pruning to avoid duplicate macro-expanded tactic nodes,
and inspects both `eAssignment` and `dAssignment` (`DelayedMetavarAssignment`) in `MetavarContext`
to recover the exact proof term, recorded Lean tactics (`RecordedLeanTactic`), and declaration
structure spans (`DistillDeclMeta` / `byTactic`) for every command.
-/

namespace Distill.Informalize

open Lean Meta Elab Distill.Core

/-- A single atomic proof step extracted from a command's `InfoTree`. -/
structure ExtractedStep where
  idx : Nat
  rawSource : String
  stxKind : Name
  span : RpcSpan
  sourceMode : StepSourceMode
  ctx : ContextInfo
  mctxBefore : MetavarContext
  mctxAfter : MetavarContext
  goalsBefore : List MVarId
  goalsAfter : List MVarId
  /-- Proof term assigned to `goalsBefore.head?` (if closed or partially assigned by this step). -/
  assignedExpr? : Option Expr := none
  /-- Constants referenced in the proof term constructed by this step. -/
  usedConstants : Array Name := #[]
  /-- Whether this step contains `sorry` / `admit`. -/
  hasSorry : Bool := false
  /-- Nested child steps for branching (`·`, `case`) or sub-proof (`have ... := by`) blocks. -/
  children : Array ExtractedStep := #[]
  /-- Implicit automation steps recorded via `CustomInfo` inside this step's `InfoTree` subtree. -/
  implicitDetails : Array ImplicitDetail := #[]
  /-- Exact Lean tactic syntax recorded during elaboration of an English step (`RecordedLeanTactic`). -/
  recordedLeanTactics : Array String := #[]

/-- A single theorem/lemma/example extracted from a command's `InfoTree`. -/
structure ExtractedDecl where
  declName : Name
  title? : Option String
  role : String
  span : RpcSpan
  headerSpan? : Option RpcSpan := none
  bodySpan? : Option RpcSpan := none
  headerOrigin : StepSourceMode := .lean
  isTermProof : Bool := false
  ctx : ContextInfo
  declType : Expr
  proofTerm? : Option Expr := none
  steps : Array ExtractedStep
  hasSorry : Bool
  hasOpenGoals : Bool

/-- Extract the top-level `ContextInfo` of a command `InfoTree`. -/
partial def commandContext? : InfoTree → Option ContextInfo
  | .context (.commandCtx info) _ => PartialContextInfo.mergeIntoOuter? (.commandCtx info) none
  | .context (.parentDeclCtx _) t => commandContext? t
  | .context _ t => commandContext? t
  | .node _ cs => cs.toList.findSome? commandContext?
  | .hole _ => none

/-- Convert a `Syntax` node's canonical byte range into a 0-based `RpcSpan`. -/
def syntaxRpcSpan? (fm : FileMap) (stx : Syntax) : Option RpcSpan := do
  let s ← stx.getPos? (canonicalOnly := true)
  let e ← stx.getTailPos? (canonicalOnly := true)
  let sp := fm.toPosition s
  let ep := fm.toPosition e
  return {
    startLine := sp.line - 1
    startChar := sp.column
    endLine := ep.line - 1
    endChar := ep.column
  }

/-- Clean source snippet of a syntax node. -/
def syntaxSourceString (stx : Syntax) : String :=
  let raw := (stx.reprint.getD "").trimAscii.toString
  let lines := raw.splitOn "\n" |>.dropWhile fun ln =>
    let t := ln.trimAscii.toString
    t.isEmpty || t.startsWith "--"
  (String.intercalate "\n" lines).trimAscii.toString

/-- Determine whether a tactic `Syntax` node is a Distill English tactic (`Distill.English.dt*`). -/
def isEnglishTacticKind (k : Name) : Bool :=
  let s := toString k
  s.startsWith "Distill.English.dt"

/-- Branching container kinds (`·`, `case`, `case'`) emitted as collapsible parent steps
whose sub-steps populate `ExtractedStep.children`. -/
def isBranchContainerKind (k : Name) : Bool :=
  k == `Lean.cdot || k == `cdot || k == `Lean.Parser.Tactic.cdot ||
  k == ``Lean.Parser.Tactic.case || k == ``Lean.Parser.Tactic.case'

/-- Wrapper/structuring tactic container kinds that should be recursed into rather than emitted
as opaque atomic steps. -/
def isContainerTacticKind (k : Name) : Bool :=
  k == ``Lean.Parser.Tactic.tacticSeq ||
  k == ``Lean.Parser.Tactic.tacticSeq1Indented ||
  k == ``Lean.Parser.Tactic.tacticSeqBracketed ||
  k == `Lean.Parser.Term.byTactic ||
  k == `null || k == `«;» || k == `Lean.cdotTk ||
  k == ``Lean.Parser.Tactic.paren ||
  k == ``Lean.Parser.Tactic.focus ||
  k == `Lean.cdot || k == `cdot || k == `Lean.Parser.Tactic.cdot ||
  k == ``Lean.Parser.Tactic.case ||
  k == ``Lean.Parser.Tactic.case' ||
  k == ``Lean.Parser.Tactic.cases ||
  k == ``Lean.Parser.Tactic.induction ||
  k == ``Lean.Parser.Tactic.match

/-- Collect all `ImplicitDetail` `CustomInfo` leaves recorded inside an `InfoTree` subtree. -/
private partial def collectImplicitDetails (trees : PersistentArray InfoTree) : Array ImplicitDetail := Id.run do
  let mut acc : Array ImplicitDetail := #[]
  let rec go (t : InfoTree) (out : Array ImplicitDetail) : Array ImplicitDetail :=
    match t with
    | .context _ inner => go inner out
    | .node info cs =>
      let out := match info with
        | .ofCustomInfo ci =>
          match ci.value.get? ImplicitDetail with
          | some d => if out.contains d then out else out.push d
          | none => out
        | _ => out
      cs.foldl (init := out) fun a c => go c a
    | .hole _ => out
  for c in trees do
    acc := go c acc
  return acc

/-- Collect all `RecordedLeanTactic` `CustomInfo` leaves recorded inside an `InfoTree` subtree,
preserving exact execution order. -/
private partial def collectRecordedLeanTactics (trees : PersistentArray InfoTree) : Array String := Id.run do
  let mut acc : Array String := #[]
  let rec go (t : InfoTree) (out : Array String) : Array String :=
    match t with
    | .context _ inner => go inner out
    | .node info cs =>
      let out := match info with
        | .ofCustomInfo ci =>
          match ci.value.get? RecordedLeanTactic with
          | some r => out ++ r.tactics
          | none => out
        | _ => out
      cs.foldl (init := out) fun a c => go c a
    | .hole _ => out
  for c in trees do
    acc := go c acc
  return acc

/-- Collect any `DistillDeclMeta` `CustomInfo` recorded by `distill theorem` elaboration. -/
private partial def collectDistillDeclMetas (tree : InfoTree) : Array DistillDeclMeta := Id.run do
  let rec go (t : InfoTree) (out : Array DistillDeclMeta) : Array DistillDeclMeta :=
    match t with
    | .context _ inner => go inner out
    | .node info cs =>
      let out := match info with
        | .ofCustomInfo ci =>
          match ci.value.get? DistillDeclMeta with
          | some m => out.push m
          | none => out
        | _ => out
      cs.foldl (init := out) fun a c => go c a
    | .hole _ => out
  go tree #[]

/-- Find the outermost `byTactic` syntax span in `tree` (for regular Lean `:= by` proofs),
returning `(byKeywordEndSpan, tacticSeqBodySpan)`. -/
private def findOuterByTacticSpan? (tree : InfoTree) (fm : FileMap) : Option (RpcSpan × RpcSpan) :=
  let hits := tree.collectNodesBottomUp fun _ info _ acc =>
    match info with
    | .ofTacticInfo ti =>
      if ti.stx.getKind == `Lean.Parser.Term.byTactic then
        match syntaxRpcSpan? fm ti.stx[0], syntaxRpcSpan? fm ti.stx[1] with
        | some bySp, some seqSp => (bySp, seqSp) :: acc
        | some bySp, none => (bySp, bySp) :: acc
        | _, _ => acc
      else acc
    | _ => acc
  hits.head?

/-- Inspect `mctxAfter` for any assignment (direct `eAssignment` or `DelayedMetavarAssignment`)
to `mvarId` and return `(assignedExpr?, usedConstants, hasSorry)`. -/
private def inspectStepAssignment (mctxAfter : MetavarContext) (mvarId : MVarId) :
    Option Expr × Array Name × Bool :=
  match mctxAfter.eAssignment.find? mvarId with
  | some e =>
    let consts := e.getUsedConstants
    (some e, consts, e.hasSorry || consts.contains ``sorryAx)
  | none =>
    match mctxAfter.dAssignment.find? mvarId with
    | some da =>
      match mctxAfter.eAssignment.find? da.mvarIdPending with
      | some e =>
        let consts := e.getUsedConstants
        (some e, consts, e.hasSorry || consts.contains ``sorryAx)
      | none => (none, #[], false)
    | none => (none, #[], false)

/-- Find the declaration name introduced by a command `InfoTree`. -/
private def findCommandDeclNames (tree : InfoTree) (env : Environment) : Array Name :=
  let raw := tree.collectNodesBottomUp fun _ info _ acc =>
    match info with
    | .ofTermInfo ti =>
      if ti.isBinder then
        match ti.expr.consumeMData with
        | .const c _ =>
          if env.contains c && !acc.contains c then c :: acc else acc
        | _ => acc
      else acc
    | _ => acc
  raw.reverse.toArray

/-- Check whether any top-level `byTactic` node in `tree` still has open `goalsAfter`. -/
private def treeHasOpenByGoals (tree : InfoTree) : Bool :=
  let openList := tree.collectNodesBottomUp fun _ info _ acc =>
    match info with
    | .ofTacticInfo ti =>
      if ti.stx.getKind == `Lean.Parser.Term.byTactic && !ti.goalsAfter.isEmpty then
        true :: acc
      else acc
    | _ => acc
  !openList.isEmpty

/-- Collect all atomic `ExtractedStep`s from an `InfoTree` using container recursion and
atomic-tactic pruning so internal macro expansions aren't duplicated. -/
private def sortAndIndexSteps (steps : Array ExtractedStep) : Array ExtractedStep :=
  let sorted := (steps.toList.mergeSort fun a b =>
    a.span.startLine < b.span.startLine ||
    (a.span.startLine == b.span.startLine && a.span.startChar ≤ b.span.startChar)).toArray
  sorted.mapIdx fun i s => { s with idx := i }

partial def extractAtomicSteps (tree : InfoTree) (fm : FileMap) : IO (Array ExtractedStep) := do
  let seenRef ← IO.mkRef ({} : Std.HashSet (Nat × Nat × Nat × Nat))
  let rec visitInto (outRef : IO.Ref (Array ExtractedStep)) (ctx? : Option ContextInfo) (t : InfoTree) : IO Unit := do
    match t with
    | .context pci child =>
      visitInto outRef (pci.mergeIntoOuter? ctx?) child
    | .hole _ => pure ()
    | .node info children =>
      match info, ctx? with
      | .ofTacticInfo ti, some ctx =>
        let k := ti.stx.getKind
        if isBranchContainerKind k then
          if let some span := syntaxRpcSpan? fm ti.stx then
            let key := (span.startLine, span.startChar, span.endLine, span.endChar)
            let seen ← seenRef.get
            if !seen.contains key then
              seenRef.set (seen.insert key)
              let childRef ← IO.mkRef (#[] : Array ExtractedStep)
              for c in children do visitInto childRef ctx? c
              let childSteps := sortAndIndexSteps (← childRef.get)
              if !childSteps.isEmpty then
                let raw := syntaxSourceString ti.stx
                let cur ← outRef.get
                outRef.set (cur.push {
                  idx := cur.size
                  rawSource := raw
                  stxKind := k
                  span
                  sourceMode := .lean
                  ctx
                  mctxBefore := ti.mctxBefore
                  mctxAfter := ti.mctxAfter
                  goalsBefore := ti.goalsBefore
                  goalsAfter := ti.goalsAfter
                  hasSorry := childSteps.any (·.hasSorry)
                  children := childSteps
                })
            else
              for c in children do visitInto outRef ctx? c
          else
            for c in children do visitInto outRef ctx? c
        else if isContainerTacticKind k then
          for c in children do visitInto outRef ctx? c
        else if let some span := syntaxRpcSpan? fm ti.stx then
          let raw := syntaxSourceString ti.stx
          if raw.isEmpty || raw == "by" || raw.startsWith "by " || raw.startsWith "by\n" || raw.startsWith "by\t" then
            for c in children do visitInto outRef ctx? c
          else
            let key := (span.startLine, span.startChar, span.endLine, span.endChar)
            let seen ← seenRef.get
            if !seen.contains key then
              seenRef.set (seen.insert key)
              let mode : StepSourceMode := if isEnglishTacticKind k then .english else .lean
              let (assigned?, consts, assignSorry) :=
                match ti.goalsBefore.head? with
                | some g => inspectStepAssignment ti.mctxAfter g
                | none => (none, #[], false)
              -- For `have ... := by ...` steps, also collect nested sub-tactics into `children`
              let mut nestedChildren : Array ExtractedStep := #[]
              if mode == .lean && (raw.startsWith "have " || raw.startsWith "suffices ") && (raw.splitOn ":= by").length > 1 then
                let childRef ← IO.mkRef (#[] : Array ExtractedStep)
                for c in children do visitInto childRef ctx? c
                nestedChildren := sortAndIndexSteps (← childRef.get)
              let hasSorry := assignSorry || raw == "sorry" || raw == "admit" || raw.startsWith "sorry " || nestedChildren.any (·.hasSorry)
              let cur ← outRef.get
              outRef.set (cur.push {
                idx := cur.size
                rawSource := raw
                stxKind := k
                span
                sourceMode := mode
                ctx
                mctxBefore := ti.mctxBefore
                mctxAfter := ti.mctxAfter
                goalsBefore := ti.goalsBefore
                goalsAfter := ti.goalsAfter
                assignedExpr? := assigned?
                usedConstants := consts
                hasSorry
                children := nestedChildren
                implicitDetails := collectImplicitDetails children
                recordedLeanTactics := if mode == .english then collectRecordedLeanTactics children else #[]
              })
            pure ()
        else
          for c in children do visitInto outRef ctx? c
      | _, _ =>
        for c in children do visitInto outRef ctx? c
  let rootRef ← IO.mkRef (#[] : Array ExtractedStep)
  visitInto rootRef none tree
  return sortAndIndexSteps (← rootRef.get)

/-- Compute the 0-based `RpcSpan` of a declaration from `declRangeExt` or fallback to steps. -/
private def declRpcSpan (env : Environment) (declName : Name) (steps : Array ExtractedStep) : RpcSpan :=
  match declRangeExt.find? (asyncMode := .local) env declName with
  | some r =>
    { startLine := r.range.pos.line - 1
      startChar := r.range.pos.column
      endLine := r.range.endPos.line - 1
      endChar := r.range.endPos.column }
  | none =>
    match steps[0]? with
    | some first =>
      let last := steps.back?.getD first
      { startLine := first.span.startLine
        startChar := first.span.startChar
        endLine := last.span.endLine
        endChar := last.span.endChar }
    | none => { startLine := 0, startChar := 0, endLine := 0, endChar := 0 }

/-- Extract all theorem/lemma declarations and their atomic proof steps from one command `InfoTree`. -/
def extractTree (tree : InfoTree) : IO (Array ExtractedDecl) := do
  let some ctx := commandContext? tree | return #[]
  let env := ctx.env
  let fm := ctx.fileMap
  let steps ← extractAtomicSteps tree fm
  let outerOpenGoals := treeHasOpenByGoals tree
  let declNames := findCommandDeclNames tree env
  let distillMetas := collectDistillDeclMetas tree
  let outerBySpan? := findOuterByTacticSpan? tree fm
  let mut out : Array ExtractedDecl := #[]
  for declName in declNames do
    if let some cinfo := env.find? declName then
      let isThm := match cinfo with
        | .thmInfo _ => true
        | .defnInfo _ => !steps.isEmpty
        | _ => false
      if isThm then
        let title? := (findByDecl? env declName).map (·.phrase)
        let role := match cinfo with
          | .thmInfo _ => "theorem"
          | _ => "definition"
        let baseSpan := declRpcSpan env declName steps
        let meta? := distillMetas.find? (·.declName == declName)
        let span : RpcSpan := match meta? with
          | some m =>
            let endL := match m.bodySpan? with
              | some bs => max m.headerSpan.endLine bs.endLine
              | none => max baseSpan.endLine m.headerSpan.endLine
            let endC := match m.bodySpan? with
              | some bs => bs.endChar
              | none => baseSpan.endChar
            { startLine := min baseSpan.startLine m.headerSpan.startLine
              startChar := m.headerSpan.startChar
              endLine := endL
              endChar := endC }
          | none => baseSpan
        let declSteps := steps.filter fun s =>
          s.span.startLine ≥ span.startLine && s.span.endLine ≤ span.endLine + 1
        let activeSteps := if declSteps.isEmpty then steps else declSteps
        let (headerOrigin, headerSpan?, bodySpan?, isTermProof) :=
          match meta? with
          | some m => (.english, some m.headerSpan, m.bodySpan?, false)
          | none =>
            match outerBySpan? with
            | some (bySp, seqSp) =>
              let hSp : RpcSpan := {
                startLine := span.startLine
                startChar := span.startChar
                endLine := bySp.endLine
                endChar := bySp.endChar
              }
              (.lean, some hSp, some seqSp, false)
            | none =>
              (.lean, some span, none, activeSteps.isEmpty)
        -- Conservatively treat `collectAxioms` failure as unverified (`hasSorry := true`)
        let (axioms, axiomsFailed) ←
          try
            let ax ← ctx.runMetaM {} (Lean.collectAxioms declName)
            pure (ax, false)
          catch _ => pure (#[], true)
        let hasSorry := axiomsFailed || axioms.contains ``sorryAx || activeSteps.any (·.hasSorry)
        let hasOpenGoals :=
          outerOpenGoals ||
          match activeSteps.back? with
          | some last => !last.goalsAfter.isEmpty
          | none => false
        out := out.push {
          declName
          title?
          role
          span
          headerSpan?
          bodySpan?
          headerOrigin
          isTermProof
          ctx
          declType := cinfo.type
          proofTerm? := cinfo.value? (allowOpaque := true)
          steps := activeSteps
          hasSorry
          hasOpenGoals
        }
  -- Fallback for `example` (which has steps but no named ConstantInfo in env)
  if out.isEmpty then
   if let some first := steps[0]? then
    let goalType ←
      match first.goalsBefore.head? with
      | some g =>
        match first.mctxBefore.findDecl? g with
        | some md => pure md.type
        | none => pure (mkSort Level.zero)
      | none => pure (mkSort Level.zero)
    let span := declRpcSpan env `_example steps
    let (headerSpan?, bodySpan?, isTermProof) :=
      match outerBySpan? with
      | some (bySp, seqSp) =>
        (some { startLine := span.startLine, startChar := span.startChar, endLine := bySp.endLine, endChar := bySp.endChar },
         some seqSp, false)
      | none => (some span, none, false)
    let hasSorry := steps.any (·.hasSorry)
    let hasOpenGoals :=
      outerOpenGoals ||
      match steps.back? with | some last => !last.goalsAfter.isEmpty | none => false
    out := out.push {
      declName := `_example
      title? := none
      role := "example"
      span
      headerSpan?
      bodySpan?
      headerOrigin := .lean
      isTermProof
      ctx
      declType := goalType
      steps
      hasSorry
      hasOpenGoals
    }
  return out

end Distill.Informalize
