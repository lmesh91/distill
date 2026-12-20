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
  admittedDeps : Array Nat := #[]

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
  hasCitationWarning : Bool := false
  disallowedAxioms : Array String := #[]
  attachedNotations : Array NotationEntry := #[]
  leanText? : Option String := none
  /-- Source slice after the declaration identifier (`declId`), extracted purely from Lean syntax spans. -/
  declBodyText? : Option String := none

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

/-- True if `stx` contains a sentence-level parse-recovery node (`Distill.English.dsbError`). -/
private partial def syntaxHasParseError (stx : Syntax) : Bool :=
  stx.getKind == `Distill.English.dsbError || stx.getArgs.any syntaxHasParseError

/-- Clean source snippet of a syntax node. -/
def syntaxSourceString (stx : Syntax) : String :=
  let isSkip (ln : String) := let t := ln.trimAscii.toString; t.isEmpty || t.startsWith "--"
  let lines := (stx.reprint.getD "").trimAscii.toString.splitOn "\n" |>.dropWhile isSkip |>.reverse |>.dropWhile isSkip |>.reverse
  (String.intercalate "\n" lines).trimAscii.toString

/-- Source snippet preserving original authored text from `fm.source` when `stx` contains a
parse-error recovery node (`dsbError`), rather than printing the diagnostic error string literal. -/
private def syntaxSourceStringWithFile (fm : FileMap) (stx : Syntax) : String :=
  if syntaxHasParseError stx then
    match stx.getPos? (canonicalOnly := true), stx.getTailPos? (canonicalOnly := true) with
    | some s, some e =>
      if s < e then
        let isSkip (ln : String) := let t := ln.trimAscii.toString; t.isEmpty || t.startsWith "--"
        let lines := (String.Pos.Raw.extract fm.source s e).trimAscii.toString.splitOn "\n"
          |>.dropWhile isSkip |>.reverse |>.dropWhile isSkip |>.reverse
        (String.intercalate "\n" lines).trimAscii.toString
      else syntaxSourceString stx
    | _, _ => syntaxSourceString stx
  else syntaxSourceString stx

/-- Find the tail byte position of the first `declId` syntax node inside a declaration command. -/
partial def findDeclIdTailPos? (stx : Syntax) : Option String.Pos.Raw :=
  if stx.getKind == ``Lean.Parser.Command.declId then
    stx.getTailPos? (canonicalOnly := true)
  else
    stx.getArgs.findSome? findDeclIdTailPos?

/-- Extract the declaration body text (signature + value/equations) directly from syntax spans
after `declId`, avoiding any keyword/name substring matching. -/
def extractDeclBodyText? (fm : FileMap) (stx : Syntax) : Option String := do
  let afterId ← findDeclIdTailPos? stx
  let endPos ← stx.getTailPos? (canonicalOnly := true)
  if afterId < endPos then
    let slice := String.Pos.Raw.extract fm.source afterId endPos
    let trimmed := slice.trimAscii.toString
    if trimmed.isEmpty then none else some trimmed
  else
    none

/-- Determine whether a tactic `Syntax` node is a Distill English tactic (`Distill.English.dt*`). -/
def isEnglishTacticKind (k : Name) : Bool :=
  let s := toString k
  (s.startsWith "Distill.English.dt") ||
  s.startsWith "Distill.English.dsSentence"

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
  k == ``Lean.Parser.Tactic.case'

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

/-- Collect step indices of recovery-admitted hypotheses consumed by this step (`AdmittedDependency`). -/
private partial def collectAdmittedDeps (children : PersistentArray InfoTree) : Array Nat := Id.run do
  let mut acc : Array Nat := #[]
  let rec go (t : InfoTree) (out : Array Nat) : Array Nat :=
    match t with
    | .context _ inner => go inner out
    | .node info cs =>
      let out := match info with
        | .ofCustomInfo ci =>
          match ci.value.get? AdmittedDependency with
          | some dep => dep.stepIndices.foldl (init := out) fun a n => if a.contains n then a else a.push n
          | none => out
        | _ => out
      cs.foldl (init := out) fun a c => go c a
    | .hole _ => out
  for c in children do
    acc := go c acc
  return acc.qsort (· < ·)

/-- Check whether any top-level `byTactic` node in `tree` still has open `goalsAfter`. -/
private def treeHasCitationWarning (tree : InfoTree) : Bool :=
  !(tree.collectNodesBottomUp fun _ info _ acc =>
    match info with
    | .ofCustomInfo ci => if ci.value.get? CitationWarning |>.isSome then true :: acc else acc
    | _ => acc).isEmpty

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
        let isAltBranch := k == `null && (syntaxSourceString ti.stx).startsWith "| "
        if isBranchContainerKind k || isAltBranch then
          let span? := syntaxRpcSpan? fm ti.stx
          if let some span := span? then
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
                  stxKind := if isAltBranch then ``Lean.Parser.Tactic.case else k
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
        else if isContainerTacticKind k || (k.toString.endsWith "dtSentence" && children.any fun c =>
            match c with
            | .node (.ofTacticInfo cti) _ => isEnglishTacticKind cti.stx.getKind
            | .context _ (.node (.ofTacticInfo cti) _) => isEnglishTacticKind cti.stx.getKind
            | _ => false) then
          for c in children do visitInto outRef ctx? c
        else if let some span := syntaxRpcSpan? fm ti.stx then
          let raw := syntaxSourceStringWithFile fm ti.stx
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
              let hasNestedEnglish := mode == .english && children.any fun c =>
                match c with
                | .node (.ofTacticInfo cti) _ => isEnglishTacticKind cti.stx.getKind
                | .context _ (.node (.ofTacticInfo cti) _) => isEnglishTacticKind cti.stx.getKind
                | _ => false
              if hasNestedEnglish || (mode == .lean && raw.startsWith "have " && (raw.splitOn ":= by").length > 1) then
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
                admittedDeps := collectAdmittedDeps children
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

/-- Determine whether a declaration name is a compiler-generated auxiliary/projection/instance
that should not be emitted as a standalone user declaration. -/
private def isAuxiliaryDeclName (env : Environment) (declName : Name) : Bool :=
  let s := declName.toString
  let last := declName.getString!
  s.startsWith "_" || last.startsWith "_" ||
  last == "mk" || last == "rec" || last == "recOn" || last == "casesOn" ||
  last == "noConfusion" || last == "noConfusionType" || last == "brecOn" ||
  last == "below" || last == "ibelow" || last == "binductionOn" ||
  last == "sizeOf_spec" || last == "inj" || last == "injEq" ||
  Meta.isInstanceCore env declName ||
  (last.startsWith "instDecidable" || last.startsWith "instBEq" || last.startsWith "instRepr" || last.startsWith "instInhabited") ||
  (env.isProjectionFn declName) ||
  (match env.find? declName with
   | some (.defnInfo _) =>
     -- Skip `@[app_unexpander]` / `Macro` / `TermElab` / `CommandElab` helper defs
     let tyStr := toString (env.find? declName |>.map (·.type) |>.getD (mkSort Level.zero))
     (tyStr.splitOn "Unexpander").length > 1 || (tyStr.splitOn "Macro").length > 1 || (tyStr.splitOn "ParserDescr").length > 1 ||
     last.startsWith "unexpand" || Meta.isInstanceCore env declName
   | _ => false)

/-- Detect notations declared via standalone `notation`/`infix`/`infixl`/`infixr`/`prefix`/`postfix`
commands or typeclass `instance` declarations in a command `InfoTree`. -/
def extractFileNotations (tree : InfoTree) : Array (Name × NotationEntry) := Id.run do
  let some ctx := commandContext? tree | return #[]
  let env := ctx.env
  let mut out : Array (Name × NotationEntry) := #[]
  -- (a) Typeclass instances implementing notation classes (e.g. `instance : Inter (Set α)`)
  let declNames := findCommandDeclNames tree env
  for dn in declNames do
    if let some hit := detectInstanceNotation? env dn then
      out := out.push hit
  -- (b) Standalone `infix`/`infixl`/`infixr`/`prefix`/`postfix`/`notation` commands
  let cmdNodes := tree.collectNodesBottomUp fun _ info _ acc =>
    match info with
    | .ofCommandInfo ci => ci.stx :: acc
    | _ => acc
  for stx in cmdNodes do
    let raw := (stx.reprint.getD "").trimAscii.toString
    let fixity? : Option String :=
      if raw.startsWith "infixl" || raw.startsWith "infixr" || raw.startsWith "infix " ||
         raw.startsWith "scoped infix" || raw.startsWith "local infix" then some "infix"
      else if raw.startsWith "prefix" || raw.startsWith "scoped prefix" || raw.startsWith "local prefix" then some "prefix"
      else if raw.startsWith "postfix" || raw.startsWith "scoped postfix" || raw.startsWith "local postfix" then some "postfix"
      else if raw.startsWith "notation" || raw.startsWith "scoped notation" || raw.startsWith "local notation" then some "constant"
      else none
    if let some fixity := fixity? then
      -- Extract first quoted string literal as symbol and target constant after `=>`
      let qParts := raw.splitOn "\""
      if qParts.length >= 3 then
        let sym := qParts[1]!.trimAscii.toString
        let arrowParts := raw.splitOn "=>"
        if arrowParts.length >= 2 && !sym.isEmpty then
          let rhs := (arrowParts.getLast!).trimAscii.toString
          let rhsHead := (rhs.splitOn " ").headD ""
          let targetName := rhsHead.toName
          if !targetName.isAnonymous then
            let latex := (getLatexOverride? env targetName).getD (deriveDefaultLatex sym)
            out := out.push (targetName, {
              declName := targetName.toString
              symbol := sym
              latex
              fixity
              precedence := 65
              headConst? := some targetName.toString
              isTemplate := hasTemplatePlaceholder latex
            })
  return out

/-- Extract all declarations (`theorem`, `lemma`, `example`, `def`, `structure`, `inductive`)
and their atomic proof steps from one command `InfoTree`. -/
def extractTree (tree : InfoTree) : IO (Array ExtractedDecl) := do
  let some ctx := commandContext? tree | return #[]
  let env := ctx.env
  let fm := ctx.fileMap
  let steps ← extractAtomicSteps tree fm
  let outerOpenGoals := treeHasOpenByGoals tree
  let outerCitationWarn := treeHasCitationWarning tree
  let declNames := findCommandDeclNames tree env
  let distillMetas := collectDistillDeclMetas tree
  let outerBySpan? := findOuterByTacticSpan? tree fm
  let mut out : Array ExtractedDecl := #[]
  for declName in declNames do
    if declName.isAnonymous || isAuxiliaryDeclName env declName then
      continue
    if let some cinfo := env.find? declName then
      let meta? := distillMetas.find? (·.declName == declName)
      let role? : Option String := match meta?.bind (·.role?) with
        | some r => some r
        | none =>
          match cinfo with
          | .thmInfo _ => some "theorem"
          | .defnInfo _ => some "definition"
          | .inductInfo _ =>
            if isStructure env declName then some "structure" else some "inductive"
          | .axiomInfo _ => some "axiom"
          | .opaqueInfo _ => some "opaque"
          | _ => none
      if let some role := role? then
        let title? := (findByDecl? env declName).map (·.phrase)
        let baseSpan := declRpcSpan env declName steps
        let span : RpcSpan := match meta? with
          | some m =>
            let endL := match m.bodySpan? with
              | some bs => max m.headerSpan.endLine bs.endLine
              | none => max baseSpan.endLine m.headerSpan.endLine
            let endC := match m.bodySpan? with
              | some bs => bs.endChar
              | none => baseSpan.endChar
            { startLine := m.headerSpan.startLine
              startChar := m.headerSpan.startChar
              endLine := endL
              endChar := endC }
          | none => baseSpan
        let isProofRole := role == "theorem" || role == "lemma" || role == "example"
        let declSteps :=
          if isProofRole || !steps.isEmpty then
            steps.filter fun s =>
              s.span.startLine ≥ span.startLine && s.span.endLine ≤ span.endLine + 1
          else #[]
        let activeSteps := if isProofRole && declSteps.isEmpty then steps else declSteps
        let (headerOrigin, headerSpan?, bodySpan?, isTermProof) :=
          match meta? with
          | some m => (StepSourceMode.english, some m.headerSpan, m.bodySpan?, !isProofRole)
          | none =>
            match outerBySpan? with
            | some (bySp, seqSp) =>
              let hSp : RpcSpan := {
                startLine := span.startLine
                startChar := span.startChar
                endLine := bySp.endLine
                endChar := bySp.endChar
              }
              (StepSourceMode.lean, some hSp, some seqSp, false)
            | none =>
              (StepSourceMode.lean, some span, none, activeSteps.isEmpty)
        let (axioms, axiomsFailed) ←
          try
            let ax ← ctx.runMetaM {} (Lean.collectAxioms declName)
            pure (ax, false)
          catch _ => pure (#[], true)
        let disallowedRaw := axioms.filter fun ax => ax != ``sorryAx && !isAllowedAxiom ax
        let disallowedRaw :=
          if (cinfo matches .axiomInfo _) && !isAllowedAxiom declName && !disallowedRaw.contains declName then
            disallowedRaw.push declName
          else disallowedRaw
        let disallowedAxioms := disallowedRaw.map toString
        let (hasSorry, hasOpenGoals) ←
          if isProofRole then
            let hs := axiomsFailed || axioms.contains ``sorryAx || activeSteps.any (·.hasSorry)
            let ho :=
              outerOpenGoals ||
              match activeSteps.back? with
              | some last => !last.goalsAfter.isEmpty
              | none => false
            pure (hs, ho)
          else
            let valSorry := match cinfo.value? (allowOpaque := true) with
              | some v => v.hasSorry
              | none => false
            let hs := axiomsFailed || axioms.contains ``sorryAx || valSorry
            pure (hs, false)
        let attachedNotations := getNotationsForDecl env declName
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
          hasCitationWarning := outerCitationWarn
          disallowedAxioms
          attachedNotations
          leanText? := meta?.bind (·.leanText?) <|> (
            if !isProofRole then
              let cmdTexts := tree.collectNodesBottomUp fun _ info _ acc =>
                match info with
                | .ofCommandInfo ci =>
                  let s := (ci.stx.reprint.getD "").trimAscii.toString
                  if !s.isEmpty then s :: acc else acc
                | _ => acc
              cmdTexts.head?
            else none)
          declBodyText? :=
            if !isProofRole then
              let bodyTexts := tree.collectNodesBottomUp fun _ info _ acc =>
                match info with
                | .ofCommandInfo ci =>
                  match extractDeclBodyText? fm ci.stx with
                  | some b => b :: acc
                  | none => acc
                | _ => acc
              bodyTexts.head?
            else none
        }
  -- Fallback for `example` (which has steps but no named ConstantInfo in env)
  if out.isEmpty then
   if let some first := steps[0]? then
    let exMeta? := distillMetas.find? (·.declName == `_example)
    let goalType ←
      match first.goalsBefore.head? with
      | some g =>
        match first.mctxBefore.findDecl? g with
        | some md =>
          try
            let hasUnknownMVar (e : Expr) : Bool :=
              (e.find? fun sub => match sub with | .mvar id => !first.mctxBefore.decls.contains id | _ => false).isSome
            let lctxSafe := md.lctx.decls.toList.all fun d? => match d? with
              | none => true
              | some ld => !hasUnknownMVar ld.type
            if hasUnknownMVar md.type || !lctxSafe then pure md.type
            else
              ({ first.ctx with mctx := first.mctxBefore }).runMetaM md.lctx do
                let mut fvs : Array Expr := #[]
                for ld in md.lctx do
                  if !ld.isImplementationDetail then
                    fvs := fvs.push (mkFVar ld.fvarId)
                mkForallFVars fvs (← instantiateMVars md.type)
          catch _ => pure md.type
        | none => pure (mkSort Level.zero)
      | none => pure (mkSort Level.zero)
    let baseSpan := declRpcSpan env `_example steps
    let span := match exMeta? with
      | some m =>
        let endL := match m.bodySpan? with
          | some bs => max m.headerSpan.endLine bs.endLine
          | none => max baseSpan.endLine m.headerSpan.endLine
        let endC := match m.bodySpan? with | some bs => bs.endChar | none => baseSpan.endChar
        { startLine := min baseSpan.startLine m.headerSpan.startLine
          startChar := m.headerSpan.startChar
          endLine := endL
          endChar := endC }
      | none => baseSpan
    let (headerOrigin, headerSpan?, bodySpan?, isTermProof) :=
      match exMeta? with
      | some m => (.english, some m.headerSpan, m.bodySpan?, false)
      | none =>
        match outerBySpan? with
        | some (bySp, seqSp) =>
          (.lean,
           some { startLine := span.startLine, startChar := span.startChar, endLine := bySp.endLine, endChar := bySp.endChar },
           some seqSp, false)
        | none => (.lean, some span, none, false)
    let (exDisallowed, exAxSorry) ← do
      let mut usedConsts : Std.HashSet Name := {}
      let lastMctx := match steps.back? with | some last => last.mctxAfter | none => first.mctxAfter
      if let some g := first.goalsBefore.head? then
        try
          let pf ← ({ first.ctx with mctx := lastMctx }).runMetaM {} (instantiateMVars (mkMVar g))
          for c in pf.getUsedConstants do usedConsts := usedConsts.insert c
        catch _ => pure ()
      for st in steps do
        for g in st.goalsBefore do
          try
            let pf ← ({ st.ctx with mctx := st.mctxAfter }).runMetaM {} (instantiateMVars (mkMVar g))
            for c in pf.getUsedConstants do usedConsts := usedConsts.insert c
          catch _ => pure ()
      let mut disallowed : Array String := #[]
      let mut sawSorry : Bool := false
      for c in usedConsts do
        if c == ``sorryAx then
          sawSorry := true
        else
          try
            let axs ← ctx.runMetaM {} (Lean.collectAxioms c)
            for ax in axs do
              if ax == ``sorryAx then sawSorry := true
              else if !isAllowedAxiom ax then
                let axStr := toString ax
                if !disallowed.contains axStr then disallowed := disallowed.push axStr
          catch _ =>
            if let some (.axiomInfo _) := env.find? c then
              if !isAllowedAxiom c then
                let cStr := toString c
                if !disallowed.contains cStr then disallowed := disallowed.push cStr
      pure (disallowed, sawSorry)
    let hasSorry := exAxSorry || steps.any (·.hasSorry)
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
      headerOrigin
      isTermProof
      ctx
      declType := goalType
      steps
      hasSorry
      hasOpenGoals
      hasCitationWarning := outerCitationWarn
      disallowedAxioms := exDisallowed
    }
  return out

end Distill.Informalize
