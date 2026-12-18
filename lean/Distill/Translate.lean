import Distill.Informalizer.Pipeline
import Distill.Informalizer.Invariants
import Distill.Informalizer.Document
import Distill.Bidirectional.IR
import Distill.English
import Lean.Server.Rpc.RequestHandling

/-!
# The structured, versioned RPC interface for Distill

This module exposes both the legacy line-oriented `Distill.translate` method (preserved for
compatibility) and the structured, versioned document interface (schema v1) that powers
interactivity and establishes the foundation for bidirectional Distill:

* `Distill.inspect`: returns `DocumentInspection` (`schemaVersion := 1`) with persistent
  declaration/step IDs, hierarchical proof steps, many-to-many source spans, IR-originating
  semantic atoms, `VerificationSummary`, InfoTree-derived `semanticTokens`, and compatibility
  `lines`.
* `Distill.goalAt`: on-demand proof context inspection at a 0-based `{ line, character }`
  position, returning before/after goals in both Lean and English across nested proof blocks
  and multiple goals.
* `Distill.resolveAtom`: on-demand hover metadata resolution (English definition/theorem
  statement, Lean type signature, defining module, source line, docstring) from Lean's
  `Environment` and registered translators.
* `Distill.expandStep`: on-demand rendering of a step's `expansion?` detail block by persistent
  step ID.
-/

open Lean Server Elab Meta

namespace Distill

open Distill.Informalizer Distill.Informalizer.IR

/-! ## Legacy line-oriented interface (compatibility) -/

structure LineTranslation where
  /-- zero-based line in the document -/
  line : Nat
  /-- As JSON, a list of rich text nodes (`text`, `math`, `code`, or `atom`). -/
  english : Text
  deriving FromJson, ToJson, Repr, BEq

structure TranslateParams where
  deriving FromJson, ToJson

/-- The English of one proof, line by line. `env` is the environment after its declaration. -/
def lineTranslations (env : Environment) (p : Informalized) : Array LineTranslation := Id.run do
  let mut out := #[]
  let nameLine? := (declRangeExt.find? (asyncMode := .local) env p.ir.decl).map
    (·.selectionRange.pos.line)
  if let some statement := p.english.statement? then
    -- The line of the declaration's name, or of the proof if it has none (`example`).
    if let some line := nameLine? <|> nodeLine? p.ir 0 then
      out := out.push { line := line - 1, english := statement }
  -- A step that no tactic stands for (the conclusion of a split, what is left to prove) is shown
  -- with the step before it, or else where the proof starts.
  let mut last? := (nodeLine? p.ir 0 <|> nameLine?).map (· - 1)
  for s in p.english.steps do
    let line? := (stepLine? p.ir s).map (· - 1) <|> last?
    if let some line := line? then
      out := out.push { line, english := s.text }
      last? := some line
  return out

/-- The English of the proofs in the InfoTree of one elaborated command. -/
def translateTree (tree : InfoTree) : IO (Array LineTranslation) := do
  let some ctx := commandContext? tree | return #[]
  return (← informalizeTree tree).flatMap (lineTranslations ctx.env)

/-- The English of the proofs in a document, given the InfoTrees of its commands, by line. -/
def translateTrees (trees : Array InfoTree) : IO (Array LineTranslation) := do
  let lines ← trees.flatMapM translateTree
  -- Stable, so a line's statement stays before its steps.
  return (lines.toList.mergeSort (·.line ≤ ·.line)).toArray

/-- Legacy RPC method preserved for compatibility. -/
@[server_rpc_method]
def translate (_ : TranslateParams) : RequestM (RequestTask (Array LineTranslation)) := do
  let doc ← RequestM.readDoc
  RequestM.mapTaskCostly doc.cmdSnaps.waitAll fun (snaps, _) =>
    translateTrees (snaps.toArray.map (·.infoTree))

/-! ## Structured, versioned document interface (schema v1) -/

/-- A single InfoTree-derived semantic syntax highlight token (0-based line and character). -/
structure SemanticToken where
  line : Nat
  startChar : Nat
  length : Nat
  /-- `"theorem" | "definition" | "type" | "tactic" | "variable" | "hypothesis" | "constructor" | "sorry"` -/
  tokenType : String
  leanName? : Option String := none
  deriving Inhabited, Repr, BEq, FromJson, ToJson

/-- One declaration in the structured document inspection payload. -/
structure InteractiveDecl where
  /-- Structural document path ID (`decl:<name>`). -/
  id : String
  declName : String
  role : String
  span : RpcSpan
  statement? : Option Text := none
  verification : VerificationSummary
  steps : Array InteractiveStep
  deriving Inhabited, Repr, FromJson, ToJson

/-- Top-level structured document payload returned by `Distill.inspect`. -/
structure DocumentInspection where
  schemaVersion : Nat := 2
  declarations : Array InteractiveDecl
  semanticTokens : Array SemanticToken
  lines : Array LineTranslation
  deriving Inhabited, Repr, FromJson, ToJson

structure InspectParams where
  authoredOverlays : Array AuthoredOverlay := #[]
  deriving Inhabited, Repr, ToJson

instance : FromJson InspectParams where
  fromJson? j := do
    let authoredOverlays := (j.getObjValAs? (Array AuthoredOverlay) "authoredOverlays").toOption.getD #[]
    pure { authoredOverlays }

/-- Checks whether a declaration's `ProofIR` or `PresentedDecl` contains `sorry` or open goals.
Uses the formally verified `Distill.Informalizer.blockHasGapsAndSorry` from `Invariants.lean`. -/
private def proofGapsAndSorry (ir : ProofIR) (d : PresentedDecl) : Bool × Bool :=
  let (bGap, bSorry) := Distill.Informalizer.blockHasGapsAndSorry d.proof
  let irHasSorry := ir.goals.toList.any fun (_, gi) =>
    match gi.assignment? with
    | some a => a.proof.hasSorry
    | none => false
  let irHasOpen := ir.goals.toList.any fun (_, gi) => gi.assignment?.isNone
  (bGap || irHasOpen, bSorry || irHasSorry)

/-- Computes the 0-based `RpcSpan` of a declaration from `declRangeExt` or its `ProofIR` nodes. -/
private def declSpan (env : Environment) (ir : ProofIR) : RpcSpan :=
  match declRangeExt.find? (asyncMode := .local) env ir.decl with
  | some r =>
    { startLine := r.range.pos.line - 1
      startChar := r.range.pos.column
      endLine := r.range.endPos.line - 1
      endChar := r.range.endPos.column }
  | none =>
    let spans := nodeRpcSpans ir (ir.nodes.map (·.id))
    match spans[0]? with
    | some first =>
      let last := spans.back?.getD first
      { startLine := first.startLine
        startChar := first.startChar
        endLine := last.endLine
        endChar := last.endChar }
    | none => { startLine := 0, startChar := 0, endLine := 0, endChar := 0 }

/-- Checks whether `decl` transitively depends on `sorryAx` in `env` via BFS over used constants. -/
private def declDependsOnSorry (env : Environment) (decl : Name) : Bool := Id.run do
  if !env.contains decl then return false
  let mut visited : Std.HashSet Name := {}
  let mut queue : List Name := [decl]
  while !queue.isEmpty do
    match queue with
    | [] => break
    | cur :: rest =>
      queue := rest
      if cur == ``sorryAx then return true
      if visited.contains cur then continue
      visited := visited.insert cur
      if let some cinfo := env.find? cur then
        for c in cinfo.type.getUsedConstants do
          if !visited.contains c then queue := c :: queue
        if let some val := cinfo.value? (allowOpaque := true) then
          for c in val.getUsedConstants do
            if !visited.contains c then queue := c :: queue
  return false

/-- Builds a `VerificationSummary` using the formally verified `VerificationSummary.fromCheck`. -/
private def buildVerificationSummary (env : Environment) (p : Informalized) : VerificationSummary :=
  let (hasGaps, hasSorryDirect) := proofGapsAndSorry p.ir p.presented
  let hasSorry := hasSorryDirect || declDependsOnSorry env p.ir.decl
  let skipped := p.skipped.map (fun s => toString s.pass)
  match p.verification? with
  | some v =>
    let stmtOk := match v.statement with | .failed _ => false | _ => true
    let proofOk := match v.proof with | .failed _ => false | _ => true
    VerificationSummary.fromCheck stmtOk proofOk hasSorry hasGaps skipped
  | none =>
    VerificationSummary.fromCheck false false hasSorry hasGaps skipped

/-- Classifies a Lean constant for InfoTree-driven semantic syntax highlighting. -/
private def classifyConst (env : Environment) (decl : Name) : String :=
  if decl == ``sorryAx then "sorry"
  else match env.find? decl with
  | some (.thmInfo _) => "theorem"
  | some (.ctorInfo _) => "constructor"
  | some (.inductInfo _) => "type"
  | some (.defnInfo info) =>
    if info.type.isSort then "type" else "definition"
  | some (.axiomInfo info) =>
    if info.type.isProp then "theorem" else "definition"
  | _ => "definition"

/-- Extracts InfoTree-derived semantic tokens (0-based line, startChar, length) for one command. -/
def extractSemanticTokens (tree : InfoTree) : IO (Array SemanticToken) := do
  let some ctx := commandContext? tree | return #[]
  let fileMap := ctx.fileMap
  let env := ctx.env
  let mut tokens : Array SemanticToken := #[]
  let mut seen : Std.HashSet (Nat × Nat × Nat) := {}
  let addTok (pos endPos : String.Pos.Raw) (tokType : String) (leanName? : Option String)
      (tokens : Array SemanticToken) (seen : Std.HashSet (Nat × Nat × Nat)) :
      Array SemanticToken × Std.HashSet (Nat × Nat × Nat) :=
    let start := fileMap.toPosition pos
    let stop := fileMap.toPosition endPos
    if start.line != stop.line || stop.column ≤ start.column then
      (tokens, seen)
    else
      let line := start.line - 1
      let col := start.column
      let len := stop.column - start.column
      let key := (line, col, len)
      if seen.contains key then (tokens, seen)
      else (tokens.push { line, startChar := col, length := len, tokenType := tokType, leanName? },
            seen.insert key)
  let infos := tree.deepestNodes fun _ info _ =>
    match info with
    | .ofTermInfo ti =>
      if ti.stx.isIdent then some (Sum.inl ti) else none
    | .ofTacticInfo ti =>
      if ti.stx.getPos? (canonicalOnly := true) |>.isSome then some (Sum.inr ti) else none
    | _ => none
  for item in infos do
    match item with
    | .inl ti =>
      if let (some pos, some endPos) :=
          (ti.stx.getPos? (canonicalOnly := true), ti.stx.getTailPos? (canonicalOnly := true)) then
        let e := ti.expr.consumeMData
        match e with
        | .const c _ =>
          let (t', s') := addTok pos endPos (classifyConst env c) (some (toString c)) tokens seen
          tokens := t'; seen := s'
        | .fvar fv =>
          let isPropVar ← match ti.lctx.find? fv with
            | some ldecl =>
              try ctx.runMetaM ti.lctx (Meta.isProp ldecl.type)
              catch _ => pure false
            | none => pure false
          let tokType := if isPropVar then "hypothesis" else "variable"
          let name? := (ti.lctx.find? fv).map (fun d => toString d.userName.eraseMacroScopes)
          let (t', s') := addTok pos endPos tokType name? tokens seen
          tokens := t'; seen := s'
        | _ => pure ()
    | .inr ti =>
      -- Highlight the tactic head token if it is a single-line identifier or keyword atom
      if let some head := ti.stx.getHead? then
        if let (some pos, some endPos) :=
            (head.getPos? (canonicalOnly := true), head.getTailPos? (canonicalOnly := true)) then
          let raw := (head.reprint.getD "").trimAscii.toString
          if raw == "sorry" || raw == "admit" then
            let (t', s') := addTok pos endPos "sorry" (some raw) tokens seen
            tokens := t'; seen := s'
  return tokens

/-- Maps a Lean operator constant to its canonical Distill concept name and title, if any. -/
private def canonicalOpAtom? (env : Environment) (c : Name) : Option (Name × String) :=
  let pick (preferred : Name) (title : String) : Option (Name × String) :=
    if env.contains preferred then some (preferred, title) else some (c, title)
  if c == ``Membership.mem || c == ``Distill.Set.mem then pick ``Distill.Set.mem "set membership"
  else if c == ``HasSubset.Subset || c == ``Distill.Set.Subset then pick ``Distill.Set.Subset "subset"
  else if c == ``Inter.inter || c == ``Distill.Set.Intersection then pick ``Distill.Set.Intersection "intersection"
  else if c == ``Union.union || c == ``Distill.Set.Union then pick ``Distill.Set.Union "union"
  else if c == ``Not then some (``Not, "negation")
  else if c == ``And then some (``And, "conjunction")
  else if c == ``Or then some (``Or, "disjunction")
  else if c == ``Iff then some (``Iff, "iff")
  else none

/-- Extracts InfoTree constants (operators, concepts, cited theorems, definitions) and hypotheses
anchored to 0-based source lines for populating `InteractiveStep.spanAtoms`. -/
private def extractInfoTreeSpanAtoms (tree : InfoTree) : IO (Array (Nat × SpanAtom)) := do
  let some ctx := commandContext? tree | return #[]
  let fileMap := ctx.fileMap
  let env := ctx.env
  let mut out : Array (Nat × SpanAtom) := #[]
  let mut constCache : Std.HashMap Name (Option SpanAtom) := {}
  let mut seen : Std.HashSet (Nat × String) := {}
  let infos := tree.deepestNodes fun _ info _ =>
    match info with
    | .ofTermInfo ti =>
      if (ti.stx.getPos? (canonicalOnly := true)).isSome then some ti else none
    | _ => none
  for ti in infos do
    let some pos := ti.stx.getPos? (canonicalOnly := true) | continue
    let line := (fileMap.toPosition pos).line - 1
    let e := ti.expr.consumeMData
    match e with
    | .const c _ =>
      let sa? ← match constCache.get? c with
        | some cached => pure cached
        | none => do
          let computed : Option SpanAtom ← do
            if c == ``sorryAx || c.isInternal then
              pure none
            else if let some (targetDecl, title) := canonicalOpAtom? env c then
              let info ← try
                ctx.runMetaM {} (constAtomInfo .definition title targetDecl)
              catch _ =>
                pure { kind := .definition, title, leanName? := some (toString targetDecl) }
              let triggers := #[title, toString targetDecl, shortConstName targetDecl] ++
                operatorTriggersFor (some (toString targetDecl)) ""
              pure (some { triggers, atom := info })
            else if let some spec := findConceptSpec? env c then
              let info ← try
                ctx.runMetaM {} (constAtomInfo .definition spec.name c (if spec.definition.isEmpty then none else some spec.definition))
              catch _ =>
                pure { kind := .definition, title := spec.name, leanName? := some (toString c) }
              let mut trigs : Array String := #[spec.name, toString c, shortConstName c]
              if let some sg := spec.nounSingular? then trigs := trigs.push sg
              if let some pl := spec.nounPlural? then trigs := trigs.push pl
              pure (some { triggers := trigs, atom := info })
            else
              match env.find? c with
              | some (.thmInfo _) =>
                let short := shortConstName c
                let info ← try
                  ctx.runMetaM {} (constAtomInfo .theorem short c)
                catch _ =>
                  pure { kind := .theorem, title := short, leanName? := some (toString c) }
                let last := (toString c).splitOn "." |>.getLast?.getD short
                pure (some { triggers := #[toString c, short, last], atom := info })
              | some (.defnInfo dinfo) =>
                let s := toString c
                if dinfo.type.isSort || s.startsWith "Lean." || s.startsWith "Init." || s.startsWith "Std." then
                  pure none
                else
                  let short := shortConstName c
                  let info ← try
                    ctx.runMetaM {} (constAtomInfo .definition short c)
                  catch _ =>
                    pure { kind := .definition, title := short, leanName? := some s }
                  let last := s.splitOn "." |>.getLast?.getD short
                  pure (some { triggers := #[s, short, last], atom := info })
              | _ => pure none
          constCache := constCache.insert c computed
          pure computed
      if let some sa := sa? then
        let key := (line, sa.atom.leanName?.getD sa.atom.title)
        if !seen.contains key then
          seen := seen.insert key
          out := out.push (line, sa)
    | .fvar fv =>
      if let some ldecl := ti.lctx.find? fv then
        if !ldecl.isAuxDecl then
          let nm := toString ldecl.userName.eraseMacroScopes
          let key := (line, s!"hyp:{nm}")
          if !nm.isEmpty && !seen.contains key then
            let isPropVar ← try ctx.runMetaM ti.lctx (Meta.isProp ldecl.type) catch _ => pure false
            if isPropVar then
              let sig? ← try some <$> ctx.runMetaM ti.lctx (exprLeanString ldecl.type) catch _ => pure none
              let info : AtomInfo := {
                kind := .hypothesis
                title := nm
                leanName? := some nm
                leanSignature? := sig?
              }
              seen := seen.insert key
              out := out.push (line, { triggers := #[nm], atom := info })
    | _ => pure ()
  return out

/-- Enriches an `InteractiveStep` tree with InfoTree `SpanAtom`s whose lines fall inside each step's
`leanSpans` (plus all `Text.atom` nodes on the step and its children). -/
private partial def enrichStepSpanAtoms (lineAtoms : Array (Nat × SpanAtom))
    (step : InteractiveStep) : InteractiveStep :=
  let children' := step.children.map (enrichStepSpanAtoms lineAtoms)
  let matched := lineAtoms.filterMap fun (ln, sa) =>
    if step.leanSpans.any (fun sp => ln >= sp.startLine && ln <= sp.endLine) then some sa else none
  let childAtoms := children'.foldl (fun acc c => mergeSpanAtoms acc c.spanAtoms) #[]
  let merged := mergeSpanAtoms step.spanAtoms
    (mergeSpanAtoms (collectTextSpanAtoms step.text) (mergeSpanAtoms childAtoms matched))
  { step with children := children', spanAtoms := merged }

/-- Inspects a single command's `InfoTree`, returning its interactive declarations, semantic
tokens, and compatibility line translations. -/
def inspectTree (tree : InfoTree) :
    IO (Array InteractiveDecl × Array SemanticToken × Array LineTranslation) := do
  let some ctx := commandContext? tree | return (#[], #[], #[])
  let tokens ← try extractSemanticTokens tree catch _ => pure #[]
  let lineAtoms ← try extractInfoTreeSpanAtoms tree catch _ => pure #[]
  let proofs ← informalizeTree tree (config := { verify := true, interactive := true })
  let mut decls : Array InteractiveDecl := #[]
  let mut lines : Array LineTranslation := #[]
  for p in proofs do
    lines := lines ++ lineTranslations ctx.env p
    let cmdEnv :=
      match tree with
      | .context (.commandCtx ci) _ => ci.cmdEnv?.getD ci.env
      | _ => ctx.env
    let summary := buildVerificationSummary cmdEnv p
    let rawSteps ←
      if summary.proofVerified then
        try
          ctx.runMetaM {} (p.ir.withContext (renderInteractiveTree p.ir p.presented))
        catch _ =>
          pure (renderQuotedInteractiveTree p.ir p.presented)
      else
        pure (renderQuotedInteractiveTree p.ir p.presented)
    let steps := rawSteps.map (enrichStepSpanAtoms lineAtoms)
    let declName := toString p.ir.decl
    decls := decls.push {
      id := makeDocumentId declName []
      declName
      role := roleLabel p.presented.role
      span := declSpan ctx.env p.ir
      statement? := p.english.statement?
      verification := summary
      steps
    }
  return (decls, tokens, lines)

/-- Converts a `DocDeclItem` into an `InteractiveDecl` for unified document inspection. -/
private def docDeclItemToInteractive (item : DocDeclItem) : InteractiveDecl :=
  {
    id := item.id
    declName := item.declName
    role := item.role
    span := item.span
    statement? := item.statement?
    verification := item.verification
    steps := item.steps
  }

/-- Inspects all commands in a document, optionally interleaving top-level comments from `source?`
and reconciling user-authored English overlays (`authoredOverlays`) into the unified Presentation IR. -/
def inspectTreesWithSource (trees : Array InfoTree) (source? : Option String := none)
    (authoredOverlays : Array AuthoredOverlay := #[]) :
    IO DocumentInspection := do
  let mut decls : Array InteractiveDecl := #[]
  let mut docItemsAll : Array DocDeclItem := #[]
  let mut notationsAll : Array NotationInstanceInfo := #[]
  let mut conceptsAll : Array ExtractedConceptCmd := #[]
  let mut tokens : Array SemanticToken := #[]
  let mut lines : Array LineTranslation := #[]
  let mut seenDecls : Std.HashSet Name := {}
  let finalEnv? : Option Environment :=
    trees.reverse.findSome? fun t =>
      match t with
      | .context (.commandCtx ci) _ => some (ci.cmdEnv?.getD ci.env)
      | _ => none
  let lastCtx? : Option ContextInfo :=
    trees.reverse.findSome? fun t =>
      match t with
      | .context (.commandCtx ci) _ =>
        some { ci with env := finalEnv?.getD (ci.cmdEnv?.getD ci.env), mctx := {} }
      | _ => none
  for tree in trees do
    let (d, t, l) ← inspectTree tree
    for item in d do
      seenDecls := seenDecls.insert item.declName.toName
    decls := decls ++ d
    tokens := tokens ++ t
    lines := lines ++ l
    let (docItems, notations, concepts, seen') ← extractDocDeclItems tree seenDecls finalEnv?
    seenDecls := seen'
    docItemsAll := docItemsAll ++ docItems
    notationsAll := notationsAll ++ notations
    conceptsAll := conceptsAll ++ concepts
  -- Fold notation instances into their target definitions when defined in the same file;
  -- emit standalone Notation blocks only when the target is imported.
  for n in notationsAll do
    let foldedIdx? :=
      match n.targetDecl? with
      | some target => docItemsAll.findIdx? (fun (di : DocDeclItem) => di.fullName? == some target)
      | none => none
    match foldedIdx? with
    | some idx =>
      let cur := docItemsAll[idx]!
      let noteStep : InteractiveStep := {
        id := s!"{cur.id}/notation:{n.span.startLine}"
        kind := "notation"
        text := renderNotationFoldText n
        leanSpans := #[n.span]
        originRelation := "direct"
        nodeIds := #[]
      }
      docItemsAll := docItemsAll.set! idx { cur with steps := cur.steps.push noteStep }
    | none =>
      docItemsAll := docItemsAll.push (renderStandaloneNotationItem n)
  -- Emit standalone Concept cards ONLY when the target declaration is NOT defined in this file;
  -- otherwise `distill_concept` is already merged into that definition as ONE English object.
  for c in conceptsAll do
    let targetDefinedLocally :=
      docItemsAll.any (fun (di : DocDeclItem) => di.fullName? == some c.spec.decl) ||
      decls.any (fun (d : InteractiveDecl) => d.declName.toName == c.spec.decl)
    if !targetDefinedLocally then
      if let some ctx := lastCtx? then
        try
          let item ← ctx.runMetaM {} (renderStandaloneConceptItem c)
          docItemsAll := docItemsAll.push item
        catch _ => pure ()
  for di in docItemsAll do
    decls := decls.push (docDeclItemToInteractive di)
  if let some src := source? then
    let occupied := (decls.map (·.span)) ++ (notationsAll.map (·.span)) ++ (conceptsAll.map (·.span))
    let comments := extractCommentItems src occupied
    for c in comments do
      decls := decls.push (docDeclItemToInteractive c)
  let sortedLines := (lines.toList.mergeSort (·.line ≤ ·.line)).toArray
  let reconciledDecls :=
    if authoredOverlays.isEmpty then decls
    else decls.map fun d => { d with steps := reconcileStepsWithOverlays d.steps authoredOverlays }
  let sortedDecls := (reconciledDecls.toList.mergeSort (·.span.startLine ≤ ·.span.startLine)).toArray
  return {
    schemaVersion := 2
    declarations := sortedDecls
    semanticTokens := tokens
    lines := sortedLines
  }

/-- Inspects all commands in a document (compatibility entry point without source comments,
preserving `schemaVersion := 1` for legacy callers). -/
def inspectTrees (trees : Array InfoTree) : IO DocumentInspection := do
  let insp ← inspectTreesWithSource trees none #[]
  return { insp with schemaVersion := 1 }

/-- Structured, versioned document inspection RPC method (`schemaVersion := 2`). -/
@[server_rpc_method]
def inspect (params : InspectParams) : RequestM (RequestTask DocumentInspection) := do
  let doc ← RequestM.readDoc
  let source := doc.meta.text.source
  RequestM.mapTaskCostly doc.cmdSnaps.waitAll fun (snaps, _) =>
    inspectTreesWithSource (snaps.toArray.map (·.infoTree)) (some source) params.authoredOverlays

/-! ## On-demand Proof Context Inspection (`Distill.goalAt`) -/

structure GoalAtParams where
  /-- 0-based line number. -/
  line : Nat
  /-- 0-based character column. -/
  character : Nat
  deriving FromJson, ToJson, Repr

structure GoalAtResult where
  found : Bool
  line : Nat
  character : Nat
  tactic? : Option String := none
  goalsBefore : Array GoalContext := #[]
  goalsAfter : Array GoalContext := #[]
  deriving Inhabited, Repr, FromJson, ToJson

/-- Renders an array of `MVarId`s in a given `ContextInfo` + `MetavarContext` into structured
Lean + English `GoalContext`s. -/
private def renderGoalsAt (ci : ContextInfo) (mctx : MetavarContext) (goals : List MVarId) :
    IO (Array GoalContext) := do
  let ci := { ci with mctx }
  let mut out : Array GoalContext := #[]
  for g in goals do
    if let some mdecl := mctx.findDecl? g then
      try
        let gc ← ci.runMetaM mdecl.lctx do
          let decls := mdecl.lctx.decls.toList.filterMap id |>.toArray
          renderGoalContextInLCtx decls mdecl.type mdecl.userName
        out := out.push gc
      catch _ => pure ()
  return out

/-- Finds the innermost tactic goal state at 0-based `(line, character)` across `trees` (handling
nested proof blocks, multiple goals, and before/after contexts). -/
def goalAtTrees (trees : Array InfoTree) (line character : Nat) : IO GoalAtResult := do
  let targetPos : Position := { line := line + 1, column := character }
  -- Collect all tactic info nodes whose span covers `(line, character)`, or on the same line.
  let mut exactMatches : Array (Nat × ContextInfo × TacticInfo) := #[]
  let mut lineMatches : Array (Nat × ContextInfo × TacticInfo) := #[]
  for tree in trees do
    let some rootCtx := commandContext? tree | continue
    let fm := rootCtx.fileMap
    let nodes := tree.collectNodesBottomUp fun ci info _ acc =>
      match info with
      | .ofTacticInfo ti =>
        match ti.stx.getPos? (canonicalOnly := true), ti.stx.getTailPos? (canonicalOnly := true) with
        | some s, some e =>
          let sp := fm.toPosition s
          let ep := fm.toPosition e
          let spanLen := e.byteIdx - s.byteIdx
          if (sp.line < targetPos.line || (sp.line == targetPos.line && sp.column ≤ targetPos.column)) &&
             (targetPos.line < ep.line || (targetPos.line == ep.line && targetPos.column ≤ ep.column + 1)) then
            (true, spanLen, ci, ti) :: acc
          else if sp.line == targetPos.line then
            (false, spanLen, ci, ti) :: acc
          else acc
        | _, _ => acc
      | _ => acc
    for (isExact, spanLen, ci, ti) in nodes do
      if isExact then exactMatches := exactMatches.push (spanLen, ci, ti)
      else lineMatches := lineMatches.push (spanLen, ci, ti)
  let candidates := if !exactMatches.isEmpty then exactMatches else lineMatches
  -- Pick the innermost (smallest span) tactic node.
  let sorted := (candidates.toList.mergeSort (·.1 ≤ ·.1)).toArray
  let some (_, ci, ti) := sorted[0]? |
    return { found := false, line, character }
  let goalsBefore ← renderGoalsAt ci ti.mctxBefore ti.goalsBefore
  let goalsAfter ← renderGoalsAt ci ti.mctxAfter ti.goalsAfter
  let tactic? := some (syntaxFirstLine ti.stx)
  return { found := true, line, character, tactic?, goalsBefore, goalsAfter }

/-- On-demand RPC method for Lean + English InfoView context at the cursor or selected step. -/
@[server_rpc_method]
def goalAt (params : GoalAtParams) : RequestM (RequestTask GoalAtResult) := do
  let doc ← RequestM.readDoc
  RequestM.mapTaskCostly doc.cmdSnaps.waitAll fun (snaps, _) =>
    goalAtTrees (snaps.toArray.map (·.infoTree)) params.line params.character

/-! ## On-demand Atom Hover Resolution (`Distill.resolveAtom`) -/

structure ResolveAtomParams where
  kind : AtomKind
  leanName : String
  title : String
  deriving FromJson, ToJson, Repr

/-- Resolves full hover metadata (English definition/theorem statement, Lean type signature,
defining module, source line, docstring) for a Lean constant or atom on demand. -/
def resolveAtomInTrees (trees : Array InfoTree) (params : ResolveAtomParams) : IO AtomInfo := do
  -- Use the latest command's environment so user-defined declarations in the same file are visible.
  let ctx? := trees.reverse.findSome? (commandContext? ·)
  let some ctx := ctx? |
    return { kind := params.kind, title := params.title, leanName? := some params.leanName }
  let declName := params.leanName.toName
  try
    ctx.runMetaM {} do
      let base ← constAtomInfo params.kind params.title declName
      let summary? ← match params.kind with
        | .definition =>
          match findConceptSpec? (← getEnv) declName with
          | some spec =>
            if !spec.definition.isEmpty then pure (some spec.definition)
            else pure base.doc?
          | none =>
            match ← (Render.renderer.phrase? Concept (mkConst declName)).run {} |>.run' {} with
            | some c => pure (some c.definition.toMarkup)
            | none => pure base.doc?
        | .theorem =>
          match ← (renderTheoremStatement declName #[]).run { interactive := false } |>.run' {} with
          | some stmt => pure (some stmt.toMarkup)
          | none => pure base.doc?
        | _ => pure base.doc?
      return { base with summary? := summary? <|> base.summary? }
  catch _ =>
    return { kind := params.kind, title := params.title, leanName? := some params.leanName }

/-- On-demand RPC method for resolving full atom hover metadata (definitions, theorems, tactics). -/
@[server_rpc_method]
def resolveAtom (params : ResolveAtomParams) : RequestM (RequestTask AtomInfo) := do
  let doc ← RequestM.readDoc
  RequestM.mapTaskCostly doc.cmdSnaps.waitAll fun (snaps, _) =>
    resolveAtomInTrees (snaps.toArray.map (·.infoTree)) params

/-! ## On-demand Proof Step Expansion (`Distill.expandStep`) -/

structure ExpandStepParams where
  decl : String
  stepId : String
  authoredOverlays : Array AuthoredOverlay := #[]
  deriving Inhabited, Repr, ToJson

instance : FromJson ExpandStepParams where
  fromJson? j := do
    let decl ← j.getObjValAs? String "decl"
    let stepId ← j.getObjValAs? String "stepId"
    let authoredOverlays := (j.getObjValAs? (Array AuthoredOverlay) "authoredOverlays").toOption.getD #[]
    pure { decl, stepId, authoredOverlays }

/-- Resolves a step's `expansion?` detail sub-steps (or the collapsed Lean-generated natural-prose
steps behind an `AuthoredOverlay`) on demand by declaration name and persistent `stepId`. -/
def expandStepInTrees (trees : Array InfoTree) (params : ExpandStepParams) :
    IO (Array InteractiveStep) := do
  let matchingOverlay? := params.authoredOverlays.find? (·.nodeId == params.stepId)
  for tree in trees do
    let some ctx := commandContext? tree | continue
    let proofs ← informalizeTree tree (config := { verify := true, interactive := true })
    for p in proofs do
      if toString p.ir.decl == params.decl then
        let lineAtoms ← try extractInfoTreeSpanAtoms tree catch _ => pure #[]
        if let some ov := matchingOverlay? then
          try
            let generated ← ctx.runMetaM {} (p.ir.withContext (renderInteractiveTree p.ir p.presented))
            let enriched := generated.map (enrichStepSpanAtoms lineAtoms)
            if let some run := findOverlayRun enriched ov then
              if run.size >= 2 then
                return run
              else if let some single := run[0]? then
                if single.hasExpansion then
                  let expanded? ← ctx.runMetaM {} (p.ir.withContext (renderStepExpansion p.ir p.presented single.id))
                  if let some steps := expanded? then
                    return steps.map (enrichStepSpanAtoms lineAtoms)
                return #[]
          catch _ => pure ()
        try
          let expanded? ← ctx.runMetaM {} (p.ir.withContext (renderStepExpansion p.ir p.presented params.stepId))
          if let some steps := expanded? then
            return steps.map (enrichStepSpanAtoms lineAtoms)
        catch _ => pure ()
  return #[]

/-- On-demand RPC method for expanding hidden proof step details (`ProofStep.expansion?`). -/
@[server_rpc_method]
def expandStep (params : ExpandStepParams) : RequestM (RequestTask (Array InteractiveStep)) := do
  let doc ← RequestM.readDoc
  RequestM.mapTaskCostly doc.cmdSnaps.waitAll fun (snaps, _) =>
    expandStepInTrees (snaps.toArray.map (·.infoTree)) params


/-! ## Bidirectional English Authoring RPCs (`applyEnglishStep`, `suggestEnglishSteps`, `composeEnglishDecl`) -/

open Distill.Bidirectional Distill.English

structure ApplyEnglishStepParams where
  english : String
  line : Nat
  endLine? : Option Nat := none
  character : Nat := 0
  /-- `"insert" | "replace" | "delete"` -/
  mode : String := "insert"
  selectedCandidateId? : Option String := none
  nodeId : Nat := 0
  /-- Optional string node identifier for correspondence & provenance tracking (wire key: `"stepNodeId"`). -/
  nodeId? : Option String := none
  /-- Optional authored document revision number for provenance tracking. -/
  documentRevision? : Option Nat := none
  /-- Retained for wire compatibility; native `Distill.English` tactics elaborate directly against Lean. -/
  allowHoles : Bool := false
  deriving Repr

instance : FromJson ApplyEnglishStepParams where
  fromJson? j := do
    let english ← j.getObjValAs? String "english"
    let line ← j.getObjValAs? Nat "line"
    let endLine? := (j.getObjValAs? Nat "endLine").toOption
    let character := (j.getObjValAs? Nat "character").toOption.getD 0
    let mode := (j.getObjValAs? String "mode").toOption.getD "insert"
    let selectedCandidateId? := (j.getObjValAs? String "selectedCandidateId").toOption
    let nodeId := (j.getObjValAs? Nat "nodeId").toOption.getD 0
    let stepNodeId? := (j.getObjValAs? String "stepNodeId").toOption
    let documentRevision? := (j.getObjValAs? Nat "documentRevision").toOption
    let allowHoles := (j.getObjValAs? Bool "allowHoles").toOption.getD false
    return {
      english, line, endLine?, character, mode,
      selectedCandidateId?, nodeId, nodeId? := stepNodeId?,
      documentRevision?, allowHoles
    }

instance : ToJson ApplyEnglishStepParams where
  toJson p :=
    let base : List (String × Json) := [
      ("english", toJson p.english),
      ("line", toJson p.line),
      ("character", toJson p.character),
      ("mode", toJson p.mode),
      ("nodeId", toJson p.nodeId),
      ("allowHoles", toJson p.allowHoles)
    ]
    let opt :=
      (match p.endLine? with | some v => [("endLine", toJson v)] | none => []) ++
      (match p.selectedCandidateId? with | some v => [("selectedCandidateId", toJson v)] | none => []) ++
      (match p.nodeId? with | some v => [("stepNodeId", toJson v)] | none => []) ++
      (match p.documentRevision? with | some v => [("documentRevision", toJson v)] | none => [])
    Json.mkObj (base ++ opt)

structure ApplyEnglishStepResult where
  intent : MathIntent
  leanSnippet? : Option String := none
  updatedLean? : Option String := none
  conflicts : Array Conflict := #[]
  /-- Detailed formal steps explaining what Distill unfolded/derived (for `+ Details` expansion). -/
  detailSteps : Array String := #[]
  /-- True when Distill rejected the step or needs user attention. -/
  needsPermission : Bool := false
  permissionPrompt? : Option String := none
  /-- Original raw Lean diagnostic when elaboration fails (paired with plain-English `permissionPrompt?`). -/
  rawError? : Option String := none
  /-- Correspondence & provenance record linking authored English span to Lean lines. -/
  provenance? : Option ProvenanceRecord := none
  /-- Explicit ambiguity description when phrasing has multiple competing referents. -/
  ambiguity? : Option String := none
  deriving Inhabited, Repr, FromJson, ToJson

private def sourceLineIsSorry (source : String) (line : Nat) : Bool :=
  let lines := (source.splitOn "\n").toArray
  match lines[line]? with
  | some l => (detectSorryLine l).isSome
  | none => false

/-- If `character` falls in the leading whitespace of `line`, advance it to the first non-whitespace
column on that line so tactic resolution lands on the innermost tactic on `line`. -/
private def effectiveLineColumn (source : String) (line character : Nat) : Nat :=
  let lines := (source.splitOn "\n").toArray
  match lines[line]? with
  | none => character
  | some l =>
    let indent := (l.toList.takeWhile (fun c => c == ' ' || c == '\t')).length
    let trimmed := (l.drop indent).toString
    let prefixShift :=
      if trimmed.startsWith "· " then 2
      else if trimmed.startsWith "·" then 1
      else if trimmed.startsWith ". " then 2
      else if trimmed.startsWith "|" then
        match trimmed.splitOn "=>" with
        | lhs :: rhs :: _ =>
          let rhsLead := (rhs.toList.takeWhile (fun c => c == ' ' || c == '\t')).length
          lhs.length + 2 + rhsLead
        | _ => 0
      else 0
    let firstCodeCol := indent + prefixShift
    if character < firstCodeCol then firstCodeCol else character

/-- Fast lightweight goal extraction for `SuggestEnglishResult.goal?`. -/
private def renderActiveGoalLite (ci : ContextInfo) (mctx : MetavarContext) (goals : List MVarId) :
    IO (Option GoalContext) := do
  let some g := goals.head? | return none
  let some mdecl := mctx.findDecl? g | return none
  let ci := { ci with mctx }
  try
    let gc ← ci.runMetaM mdecl.lctx do
      let mut hyps : Array HypContext := #[]
      for ldecl? in mdecl.lctx.decls do
        if let some ldecl := ldecl? then
          if !ldecl.isImplementationDetail then
            let tyFmt ← Meta.ppExpr ldecl.type
            let isProp ← try Meta.isProp ldecl.type catch _ => pure false
            let nm := toString ldecl.userName.eraseMacroScopes
            let tyStr := tyFmt.pretty
            hyps := hyps.push { name := nm, leanType := tyStr, english := .plain tyStr, isProp }
      let tgtFmt ← Meta.ppExpr mdecl.type
      let tgtStr := tgtFmt.pretty
      return {
        tag := toString mdecl.userName.eraseMacroScopes
        hypotheses := hyps
        targetLean := tgtStr
        targetEnglish := .plain tgtStr
        englishSummary := .plain tgtStr
      }
    return some gc
  catch _ => return none

/-- Locates the live Lean `(ContextInfo, MetavarContext, List MVarId)` at 0-based `(line, character)`. -/
private def liveGoalAtTrees (trees : Array InfoTree) (line character : Nat)
    (preferBefore : Bool) : IO (Option (ContextInfo × MetavarContext × List MVarId)) := do
  let targetPos : Position := { line := line + 1, column := character }
  let mut bestExact? : Option (Nat × ContextInfo × TacticInfo) := none
  let mut bestLine? : Option (Nat × ContextInfo × TacticInfo) := none
  for tree in trees do
    let some rootCtx := commandContext? tree | continue
    let fm := rootCtx.fileMap
    let nodes := tree.collectNodesBottomUp fun ci info _ acc =>
      match info with
      | .ofTacticInfo ti =>
        match ti.stx.getPos? (canonicalOnly := true), ti.stx.getTailPos? (canonicalOnly := true) with
        | some s, some e =>
          let sp := fm.toPosition s
          let ep := fm.toPosition e
          let spanLen := e.byteIdx - s.byteIdx
          if (sp.line < targetPos.line || (sp.line == targetPos.line && sp.column ≤ targetPos.column)) &&
             (targetPos.line < ep.line || (targetPos.line == ep.line && targetPos.column ≤ ep.column + 1)) then
            (true, spanLen, ci, ti) :: acc
          else if sp.line == targetPos.line then
            (false, spanLen, ci, ti) :: acc
          else acc
        | _, _ => acc
      | _ => acc
    for (isExact, spanLen, ci, ti) in nodes do
      if isExact then
        match bestExact? with
        | none => bestExact? := some (spanLen, ci, ti)
        | some (curLen, _, _) => if spanLen < curLen then bestExact? := some (spanLen, ci, ti)
      else
        match bestLine? with
        | none => bestLine? := some (spanLen, ci, ti)
        | some (curLen, _, _) => if spanLen < curLen then bestLine? := some (spanLen, ci, ti)
  let some (_, ci, ti) := bestExact? <|> bestLine? | return none
  if preferBefore then
    if !ti.goalsBefore.isEmpty then
      return some (ci, ti.mctxBefore, ti.goalsBefore)
    else if !ti.goalsAfter.isEmpty then
      return some (ci, ti.mctxAfter, ti.goalsAfter)
    else
      return none
  else
    if !ti.goalsAfter.isEmpty then
      return some (ci, ti.mctxAfter, ti.goalsAfter)
    else if !ti.goalsBefore.isEmpty then
      return some (ci, ti.mctxBefore, ti.goalsBefore)
    else
      return none

/-- Finds the 0-based `[startLine, endLine]` span of a command's `InfoTree`. -/
private def commandTreeLineSpan? (tree : InfoTree) : Option (Nat × Nat) :=
  match commandContext? tree with
  | none => none
  | some ctx =>
    let fm := ctx.fileMap
    let spans := tree.collectNodesBottomUp fun _ info _ acc =>
      match info with
      | .ofCommandInfo ci =>
        match ci.stx.getPos? (canonicalOnly := true), ci.stx.getTailPos? (canonicalOnly := true) with
        | some s, some e => ((fm.toPosition s).line - 1, (fm.toPosition e).line - 1) :: acc
        | _, _ => acc
      | .ofTacticInfo ti =>
        match ti.stx.getPos? (canonicalOnly := true), ti.stx.getTailPos? (canonicalOnly := true) with
        | some s, some e => ((fm.toPosition s).line - 1, (fm.toPosition e).line - 1) :: acc
        | _, _ => acc
      | _ => acc
    match spans with
    | [] => none
    | (s0, e0) :: rest =>
      some (rest.foldl (fun (mn, mx) (s, e) => (min mn s, max mx e)) (s0, e0))

/-- Extracts the declaration name from a Lean `theorem`/`lemma`/`def` header line, if any. -/
private def extractDeclNameFromCmd (cmdSrc : String) : Option String :=
  let lines := cmdSrc.splitOn "\n"
  lines.findSome? fun l =>
    let t := l.trimAsciiStart.toString
    let rest? :=
      if t.startsWith "theorem " then some (t.drop 8).toString
      else if t.startsWith "lemma " then some (t.drop 6).toString
      else if t.startsWith "private theorem " then some (t.drop 16).toString
      else if t.startsWith "private lemma " then some (t.drop 14).toString
      else none
    rest?.bind fun r =>
      let tok := (r.trimAsciiStart.toString.splitOn " ").head?.getD ""
      if tok.isEmpty then none else some tok

/-- Renames a colliding declaration name in a dry-run snippet so re-elaborating against an
environment that already contains the old declaration does not fail with `already been declared`. -/
private def renameDeclForDryRun (cmdSrc : String) (oldName : String) : String :=
  let parts := cmdSrc.splitOn oldName
  match parts with
  | pre :: post :: rest => pre ++ "_distill_dryrun_chk" ++ oldName.intercalate (post :: rest)
  | _ => cmdSrc

/-- Runs Lean's kernel/elaborator on the single edited declaration in `updated` to catch
downstream breakage when replacing an existing step. -/
private def dryRunCheckEditedDecl (trees : Array InfoTree) (source updated : String)
    (targetLine : Nat) : IO (Option String) := do
  let mut matchIdx? : Option (Nat × Nat × Nat) := none
  for idx in [0:trees.size] do
    if let some (sL, eL) := commandTreeLineSpan? trees[idx]! then
      if sL ≤ targetLine && targetLine ≤ eL then
        matchIdx? := some (idx, sL, eL)
  let some (treeIdx, cmdStartLine, cmdEndLine) := matchIdx? | return none
  let some cmdCtx := commandContext? trees[treeIdx]! | return none
  let preEnv : Environment :=
    if treeIdx > 0 then
      match trees[treeIdx - 1]! with
      | .context (.commandCtx ci) _ => ci.cmdEnv?.getD ci.env
      | _ => cmdCtx.env
    else
      cmdCtx.env
  let oldLines := (source.splitOn "\n").toArray
  let newLines := (updated.splitOn "\n").toArray
  let delta : Int := (newLines.size : Int) - (oldLines.size : Int)
  let newEndLine : Nat := Int.toNat (max (cmdStartLine : Int) ((cmdEndLine : Int) + delta))
  let editedSlice := newLines.extract cmdStartLine (min newLines.size (newEndLine + 1))
  let mut editedCmd := "\n".intercalate editedSlice.toList
  let origSlice := oldLines.extract cmdStartLine (min oldLines.size (cmdEndLine + 1))
  let mut origCmd := "\n".intercalate origSlice.toList
  if let some dName := extractDeclNameFromCmd editedCmd then
    let fullName := cmdCtx.currNamespace ++ dName.toName
    if preEnv.contains dName.toName || preEnv.contains fullName then
      editedCmd := renameDeclForDryRun editedCmd dName
      origCmd := renameDeclForDryRun origCmd dName
  let runSnippet (snippet : String) : IO (List String) := do
    let inputCtx := Parser.mkInputContext snippet "<dryrun>"
    let opts := Elab.async.set {} false
    let baseState := Command.mkState preEnv {} opts
    let scope0 := baseState.scopes.head!
    let cmdState := { baseState with
      scopes := { scope0 with currNamespace := cmdCtx.currNamespace, openDecls := cmdCtx.openDecls } :: baseState.scopes.tail!
    }
    let s ← IO.processCommands inputCtx {} cmdState
    let errs := s.commandState.messages.toList.filter (fun m => m.severity == MessageSeverity.error)
    errs.mapM (fun m => m.toString)
  let editedErrs ← runSnippet editedCmd
  if editedErrs.isEmpty then
    return none
  let origErrs ← runSnippet origCmd
  if !origErrs.isEmpty then
    return none
  let firstErr := editedErrs.head!.trimAscii.toString
  let cleanErr :=
    match firstErr.splitOn "error:" with
    | _ :: rest :: more => ("error:".intercalate (rest :: more)).trimAscii.toString
    | _ => firstErr
  return some cleanErr

/-- Checks whether the declaration covering `targetLine` in `trees` has 0 remaining `sorry` lines. -/
private def declCoveringLineIsComplete (trees : Array InfoTree) (source : String)
    (targetLine : Nat) : Bool := Id.run do
  let lines := (source.splitOn "\n").toArray
  let mut span? : Option (Nat × Nat) := none
  for tree in trees do
    if let some (sL, eL) := commandTreeLineSpan? tree then
      if sL ≤ targetLine && targetLine ≤ eL then
        match span? with
        | none => span? := some (sL, eL)
        | some (os, oe) =>
          if eL - sL >= oe - os then span? := some (sL, eL)
  match span? with
  | none => false
  | some (sL, eL) =>
    let slice := lines.extract sL (min lines.size (eL + 1))
    let hasBy := slice.any (fun l => (l.splitOn ":= by").length > 1 || l.trimAscii.toString.endsWith "by")
    let hasSorry := slice.any (fun l => (detectSorryLine l).isSome)
    hasBy && !hasSorry

/-- Parses and elaborates a verbatim `Distill.English` tactic directly against the real live
Lean `MVarId` goal, returning the number of remaining open subgoals on success or a
`PlainEnglishError` on failure. -/
private def elaborateEnglishTacticOnGoal (ci : ContextInfo) (mctx : MetavarContext)
    (mainGoal : MVarId) (tacticText : String) : IO (Except PlainEnglishError Nat) := do
  match Lean.Parser.runParserCategory ci.env `tactic tacticText "<english>" with
  | .error parseErr =>
    return .error (translateLeanError parseErr)
  | .ok stx =>
    let ciGoal := { ci with mctx }
    let lctx := (mctx.findDecl? mainGoal).map (·.lctx) |>.getD {}
    try
      let outcome ← ciGoal.runMetaM lctx do
        try
          let remainingGoals ←
            Term.TermElabM.run' (Tactic.run mainGoal (Tactic.evalTactic stx))
          let log ← Core.getMessageLog
          let errMsgs ← (log.toList.filter (·.severity == .error)).mapM (·.toString)
          if let some firstErr := errMsgs.head? then
            return Except.error (translateLeanError firstErr)
          return Except.ok remainingGoals.length
        catch e =>
          let pe ← translateException e
          return Except.error pe
      return outcome
    catch e =>
      return .error (translateLeanError (toString e))

/-- Normalizes a user-typed English proof step (handling MathLive `$...$` delimiters and an
optional trailing sentence period) while preserving controlled English tactic syntax verbatim. -/
private def prepareEnglishTacticText (raw : String) : String :=
  let norm := (normalizeEnglishStepMath raw).trimAscii.toString
  if norm.endsWith "." && !norm.endsWith ".." then
    (norm.dropEnd 1).toString.trimAscii.toString
  else
    norm

/-- Elaborates a verbatim `Distill.English` proof step directly against the live Lean `MVarId`
goal at `(line, character)` and splices it into the `.lean` source. -/
def applyEnglishStepInTrees (trees : Array InfoTree) (source : String)
    (params : ApplyEnglishStepParams) : IO ApplyEnglishStepResult := do
  let effCol := effectiveLineColumn source params.line params.character
  let preferBefore := params.mode == "replace" || sourceLineIsSorry source params.line
  let provNodeId := params.nodeId?.getD s!"node:{params.nodeId}"
  let provRev := params.documentRevision?.getD 0
  let mkProv (kind status : String) (verified : Bool) (endL : Nat) : ProvenanceRecord := {
    nodeId := provNodeId
    documentRevision := provRev
    authoredSpanStart := 0
    authoredSpanEnd := params.english.length
    parsedKind := kind
    leanStartLine := params.line
    leanEndLine := endL
    verified := verified
    status := status
  }
  if params.mode == "delete" then
    let updated := spliceLeanStep source params.line (params.endLine?.getD params.line) "" "delete"
    let intent : MathIntent := {
      nodeId := { id := params.nodeId }
      surface := params.english
      elaboration := .elaborated ""
      status := { origin := .userAuthored, interpretation := .confirmed, verification := .unverified, correspondence := .verified }
    }
    return { intent, leanSnippet? := some "", updatedLean? := some updated, conflicts := #[] }
  -- Post-closure safety: reject trailing assertions when the covering proof already has 0 open `sorry` goals.
  if params.mode == "insert" && !sourceLineIsSorry source params.line &&
     declCoveringLineIsComplete trees source params.line then
    let prompt := s!"Proof is already complete (no remaining open goals); extra trailing assertion cannot be applied to an already-closed proof: {params.english}"
    let rejIntent : MathIntent := {
      nodeId := { id := params.nodeId }
      surface := params.english
      candidates := #[]
      elaboration := .rejected #[prompt]
      status := { origin := .userAuthored, interpretation := .unconfirmed, verification := .error, correspondence := .disputed }
    }
    let conflict : Conflict := {
      kind := .verification
      nodeId? := some rejIntent.nodeId
      message := prompt
      resolutions := #[]
    }
    return {
      intent := rejIntent
      conflicts := #[conflict]
      needsPermission := true
      permissionPrompt? := some prompt
      rawError? := some prompt
      provenance? := some (mkProv "post_closure" "rejected" false params.line)
    }
  let tacticText := prepareEnglishTacticText params.english
  if tacticText.isEmpty then
    let prompt := "Please enter an English proof step."
    let rejIntent : MathIntent := {
      nodeId := { id := params.nodeId }
      surface := params.english
      elaboration := .rejected #[prompt]
      status := { origin := .userAuthored, interpretation := .unconfirmed, verification := .error, correspondence := .disputed }
    }
    return {
      intent := rejIntent
      conflicts := #[{ kind := .verification, nodeId? := some rejIntent.nodeId, message := prompt }]
      needsPermission := true
      permissionPrompt? := some prompt
      rawError? := some prompt
      provenance? := some (mkProv "empty_step" "rejected" false params.line)
    }
  let some (ci, mctx, goals) ← liveGoalAtTrees trees params.line effCol preferBefore | do
    let prompt := "No open Lean proof goal was found at this cursor position."
    let rejIntent : MathIntent := {
      nodeId := { id := params.nodeId }
      surface := params.english
      elaboration := .rejected #[prompt]
      status := { origin := .userAuthored, interpretation := .unconfirmed, verification := .error, correspondence := .disputed }
    }
    return {
      intent := rejIntent
      conflicts := #[{ kind := .verification, nodeId? := some rejIntent.nodeId, message := prompt }]
      needsPermission := true
      permissionPrompt? := some prompt
      rawError? := some prompt
      provenance? := some (mkProv "no_goal" "rejected" false params.line)
    }
  let some mainGoal := goals.head? | do
    let prompt := "No open Lean proof goal remains at this cursor position."
    let rejIntent : MathIntent := {
      nodeId := { id := params.nodeId }
      surface := params.english
      elaboration := .rejected #[prompt]
      status := { origin := .userAuthored, interpretation := .unconfirmed, verification := .error, correspondence := .disputed }
    }
    return {
      intent := rejIntent
      conflicts := #[{ kind := .verification, nodeId? := some rejIntent.nodeId, message := prompt }]
      needsPermission := true
      permissionPrompt? := some prompt
      rawError? := some prompt
      provenance? := some (mkProv "no_goal" "rejected" false params.line)
    }
  match ← elaborateEnglishTacticOnGoal ci mctx mainGoal tacticText with
  | .error pe =>
    let rejIntent : MathIntent := {
      nodeId := { id := params.nodeId }
      surface := params.english
      elaboration := .rejected #[pe.plain]
      status := { origin := .userAuthored, interpretation := .unconfirmed, verification := .error, correspondence := .disputed }
    }
    let conflict : Conflict := {
      kind := .verification
      nodeId? := some rejIntent.nodeId
      message := pe.plain
      resolutions := #[]
    }
    return {
      intent := rejIntent
      conflicts := #[conflict]
      needsPermission := true
      permissionPrompt? := some pe.plain
      rawError? := some pe.raw
      provenance? := some (mkProv pe.category "rejected" false params.line)
    }
  | .ok remainingCount =>
    let codeToSplice :=
      if params.mode == "insert" && sourceLineIsSorry source params.line then
        if remainingCount == 0 then
          tacticText
        else if remainingCount == 1 then
          tacticText ++ "\nsorry"
        else
          tacticText ++ String.join (List.replicate remainingCount "\n· sorry")
      else
        tacticText
    let updated := spliceLeanStep source params.line (params.endLine?.getD params.line) codeToSplice params.mode
    if params.mode == "replace" then
      if let some errMsg ← dryRunCheckEditedDecl trees source updated params.line then
        let pe := translateLeanError errMsg
        let rejIntent : MathIntent := {
          nodeId := { id := params.nodeId }
          surface := params.english
          elaboration := .rejected #[pe.plain]
          status := { origin := .userAuthored, interpretation := .unconfirmed, verification := .error, correspondence := .disputed }
        }
        let conflict : Conflict := {
          kind := .verification
          nodeId? := some rejIntent.nodeId
          message := pe.plain
          resolutions := #[]
        }
        return {
          intent := rejIntent
          conflicts := #[conflict]
          needsPermission := true
          permissionPrompt? := some pe.plain
          rawError? := some pe.raw
          provenance? := some (mkProv pe.category "rejected" false params.line)
        }
    let authoredLines := (tacticText.splitOn "\n").length
    let endL := params.line + (if authoredLines > 0 then authoredLines - 1 else 0)
    let okIntent : MathIntent := {
      nodeId := { id := params.nodeId }
      surface := params.english
      elaboration := .elaborated tacticText
      status := { origin := .userAuthored, interpretation := .confirmed, verification := .verified, correspondence := .verified }
    }
    return {
      intent := okIntent
      leanSnippet? := some tacticText
      updatedLean? := some updated
      conflicts := #[]
      needsPermission := false
      provenance? := some (mkProv "english_tactic" "elaborated" true endL)
    }

/-- RPC method for the English proof typewriter: elaborates a verbatim `Distill.English` tactic
against the live Lean goal and returns a localized source-preserving Lean patch. -/
@[server_rpc_method]
def applyEnglishStep (params : ApplyEnglishStepParams) :
    RequestM (RequestTask ApplyEnglishStepResult) := do
  let doc ← RequestM.readDoc
  let source := doc.meta.text.source
  RequestM.mapTaskCostly doc.cmdSnaps.waitAll fun (snaps, _) =>
    applyEnglishStepInTrees (snaps.toArray.map (·.infoTree)) source params

structure SuggestEnglishParams where
  line : Nat
  character : Nat := 0
  prefixFilter : String := ""
  deriving FromJson, ToJson, Repr

structure SuggestEnglishResult where
  goal? : Option GoalContext := none
  suggestions : Array EnglishSuggestion := #[]
  deriving Inhabited, Repr, FromJson, ToJson

/-- Generates context-aware `Distill.English` suggestions directly from the live Lean `MVarId`
target and local context. -/
private def suggestEnglishFromLiveGoal (ci : ContextInfo) (mctx : MetavarContext)
    (mainGoal : MVarId) (prefixFilter : String) : IO (Array EnglishSuggestion) := do
  let some mdecl := mctx.findDecl? mainGoal | return #[]
  let ciGoal := { ci with mctx }
  try
    let rawSuggestions ← ciGoal.runMetaM mdecl.lctx do
      let mut out : Array EnglishSuggestion := #[]
      let pushSug (id label english category detail : String) (arr : Array EnglishSuggestion) :=
        if arr.any (·.english == english) then arr
        else arr.push { id, label, english, leanPreview := english, category, detail }
      let target ← instantiateMVars mdecl.type
      let targetStr := (← Meta.ppExpr target).pretty 1000 |>.replace "\n" " "
      let targetWhnf ← Meta.whnf target
      -- 1. Subset / membership universal: `A ⊆ B` or `∀ x, x ∈ S → ...`
      if target.isAppOfArity ``HasSubset.Subset 4 || target.isAppOfArity ``Distill.Set.Subset 3 then
        let lhs := if target.isAppOfArity ``HasSubset.Subset 4 then target.getArg! 2 else target.getArg! 1
        let lhsStr := (← Meta.ppExpr lhs).pretty 1000 |>.replace "\n" " "
        out := pushSug "let_mem" s!"Let x ∈ {lhsStr} as hx" s!"Let x ∈ {lhsStr} as hx"
          "intro" "Introduce an arbitrary element of the left-hand set" out
      else if let .forallE n dom body _ := targetWhnf then
        let domIsProp ← try Meta.isProp dom catch _ => pure false
        if domIsProp then
          let domStr := (← Meta.ppExpr dom).pretty 1000 |>.replace "\n" " "
          out := pushSug "assume" s!"Assume h : {domStr}" s!"Assume h : {domStr}"
            "intro" "Assume the antecedent hypothesis" out
        else
          let varName := if n.isAnonymous || n.hasMacroScopes then "x" else toString n.eraseMacroScopes
          out := pushSug "let_var" s!"Let {varName}" s!"Let {varName}"
            "intro" "Introduce an arbitrary element" out
          let _ := body
      -- 2. Set equality / equality
      if let some (ty, lhs, rhs) := targetWhnf.eq? then
        let tyWhnf ← Meta.whnf ty
        if tyWhnf.isAppOf ``Distill.Set then
          out := pushSug "ext" "By extensionality" "By extensionality"
            "split" "Prove two sets equal by showing mutual inclusion" out
          out := pushSug "ext_elem" "By extensionality x" "By extensionality x"
            "split" "Prove two sets equal element-by-element" out
          out := pushSug "both_incl" "We show both inclusions" "We show both inclusions"
            "split" "Split set equality into two subset proofs" out
        if ← try Meta.isDefEq lhs rhs catch _ => pure false then
          out := pushSug "refl" "By reflexivity" "By reflexivity"
            "close" "Close an equality where both sides are identical" out
      -- 3. Logical connectives in target
      if targetWhnf.isAppOfArity ``Iff 2 then
        out := pushSug "iff" "We prove both directions" "We prove both directions"
          "split" "Prove the forward and reverse implications separately" out
      if targetWhnf.isAppOfArity ``And 2 then
        out := pushSug "and" "We split the conjunction" "We split the conjunction"
          "split" "Prove each conjunct separately" out
      if targetWhnf.isAppOfArity ``Or 2 then
        out := pushSug "or_left" "We prove the left side" "We prove the left side"
          "split" "Prove the left disjunct" out
        out := pushSug "or_right" "We prove the right side" "We prove the right side"
          "split" "Prove the right disjunct" out
      if targetWhnf.isAppOfArity ``Exists 2 then
        out := pushSug "witness" "Witness x" "Witness x"
          "witness" "Provide an explicit witness for the existential goal" out
      -- 4. Local context hypotheses (cases, obtain, assumption)
      for ldecl? in mdecl.lctx.decls do
        if let some ldecl := ldecl? then
          if !ldecl.isImplementationDetail then
            let hName := toString ldecl.userName.eraseMacroScopes
            if !hName.isEmpty then
              let hWhnf ← Meta.whnf ldecl.type
              if hWhnf.isAppOfArity ``Or 2 then
                out := pushSug s!"cases_{hName}" s!"By cases on {hName}" s!"By cases on {hName}"
                  "cases" s!"Split into cases on disjunction {hName}" out
              if hWhnf.isAppOfArity ``Exists 2 then
                out := pushSug s!"obtain_{hName}" s!"Obtain x with hx from {hName}" s!"Obtain x with hx from {hName}"
                  "obtain" s!"Extract a witness from existential hypothesis {hName}" out
              if ← try Meta.isDefEq ldecl.type target catch _ => pure false then
                out := pushSug "assumption" "By assumption" "By assumption"
                  "close" s!"Close the goal directly using {hName}" out
      -- 5. General conclusion / contradiction steps
      let isPropTgt ← try Meta.isProp target catch _ => pure false
      if isPropTgt then
        out := pushSug "therefore" s!"Therefore {targetStr}" s!"Therefore {targetStr}"
          "conclude" "Conclude the current goal from the assumptions" out
      return out
    let filt := prefixFilter.trimAscii.toString.toLower
    if filt.isEmpty then
      return rawSuggestions
    else
      return rawSuggestions.filter fun s =>
        (s.english.toLower.splitOn filt).length > 1 || (s.label.toLower.splitOn filt).length > 1
  catch _ =>
    return #[]

/-- Computes context-aware `Distill.English` suggestions for the live goal at `(line, character)`. -/
def suggestEnglishInTrees (trees : Array InfoTree) (source : String) (params : SuggestEnglishParams) :
    IO SuggestEnglishResult := do
  let effCol := effectiveLineColumn source params.line params.character
  let preferBefore := sourceLineIsSorry source params.line
  let some (ci, mctx, goals) ← liveGoalAtTrees trees params.line effCol preferBefore |
    return { goal? := none, suggestions := #[] }
  let goal? ← renderActiveGoalLite ci mctx goals
  let suggestions ← match goals.head? with
    | some mainGoal => suggestEnglishFromLiveGoal ci mctx mainGoal params.prefixFilter
    | none => pure #[]
  return { goal?, suggestions }

/-- RPC method powering context-aware autocomplete in the English proof typewriter. -/
@[server_rpc_method]
def suggestEnglishStepsRpc (params : SuggestEnglishParams) :
    RequestM (RequestTask SuggestEnglishResult) := do
  let doc ← RequestM.readDoc
  let source := doc.meta.text.source
  RequestM.mapTaskCostly doc.cmdSnaps.waitAll fun (snaps, _) =>
    suggestEnglishInTrees (snaps.toArray.map (·.infoTree)) source params

structure ComposeDeclParams where
  kind : ComposedDeclKind
  name : String
  statement : String
  extra : String := ""
  params? : Option String := none
  body? : Option String := none
  isProp? : Option Bool := none
  documentRevision? : Option Nat := none
  nodeId? : Option String := none
  deriving FromJson, ToJson, Repr

structure ComposeDeclResult where
  leanCode : String
  leanName? : Option String := none
  error? : Option String := none
  parsedFormula? : Option String := none
  nodeId? : Option String := none
  documentRevision? : Option Nat := none
  deriving Inhabited, Repr, FromJson, ToJson

/-- RPC method generating idiomatic Lean 4 code for a top-level English theorem, lemma
(always emitting `theorem`), definition, `distill_concept`, or textbook passage (`/-! ... -/`). -/
@[server_rpc_method]
def composeEnglishDecl (params : ComposeDeclParams) :
    RequestM (RequestTask ComposeDeclResult) := do
  let doc ← RequestM.readDoc
  RequestM.mapTaskCostly doc.cmdSnaps.waitAll fun (snaps, _) => do
    let env? : Option Environment :=
      ((snaps.toArray.map (·.infoTree)).reverse.findSome? (commandContext? ·)).map (·.env)
    let out := composeEnglishDeclCore params.kind params.name params.statement params.extra
      params.params? params.body? params.isProp? env?
    return {
      leanCode := out.leanCode
      leanName? := some out.leanName
      error? := out.error?
      parsedFormula? := out.parsedFormula?
      nodeId? := params.nodeId?
      documentRevision? := params.documentRevision?
    }

end Distill
