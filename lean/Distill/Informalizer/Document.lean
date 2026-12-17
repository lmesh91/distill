import Distill.Informalizer.Concept
import Distill.Informalizer.Render
import Distill.Informalizer.Invariants

/-!
# Top-Level Document Items: Definitions, Structures, Inductives, Axioms, Concepts & Comments

Extends Distill's document inspection beyond theorems/lemmas/examples so that an entire
Lean file reads like a mathematical textbook passage:

* **Definitions** (`def`, `abbrev`): rendered with their English concept/docstring and
  elaborated body (with interactive hover atoms).
* **Structures** (`structure`): rendered with parameters, docstring, and field specifications.
* **Inductive types** (`inductive`): rendered with parameters, docstring, and constructors.
* **Axioms** (`axiom`): rendered as English statements.
* **Distill Concepts** (`distill concept`, `distill citation`, `distill noun`): rendered in
  the English section showing the unified English + Lean metadata.
* **Comments** (`/-! ... -/`, `/- ... -/`, top-level `-- ...`): extracted from source text
  with exact line spans and interleaved in source order as textbook prose passages.
-/

namespace Distill.Informalizer

open Lean Meta Elab

/-- A non-proof top-level document item (definition, structure, inductive, axiom, concept, or comment)
ready to be merged into `DocumentInspection.declarations`. -/
structure DocDeclItem where
  id : String
  declName : String
  /-- `"Definition" | "Structure" | "Inductive" | "Axiom" | "Concept" | "Passage" | "Note"` -/
  role : String
  span : RpcSpan
  statement? : Option Text := none
  verification : VerificationSummary
  steps : Array InteractiveStep := #[]
  deriving Inhabited, Repr

/-- Filters out compiler-generated auxiliary constants (recursors, projection helpers, equation
lemmas, private helpers, instances, macro unexpanders). -/
private def isUserTopLevelDecl (env : Environment) (name : Name) : Bool :=
  if name.isInternal || name.isInternalDetail then false
  else
    let s := toString name
    let last := name.getString!
    let auxSuffixes := [
      "rec", "recOn", "casesOn", "noConfusion", "noConfusionType", "below", "ibelow",
      "brecOn", "binductionOn", "ctorIdx", "toCtorIdx", "ctorElim", "ctorElimType",
      "elim", "sizeOf_spec", "inj", "injEq", "mk", "unexpandMk"
    ]
    if auxSuffixes.contains last then false
    else if env.isProjectionFn name then false
    else if (declRangeExt.find? (asyncMode := .local) env name).isNone then false
    else if last.startsWith "inst" || last.startsWith "_private" || last.startsWith "match_" then false
    else if (s.splitOn "._").length > 1 || (s.splitOn ".eq_").length > 1 then false
    else match env.find? name with
      | some (.defnInfo info) =>
        -- Skip typeclass instances and non-user macro/syntax helpers
        !(info.type.isAppOf ``Lean.PrettyPrinter.Unexpander) &&
        !(info.type.isAppOf ``Distill.Informalizer.Translator) &&
        !(info.type.isAppOf ``Lean.Elab.Command.CommandElab) &&
        !(info.type.isAppOf ``Lean.Macro)
      | some (.inductInfo _) => true
      | some (.axiomInfo _) => true
      | _ => false

/-- Looks up the 0-based `RpcSpan` of a declaration `decl` in `env`. -/
private def envDeclSpan (env : Environment) (decl : Name) : RpcSpan :=
  match declRangeExt.find? (asyncMode := .local) env decl with
  | some r =>
    { startLine := r.range.pos.line - 1
      startChar := r.range.pos.column
      endLine := r.range.endPos.line - 1
      endChar := r.range.endPos.column }
  | none => { startLine := 0, startChar := 0, endLine := 0, endChar := 0 }

/-- Formats a `Syntax` node's 0-based `RpcSpan` using `fileMap`. -/
private def stxRpcSpan (fileMap : FileMap) (stx : Syntax) : RpcSpan :=
  match stx.getPos? (canonicalOnly := true), stx.getTailPos? (canonicalOnly := true) with
  | some s, some e =>
    let sp := fileMap.toPosition s
    let ep := fileMap.toPosition e
    { startLine := sp.line - 1
      startChar := sp.column
      endLine := ep.line - 1
      endChar := ep.column }
  | _, _ => { startLine := 0, startChar := 0, endLine := 0, endChar := 0 }

/-- Formats explicit/non-instance parameters as English introduction text, e.g. `"for sets $A$ and $B$"`. -/
private def renderBinderIntro (xs : Array Expr) : RenderM (Option Text) := do
  let mut parts : List Text := []
  for x in xs do
    let ldecl ← x.fvarId!.getDecl
    if ldecl.binderInfo.isInstImplicit || ldecl.binderInfo.isImplicit || ldecl.binderInfo.isStrictImplicit then
      continue
    let nm := Text.math (nameTex ldecl.userName)
    let noun ← Render.noun ldecl.type
    parts := parts ++ [s!"{noun.article} {noun.singular} " ++ nm ++ noun.qualifier]
  if parts.isEmpty then return none
  else return some ("For " ++ Text.joinAnd parts ++ ", ")

/-- Renders a `def` / `abbrev` declaration into textbook English. -/
private def renderDefItem (decl : Name) (info : DefinitionVal) (span : RpcSpan) :
    MetaM DocDeclItem := do
  let env ← getEnv
  let shortName := shortConstName decl
  let doc? ← Lean.findDocString? env decl
  let conceptSpec? := findConceptSpec? env decl
  let atomInfo ← constAtomInfo .definition shortName decl (doc?.map (·.trimAscii.toString))
  let nameAtom := Text.atom atomInfo (.code shortName)
  let bodyEnglish ← lambdaTelescope info.value fun xs body => do
    let intro? ← (renderBinderIntro xs).run { interactive := true } |>.run' {}
    let renderedBody ←
      if ← isProp body then
        let p ← (Render.prose body).run { interactive := true } |>.run' {}
        pure p.text
      else
        match ← (Render.mathText? body).run { interactive := true } |>.run' {} with
        | some t => pure t
        | none => exprCode body
    let prefix_ := intro?.getD .empty
    return prefix_ ++ nameAtom ++ " is defined as " ++ renderedBody ++ "."
  let statement : Text :=
    match conceptSpec? with
    | some spec =>
      if !spec.definition.isEmpty then
        Text.plain (spec.definition.capitalize ++ ".")
      else if let some d := doc? then
        Text.plain (d.trimAscii.toString)
      else bodyEnglish
    | none =>
      if let some d := doc? then
        Text.plain (d.trimAscii.toString)
      else bodyEnglish
  let mut steps : Array InteractiveStep := #[]
  if doc?.isSome || (conceptSpec?.any (!·.definition.isEmpty)) then
    steps := steps.push {
      id := makeDocumentId (toString decl) [.step 0]
      kind := "definition"
      text := bodyEnglish
      leanSpans := #[span]
      originRelation := "direct"
      nodeIds := #[]
    }
  let hasSorry := info.value.hasSorry || info.type.hasSorry
  return {
    id := makeDocumentId (toString decl) []
    declName := shortName
    role := "Definition"
    span
    statement? := some statement
    verification := VerificationSummary.fromCheck true (!hasSorry) hasSorry false #[]
    steps
  }

/-- Renders a `structure` declaration into textbook English with its fields. -/
private def renderStructureItem (decl : Name) (span : RpcSpan) : MetaM DocDeclItem := do
  let env ← getEnv
  let shortName := shortConstName decl
  let doc? ← Lean.findDocString? env decl
  let conceptSpec? := findConceptSpec? env decl
  let fields := getStructureFieldsFlattened env decl (includeSubobjectFields := false)
  let atomInfo ← constAtomInfo .definition shortName decl (doc?.map (·.trimAscii.toString))
  let nameAtom := Text.atom atomInfo (.code shortName)
  let header : Text :=
    if let some d := doc? then
      Text.plain (d.trimAscii.toString)
    else if let some spec := conceptSpec? then
      if !spec.definition.isEmpty then Text.plain (spec.definition.capitalize ++ ".")
      else "A structure " ++ nameAtom ++ " consisting of the following fields:"
    else
      "A structure " ++ nameAtom ++ " consisting of the following fields:"
  let mut steps : Array InteractiveStep := #[]
  for fn in fields, i in [0:fields.size] do
    let projName := decl ++ fn
    let fieldText ← match env.find? projName with
      | some pinfo =>
        forallTelescope pinfo.type fun _ ret => do
          let tyText ← match ← (Render.mathText? ret).run { interactive := true } |>.run' {} with
            | some t => pure t
            | none => exprCode ret
          pure ("Field " ++ Text.code (toString fn) ++ " : " ++ tyText ++ ".")
      | none =>
        pure ("Field " ++ Text.code (toString fn) ++ ".")
    steps := steps.push {
      id := makeDocumentId (toString decl) [.step i]
      kind := "field"
      text := fieldText
      leanSpans := #[span]
      originRelation := "direct"
      nodeIds := #[]
    }
  return {
    id := makeDocumentId (toString decl) []
    declName := shortName
    role := "Structure"
    span
    statement? := some header
    verification := VerificationSummary.fromCheck true true false false #[]
    steps
  }

/-- Renders an `inductive` type declaration into textbook English with its constructors. -/
private def renderInductiveItem (decl : Name) (ind : InductiveVal) (span : RpcSpan) :
    MetaM DocDeclItem := do
  let env ← getEnv
  let shortName := shortConstName decl
  let doc? ← Lean.findDocString? env decl
  let atomInfo ← constAtomInfo .definition shortName decl (doc?.map (·.trimAscii.toString))
  let nameAtom := Text.atom atomInfo (.code shortName)
  let header : Text :=
    if let some d := doc? then
      Text.plain (d.trimAscii.toString)
    else
      "Inductive type " ++ nameAtom ++ ", generated by the following constructors:"
  let mut steps : Array InteractiveStep := #[]
  for cn in ind.ctors, i in [0:ind.ctors.length] do
    let ctorText ← match env.find? cn with
      | some cinfo =>
        let tyText ← exprCode cinfo.type
        pure ("Constructor " ++ Text.code cn.getString! ++ " : " ++ tyText ++ ".")
      | none =>
        pure ("Constructor " ++ Text.code cn.getString! ++ ".")
    steps := steps.push {
      id := makeDocumentId (toString decl) [.step i]
      kind := "constructor"
      text := ctorText
      leanSpans := #[span]
      originRelation := "direct"
      nodeIds := #[]
    }
  return {
    id := makeDocumentId (toString decl) []
    declName := shortName
    role := "Inductive"
    span
    statement? := some header
    verification := VerificationSummary.fromCheck true true false false #[]
    steps
  }

/-- Renders an `axiom` declaration into textbook English. -/
private def renderAxiomItem (decl : Name) (info : AxiomVal) (span : RpcSpan) :
    MetaM DocDeclItem := do
  let env ← getEnv
  let shortName := shortConstName decl
  let doc? ← Lean.findDocString? env decl
  let propText ←
    if ← isProp info.type then
      let p ← (Render.prose info.type).run { interactive := true } |>.run' {}
      pure (p.text.capitalize ++ ".")
    else
      exprCode info.type
  let statement := match doc? with
    | some d => Text.plain (d.trimAscii.toString ++ " ") ++ propText
    | none => propText
  return {
    id := makeDocumentId (toString decl) []
    declName := shortName
    role := "Axiom"
    span
    statement? := some statement
    verification := VerificationSummary.fromCheck true true false false #[]
    steps := #[]
  }

/-- Renders a `distill concept` / `distill citation` / `distill noun` command in the English section. -/
private def renderConceptCommandItem (info : ConceptCommandInfo) (fileMap : FileMap) :
    MetaM DocDeclItem := do
  let spec := info.spec
  let span := stxRpcSpan fileMap info.stx
  let atomInfo ← constAtomInfo .definition spec.name spec.decl
    (if spec.definition.isEmpty then none else some spec.definition)
  let targetAtom := Text.atom atomInfo (.code (shortConstName spec.decl))
  let mut parts : List Text := []
  if !spec.definition.isEmpty then
    parts := parts ++ [Text.plain (spec.definition.capitalize ++ ".")]
  if let some sing := spec.nounSingular? then
    let plur := spec.nounPlural?.getD (sing ++ "s")
    parts := parts ++ [Text.plain s!"Elements are called “{sing}” (plural: “{plur}”)."]
  if let some tex := spec.notationTex? then
    parts := parts ++ ["Notation: " ++ Text.math tex ++ "."]
  if !spec.phrases.isEmpty then
    let quoted := ", ".intercalate (spec.phrases.toList.map fun p => s!"“{p}”")
    parts := parts ++ [Text.plain s!"English phrases: {quoted}."]
  if let some cit := spec.citation? then
    parts := parts ++ [Text.plain s!"Cited as “by {cit}”."]
  let summary : Text :=
    "Concept " ++ Text.plain spec.name ++ " (" ++ targetAtom ++ ")" ++
    (if parts.isEmpty then Text.plain "." else Text.plain ": " ++ Text.intercalate " " parts)
  return {
    id := s!"concept:{spec.decl}:{span.startLine}"
    declName := spec.name
    role := "Concept"
    span
    statement? := some summary
    verification := VerificationSummary.fromCheck true true false false #[]
    steps := #[]
  }

/-- Extracts non-proof top-level declarations (`def`, `structure`, `inductive`, `axiom`,
and `distill concept`) from a single command `InfoTree`. `existingDecls` is the set of
declaration names already emitted (e.g. proofs or prior commands) so nothing is duplicated. -/
def extractDocDeclItems (tree : InfoTree) (seenDecls : Std.HashSet Name) :
    IO (Array DocDeclItem × Std.HashSet Name) := do
  let .context (.commandCtx ci) _ := tree | return (#[], seenDecls)
  let afterEnv := ci.cmdEnv?.getD ci.env
  let ctx : ContextInfo := { ci with env := afterEnv, mctx := {} }
  let mut items : Array DocDeclItem := #[]
  let mut seen := seenDecls

  -- 1. Extract `distill concept` / `distill citation` / `distill noun` commands from CustomInfo
  let conceptInfos := tree.collectNodesBottomUp fun _ info _ acc =>
    match info with
    | .ofCustomInfo cust =>
      match cust.value.get? ConceptCommandInfo with
      | some cinfo => cinfo :: acc
      | none => acc
    | _ => acc
  for cinfo in conceptInfos do
    try
      let item ← ctx.runMetaM {} (renderConceptCommandItem cinfo ci.fileMap)
      items := items.push item
    catch _ => pure ()

  -- 2. Diff local constants added by this command to capture def / structure / inductive / axiom
  let mut addedNames : Array Name := #[]
  for (nm, _) in afterEnv.constants.map₂.toList do
    if !seen.contains nm then
      if isUserTopLevelDecl afterEnv nm then
        addedNames := addedNames.push nm

  for nm in addedNames do
    seen := seen.insert nm
    let span := envDeclSpan afterEnv nm
    match afterEnv.find? nm with
    | some (.defnInfo info) =>
      try
        let item ← ctx.runMetaM {} (renderDefItem nm info span)
        items := items.push item
      catch _ => pure ()
    | some (.inductInfo ind) =>
      try
        let item ← ctx.runMetaM {} do
          if isStructure afterEnv nm then
            renderStructureItem nm span
          else
            renderInductiveItem nm ind span
        items := items.push item
      catch _ => pure ()
    | some (.axiomInfo info) =>
      try
        let item ← ctx.runMetaM {} (renderAxiomItem nm info span)
        items := items.push item
      catch _ => pure ()
    | _ => pure ()

  return (items, seen)

/-! ## Top-Level Comment / Textbook Passage Extraction -/

/-- Returns true if 0-based `line` falls inside any occupied declaration span. -/
private def lineInsideAnySpan (line : Nat) (spans : Array RpcSpan) : Bool :=
  spans.any fun sp => line ≥ sp.startLine && line ≤ sp.endLine

/-- Extracts top-level module docstrings (`/-! ... -/`), block comments (`/- ... -/`), and
standalone `-- ...` comment groups from Lean source text so the English view reads like a
textbook passage. Excludes `/-- ... -/` docstrings (which attach to their declarations) and
comments nested inside proof/declaration spans. -/
def extractCommentItems (source : String) (occupiedSpans : Array RpcSpan) : Array DocDeclItem := Id.run do
  let lines := (source.splitOn "\n").toArray
  let mut out : Array DocDeclItem := #[]
  let mut i : Nat := 0
  while i < lines.size do
    let raw := lines[i]!
    let trimmed := raw.trimAscii.toString
    if lineInsideAnySpan i occupiedSpans then
      i := i + 1
      continue
    -- Module docstring `/-! ... -/` or block comment `/- ... -/` (skip `/-- ... -/`)
    if (trimmed.startsWith "/-!" || (trimmed.startsWith "/-" && !trimmed.startsWith "/--")) then
      let isPassage := trimmed.startsWith "/-!"
      let startLine := i
      let mut bodyLines : Array String := #[]
      let openerLen := if isPassage then 3 else 2
      let firstRest := (trimmed.drop openerLen).toString
      if firstRest.endsWith "-/" then
        let inner := (firstRest.dropEnd 2).trimAscii.toString
        if !inner.isEmpty then bodyLines := bodyLines.push inner
        i := i + 1
      else
        if !firstRest.trimAscii.toString.isEmpty then
          bodyLines := bodyLines.push firstRest.trimAscii.toString
        i := i + 1
        let mut depth : Nat := 1
        while i < lines.size && depth > 0 do
          let cur := lines[i]!
          let curTrim := cur.trimAscii.toString
          let opens := ((curTrim.splitOn "/-").length - 1)
          let closes := ((curTrim.splitOn "-/").length - 1)
          let nextDepth := depth + opens - closes
          if nextDepth == 0 && curTrim.endsWith "-/" then
            let before := (curTrim.dropEnd 2).trimAscii.toString
            if !before.isEmpty then bodyLines := bodyLines.push before
            depth := 0
            i := i + 1
          else
            bodyLines := bodyLines.push cur.trimAscii.toString
            depth := nextDepth
            i := i + 1
      let endLine := if i > startLine then i - 1 else startLine
      let content := "\n".intercalate bodyLines.toList |>.trimAscii.toString
      if !content.isEmpty then
        out := out.push {
          id := s!"comment:{startLine}"
          declName := ""
          role := if isPassage then "Passage" else "Note"
          span := { startLine, startChar := 0, endLine, endChar := (lines[endLine]!).length }
          statement? := some (.plain content)
          verification := VerificationSummary.fromCheck true true false false #[]
          steps := #[]
        }
    else if trimmed.startsWith "--" then
      -- Group consecutive top-level `--` comment lines into a single textbook note
      let startLine := i
      let mut bodyLines : Array String := #[]
      while i < lines.size do
        if lineInsideAnySpan i occupiedSpans then break
        let curTrim := (lines[i]!).trimAscii.toString
        if !curTrim.startsWith "--" then break
        let text := (curTrim.drop 2).trimAscii.toString
        if !text.isEmpty then bodyLines := bodyLines.push text
        i := i + 1
      let endLine := if i > startLine then i - 1 else startLine
      let content := " ".intercalate bodyLines.toList |>.trimAscii.toString
      if !content.isEmpty then
        out := out.push {
          id := s!"comment:{startLine}"
          declName := ""
          role := "Note"
          span := { startLine, startChar := 0, endLine, endChar := (lines[endLine]!).length }
          statement? := some (.plain content)
          verification := VerificationSummary.fromCheck true true false false #[]
          steps := #[]
        }
    else
      i := i + 1
  return out

end Distill.Informalizer
