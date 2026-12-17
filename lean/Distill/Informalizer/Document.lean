import Distill.Informalizer.Concept
import Distill.Informalizer.Render
import Distill.Informalizer.Invariants

/-!
# Top-Level Document Items: Definitions, Structures, Inductives, Axioms, Instances, Concepts & Comments

Extends Distill's document inspection beyond theorems/lemmas/examples so that an entire
Lean file reads like a mathematical textbook passage without assuming Lean syntax knowledge:

* **Definitions** (`def`, `abbrev`): rendered in natural English (including set-comprehension
  constructors like `Set.mk (fun x => P)` and grouped binders like "For sets $A$ and $B$"),
  omitting implicit type binders unless necessary.
* **Unified Concepts** (`distill_concept`, `distill_citation`, `distill_noun`): folded directly
  into the definition/structure/inductive they describe so a concept and its definition appear as
  one cohesive mathematical object (e.g. "Two sets $A$ and $B$ are disjoint when ... In this case
  we write $A \perp B$.").
* **Structures** (`structure`) & **Inductive types** (`inductive`): rendered in natural English
  without Lean `: Type` / field / constructor jargon, filtering out projection helpers (`Set.mem`).
* **Notation instances** (`Membership`, `HasSubset`, `Union`, `Inter`, etc.): detected and folded
  directly into the definition they provide notation for.
* **Comments** (`/-! ... -/`, `/- ... -/`, top-level `-- ...`): extracted in source order with
  rich-text `$...$`, `$$...$$`, and `` `...` `` support.
-/

namespace Distill.Informalizer

open Lean Meta Elab

/-- A non-proof top-level document item (definition, axiom, concept, notation, or comment)
ready to be merged into `DocumentInspection.declarations`. -/
structure DocDeclItem where
  id : String
  declName : String
  /-- Full Lean constant name (used internally to fold notation instances & concepts). -/
  fullName? : Option Name := none
  /-- `"Definition" | "Axiom" | "Concept" | "Notation" | "Passage" | "Note"` -/
  role : String
  span : RpcSpan
  statement? : Option Text := none
  verification : VerificationSummary
  steps : Array InteractiveStep := #[]
  deriving Inhabited, Repr

/-- A detected notation typeclass `instance` (e.g. `Membership`, `HasSubset`, `Union`, `Inter`)
that can be folded into its target definition or displayed as a Notation item. -/
structure NotationInstanceInfo where
  instName : Name
  className : Name
  notationTex : String
  description : String
  targetDecl? : Option Name := none
  span : RpcSpan
  deriving Inhabited, Repr

/-- A `distill_concept` / `distill_citation` / `distill_noun` command extracted from an InfoTree,
ready to be folded into its target declaration (if local) or shown standalone (if imported). -/
structure ExtractedConceptCmd where
  spec : ConceptSpec
  span : RpcSpan
  deriving Inhabited, Repr

/-- Returns true if `name` looks like a Lean macro/syntax/parser/elaborator auxiliary constant
(e.g. `«term{_|_}»`, `«tactic...»`, `_aux_...`). -/
private def isSyntaxOrMacroName (name : Name) : Bool :=
  let s := toString name
  let markers := [
    "«term", "«tactic", "«command", "«attr", "«level", "«doElem", "«stx",
    "_aux_", "macro_rules", "elab_rules"
  ]
  markers.any fun m => (s.splitOn m).length > 1

/-- Returns true if `ty` is a Lean metaprogramming/syntax/parser/unexpander type. -/
private def isMetaOrSyntaxType (ty : Expr) : Bool :=
  match ty.getAppFn.constName? with
  | some c =>
    let s := toString c
    c == ``Lean.PrettyPrinter.Unexpander ||
    c == ``Distill.Informalizer.Translator ||
    c == ``Lean.Elab.Command.CommandElab ||
    c == ``Lean.Macro ||
    c == ``Lean.ParserDescr ||
    c == ``Lean.TrailingParserDescr ||
    c == ``Lean.Syntax ||
    s.startsWith "Lean.PrettyPrinter." ||
    s.startsWith "Lean.Elab." ||
    s.startsWith "Lean.ParserDescr" ||
    s.startsWith "Lean.TrailingParserDescr" ||
    s.startsWith "Lean.Syntax" ||
    s.startsWith "Lean.TSyntax"
  | none => false

/-- Filters out compiler-generated auxiliary constants (recursors, projection helpers, equation
lemmas, private helpers, instances, macro/syntax/parser definitions, unexpanders). -/
private def isUserTopLevelDecl (env : Environment) (name : Name) : Bool :=
  if name.isInternal || name.isInternalDetail then false
  else if isSyntaxOrMacroName name then false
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
      | some (.defnInfo info) => !isMetaOrSyntaxType info.type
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

/-! ## Rich-Text Parsing for Comments (`$...$`, `$$...$$`, `` `...` ``) -/

/-- Parses inline math (`$...$`, `$$...$$`) and inline code (`` `...` ``) in comment/docstring
prose into structured `Text` nodes so comments render with KaTeX and code formatting. -/
def parseCommentRichText (src : String) : Text := Id.run do
  let chars := src.toList.toArray
  let n := chars.size
  let mut i : Nat := 0
  let mut buf : String := ""
  let mut out : Text := .empty
  let flushBuf (b : String) (acc : Text) : Text :=
    if b.isEmpty then acc else acc ++ .plain b
  while i < n do
    let c := chars[i]!
    -- Escaped dollar `\$`
    if c == '\\' && i + 1 < n && chars[i + 1]! == '$' then
      buf := buf.push '$'
      i := i + 2
    -- Display math `$$...$$`
    else if c == '$' && i + 1 < n && chars[i + 1]! == '$' then
      let mut j := i + 2
      let mut found := false
      while j + 1 < n do
        if chars[j]! == '$' && chars[j + 1]! == '$' then
          found := true
          break
        j := j + 1
      if found && j > i + 2 then
        out := flushBuf buf out
        buf := ""
        let inner := String.ofList (chars.extract (i + 2) j).toList |>.trimAscii.toString
        out := out ++ .math inner
        i := j + 2
      else
        buf := buf.push c
        i := i + 1
    -- Inline math `$...$` (single line)
    else if c == '$' then
      let mut j := i + 1
      let mut found := false
      while j < n do
        let cj := chars[j]!
        if cj == '\n' then break
        if cj == '\\' && j + 1 < n then
          j := j + 2
          continue
        if cj == '$' then
          found := true
          break
        j := j + 1
      if found && j > i + 1 then
        out := flushBuf buf out
        buf := ""
        let inner := String.ofList (chars.extract (i + 1) j).toList |>.trimAscii.toString
        out := out ++ .math inner
        i := j + 1
      else
        buf := buf.push c
        i := i + 1
    -- Inline code `` `...` `` or ```` ``...`` ```` (match opening backtick run length)
    else if c == '`' then
      let mut tickCount : Nat := 0
      while i + tickCount < n && chars[i + tickCount]! == '`' do
        tickCount := tickCount + 1
      let searchStart := i + tickCount
      let mut j := searchStart
      let mut found := false
      while j + tickCount ≤ n do
        if chars[j]! == '\n' then break
        let mut allTicks := true
        for t in [0:tickCount] do
          if chars[j + t]! != '`' then allTicks := false
        if allTicks && (j + tickCount == n || chars[j + tickCount]! != '`') then
          found := true
          break
        j := j + 1
      if found && j > searchStart then
        out := flushBuf buf out
        buf := ""
        let inner := String.ofList (chars.extract searchStart j).toList |>.trimAscii.toString
        out := out ++ .code inner
        i := j + tickCount
      else
        buf := buf.push c
        i := i + 1
    else
      buf := buf.push c
      i := i + 1
  return flushBuf buf out

/-! ## Natural English Helpers for Definitions, Structures, Inductives & Notation Instances -/

/-- Collects implicit type-parameter `FVarId`s from `xs` so `Render.noun` omits unnecessary
implicit type qualifiers (e.g. renders `Set α` as "set" when `{α : Type}` is implicit, while
keeping "of elements of $\alpha$" when `(α : Type)` is explicit). -/
private def collectOmittedImplicitTypes (xs : Array Expr) : MetaM FVarIdSet := do
  let mut omitted : FVarIdSet := {}
  for x in xs do
    let ldecl ← x.fvarId!.getDecl
    if (ldecl.binderInfo.isImplicit || ldecl.binderInfo.isStrictImplicit) && ldecl.type.isSort then
      omitted := omitted.insert x.fvarId!
  return omitted

/-- Maps well-known Lean notation typeclasses to their textbook LaTeX notation and description. -/
private def notationClassInfo? (cls : Name) : Option (String × String) :=
  match cls.getString! with
  | "Membership" => some ("x \\in A", "membership")
  | "HasSubset" => some ("A \\subseteq B", "subset")
  | "HasSSubset" => some ("A \\subset B", "strict subset")
  | "Union" => some ("A \\cup B", "union")
  | "Inter" => some ("A \\cap B", "intersection")
  | "SDiff" => some ("A \\setminus B", "set difference")
  | "EmptyCollection" => some ("\\emptyset", "the empty set")
  | "Singleton" => some ("\\{x\\}", "a singleton")
  | "Add" | "HAdd" => some ("a + b", "addition")
  | "Sub" | "HSub" => some ("a - b", "subtraction")
  | "Mul" | "HMul" => some ("a \\cdot b", "multiplication")
  | "Div" | "HDiv" => some ("a / b", "division")
  | "Neg" => some ("-a", "negation")
  | "LE" => some ("a \\le b", "order")
  | "LT" => some ("a < b", "strict order")
  | "HasEquiv" => some ("a \\approx b", "equivalence")
  | "Append" | "HAppend" => some ("a \\mathbin{++} b", "concatenation")
  | _ => none

/-- Resolves a projection function name (e.g. `Set.mem`) to its parent structure name (`Set`). -/
private def projectionParent? (env : Environment) (c : Name) : Option Name :=
  match env.getProjectionFnInfo? c with
  | some pinfo => some pinfo.ctorName.getPrefix
  | none => none

/-- Detects whether `name` is a notation typeclass `instance`, returning its `NotationInstanceInfo`
and the local user declaration it gives notation for (if any). -/
private def detectNotationInstance? (env : Environment) (name : Name) (info : DefinitionVal)
    (span : RpcSpan) : MetaM (Option NotationInstanceInfo) := do
  let last := name.getString!
  let isInst := last.startsWith "inst" || (← Meta.isInstance name)
  if !isInst then return none
  let cls? ← forallTelescope info.type fun _ ret => pure ret.getAppFn.constName?
  let some cls := cls? | return none
  let some (notationTex, description) := notationClassInfo? cls | return none
  let bodyConsts := info.value.getUsedConstants
  let mut defTarget? : Option Name := none
  let mut typeTarget? : Option Name := none
  for c in bodyConsts do
    if let some parent := projectionParent? env c then
      if env.constants.map₂.contains parent && typeTarget?.isNone then
        typeTarget? := some parent
    else if env.constants.map₂.contains c && isUserTopLevelDecl env c then
      match env.find? c with
      | some (.defnInfo _) => if defTarget?.isNone then defTarget? := some c
      | some (.inductInfo _) => if typeTarget?.isNone then typeTarget? := some c
      | _ => pure ()
  if defTarget?.isNone && typeTarget?.isNone then
    for c in info.type.getUsedConstants do
      if c != cls && env.constants.map₂.contains c && isUserTopLevelDecl env c then
        typeTarget? := some c
  return some {
    instName := name
    className := cls
    notationTex
    description
    targetDecl? := defTarget? <|> typeTarget?
    span
  }

/-- Renders a `NotationInstanceInfo` as a concise English note to fold into its target definition. -/
def renderNotationFoldText (n : NotationInstanceInfo) : Text :=
  "Notation: we write " ++ Text.math n.notationTex ++ "."

/-- Collects explicit non-type parameters as `(mathName, rawTex, noun)` tuples. -/
private def collectExplicitBinders (xs : Array Expr) : RenderM (Array (Text × String × Noun)) := do
  let mut items : Array (Text × String × Noun) := #[]
  for x in xs do
    let ldecl ← x.fvarId!.getDecl
    if ldecl.binderInfo.isInstImplicit || ldecl.binderInfo.isImplicit || ldecl.binderInfo.isStrictImplicit then
      continue
    if ldecl.type.isSort then
      continue
    let rawTex := nameTex ldecl.userName
    let nm := Text.math rawTex
    let noun ← Render.noun ldecl.type
    items := items.push (nm, rawTex, noun)
  return items

/-- Formats explicit/non-instance parameters as natural English introduction text, grouping
consecutive parameters that share the same noun (e.g. `"For sets $A$ and $B$, "`). -/
private def renderBinderIntro (xs : Array Expr) : RenderM (Option Text) := do
  let items ← collectExplicitBinders xs
  if items.isEmpty then return none
  let mut groups : List Text := []
  let mut i : Nat := 0
  while i < items.size do
    let (nm0, _, noun0) := items[i]!
    let mut names : List Text := [nm0]
    let mut j := i + 1
    while j < items.size do
      let (nmj, _, nounj) := items[j]!
      if nounj.singular == noun0.singular && nounj.plural == noun0.plural &&
         nounj.qualifier == noun0.qualifier then
        names := names ++ [nmj]
        j := j + 1
      else
        break
    let phrase : Text :=
      if names.length == 1 then
        s!"{noun0.article} {noun0.singular} " ++ nm0 ++ noun0.qualifier
      else
        s!"{noun0.plural} " ++ Text.joinAnd names ++ noun0.qualifier
    groups := groups ++ [phrase]
    i := j
  return some ("For " ++ Text.joinAnd groups ++ ", ")

/-- Describes a type `ty` (optionally named `fieldName?`) as natural mathematical English
without Lean `: Type` or `→` syntax, respecting `RenderContext.omitted`. -/
private def describeTypeInEnglish (ty : Expr) (fieldName? : Option Name := none) :
    RenderM Text := do
  let ctx ← read
  let label? := fieldName?.map fun fn => Text.math (nameTex fn)
  if ← isProp ty then
    return match label? with
      | some nm => "a condition " ++ nm
      | none => Text.plain "a proposition"
  let predicateText? ← forallTelescope ty fun args ret => do
    if args.isEmpty then return none
    let retWhnf ← whnf ret
    if !retWhnf.isProp then return none
    let explicitArgs ← args.filterM fun a => do
      let d ← a.fvarId!.getDecl
      pure (!d.binderInfo.isImplicit && !d.binderInfo.isInstImplicit)
    if explicitArgs.size == 1 then
      let d0 ← explicitArgs[0]!.fvarId!.getDecl
      let noun0 ← Render.noun d0.type
      let isMemField := fieldName? == some `mem
      let kindWord := if isMemField then "a membership predicate" else "a predicate"
      let onDom : Text ←
        match d0.type with
        | .fvar fv =>
          if ctx.omitted.contains fv then pure .empty
          else pure (" on elements of " ++ Text.math (nameTex (← fv.getUserName)))
        | _ => pure (" on " ++ Text.plain noun0.plural ++ noun0.qualifier)
      return some (match label? with
        | some nm => Text.plain kindWord ++ " " ++ nm ++ onDom
        | none => Text.plain kindWord ++ onDom)
    else if explicitArgs.size == 2 then
      let d0 ← explicitArgs[0]!.fvarId!.getDecl
      let onDom : Text ←
        match d0.type with
        | .fvar fv =>
          if ctx.omitted.contains fv then pure .empty
          else pure (" on " ++ Text.math (nameTex (← fv.getUserName)))
        | _ => do
          let n0 ← Render.noun d0.type
          pure (" on " ++ Text.plain n0.plural ++ n0.qualifier)
      return some (match label? with
        | some nm => "a relation " ++ nm ++ onDom
        | none => "a relation" ++ onDom)
    else
      return none
  if let some pt := predicateText? then
    return pt
  let n ← Render.noun ty
  return match label? with
    | some nm => s!"{n.article} {n.singular} " ++ nm ++ n.qualifier
    | none => s!"{n.article} {n.singular}" ++ n.qualifier

/-- Joins a list of texts with `"or"`: `"$a$ or $b$"`, `"$a$, $b$, or $c$"`. -/
private def joinOr : List Text → Text
  | [] => .empty
  | [x] => x
  | [x, y] => x ++ " or " ++ y
  | xs =>
    let init := xs.dropLast
    let last := xs.getLast!
    Text.intercalate ", " init ++ ", or " ++ last

/-- Checks whether `body` is a single-field predicate structure constructor like
`Set.mk (fun x => x ∈ A ∨ x ∈ B)` and renders it as `"the set of all $x$ such that ..."`. -/
private def renderSetComprehension? (body : Expr) (rctx : RenderContext) : MetaM (Option Text) := do
  let fn := body.getAppFn
  let some ctorName := fn.constName? | return none
  let env ← getEnv
  let some (.ctorInfo ci) := env.find? ctorName | return none
  if ci.numFields != 1 then return none
  let args := body.getAppArgs
  let some predFn := args.back? | return none
  lambdaTelescope predFn fun xs predBody => do
    if xs.size != 1 then return none
    if !(← isProp predBody) then return none
    let xDecl ← xs[0]!.fvarId!.getDecl
    let xName := Text.math (nameTex xDecl.userName)
    let prose ← (Render.prose predBody).run rctx |>.run' {}
    let noun ← (Render.noun (← inferType body)).run rctx |>.run' {}
    let nounWord := if noun.singular == "term" && ci.induct.getString! == "Set" then "set" else noun.singular
    return some ("the " ++ Text.plain nounWord ++ " of all " ++ xName ++ " such that " ++ prose.text)

/-- Renders a `def` / `abbrev` declaration (merged with any `ConceptSpec` targeting it)
into one cohesive natural textbook English object. -/
private def renderDefItem (decl : Name) (info : DefinitionVal) (span : RpcSpan)
    (conceptSpec? : Option ConceptSpec := none) : MetaM DocDeclItem := do
  let env ← getEnv
  let shortName := shortConstName decl
  let doc? ← Lean.findDocString? env decl
  let spec? := conceptSpec? <|> findConceptSpec? env decl
  let atomInfo ← constAtomInfo .definition shortName decl
    ((spec?.bind fun s => if s.definition.isEmpty then none else some s.definition) <|>
      doc?.map (·.trimAscii.toString))
  let nameAtom := Text.atom atomInfo (.code shortName)
  let (statement, steps) ← lambdaTelescope info.value fun xs body => do
    let omitted ← collectOmittedImplicitTypes xs
    let rctx : RenderContext := { interactive := true, omitted, plainElements := true }
    let binders ← (collectExplicitBinders xs).run rctx |>.run' {}
    let intro? ← (renderBinderIntro xs).run rctx |>.run' {}
    let prefix_ := intro?.getD .empty
    let isPropBody ← isProp body
    -- Unified concept + definition rendering: one cohesive textbook sentence!
    if let some spec := spec? then
      let notationTail : Text :=
        match spec.notationTex? with
        | some tex =>
          if binders.size == 2 then
            " In this case we write " ++ Text.math s!"{binders[0]!.2.1} {tex} {binders[1]!.2.1}" ++ "."
          else if binders.size == 1 then
            " In this case we write " ++ Text.math s!"{tex} {binders[0]!.2.1}" ++ "."
          else
            " Notation: " ++ Text.math tex ++ "."
        | none => .empty
      if isPropBody then
        let p ← (Render.prose body).run rctx |>.run' {}
        let conceptAtom := Text.atom atomInfo (.plain spec.name)
        let unified : Text :=
          if !spec.definition.isEmpty then
            let defTrim := spec.definition.trimAscii.toString
            let defWithDot := if defTrim.endsWith "." then defTrim else defTrim ++ "."
            parseCommentRichText defWithDot.capitalize ++ notationTail
          else if binders.size == 2 &&
             binders[0]!.2.2.plural == binders[1]!.2.2.plural &&
             binders[0]!.2.2.qualifier == binders[1]!.2.2.qualifier then
            let n0 := binders[0]!.2.2
            s!"Two {n0.plural} " ++ binders[0]!.1 ++ " and " ++ binders[1]!.1 ++ n0.qualifier ++
              " are " ++ conceptAtom ++ " when " ++ p.text ++ "." ++ notationTail
          else if binders.size == 1 then
            let n0 := binders[0]!.2.2
            let subj := (s!"{n0.article} {n0.singular} ").capitalize
            Text.plain subj ++ binders[0]!.1 ++ n0.qualifier ++
              " is " ++ conceptAtom ++ " when " ++ p.text ++ "." ++ notationTail
          else
            prefix_ ++ nameAtom ++ " holds when " ++ p.text ++ "." ++ notationTail
        return (unified, #[])
      else
        let bodyCore ←
          if let some setDesc ← renderSetComprehension? body rctx then
            pure (prefix_ ++ nameAtom ++ " is " ++ setDesc ++ ".")
          else if !spec.definition.isEmpty then
            pure (parseCommentRichText (spec.definition.capitalize ++ "."))
          else
            let renderedBody ← match ← (Render.mathText? body).run rctx |>.run' {} with
              | some t => pure t
              | none => exprCode body
            pure (prefix_ ++ nameAtom ++ " is defined as " ++ renderedBody ++ ".")
        return (bodyCore ++ notationTail, #[])
    -- Plain definition (no `distill_concept`)
    let bodyEnglish ←
      if isPropBody then
        let p ← (Render.prose body).run rctx |>.run' {}
        pure (prefix_ ++ nameAtom ++ " holds when " ++ p.text ++ ".")
      else if let some setDesc ← renderSetComprehension? body rctx then
        pure (prefix_ ++ nameAtom ++ " is " ++ setDesc ++ ".")
      else
        let renderedBody ← match ← (Render.mathText? body).run rctx |>.run' {} with
          | some t => pure t
          | none => exprCode body
        pure (prefix_ ++ nameAtom ++ " is defined as " ++ renderedBody ++ ".")
    match doc? with
    | some d =>
      let docText := parseCommentRichText d.trimAscii.toString
      let formalStep : InteractiveStep := {
        id := makeDocumentId (toString decl) [.step 0]
        kind := "definition"
        text := "Formally: " ++ bodyEnglish
        leanSpans := #[span]
        originRelation := "direct"
        nodeIds := #[]
      }
      return (docText, #[formalStep])
    | none =>
      return (bodyEnglish, #[])
  let hasSorry := info.value.hasSorry || info.type.hasSorry
  return {
    id := makeDocumentId (toString decl) []
    declName := match spec? with | some s => if s.name.isEmpty then shortName else s.name | none => shortName
    fullName? := some decl
    role := "Definition"
    span
    statement? := some statement
    verification := VerificationSummary.fromCheck true (!hasSorry) hasSorry false #[]
    steps
  }

/-- Renders a `structure` declaration into natural textbook English without Lean field syntax,
omitting implicit type parameters while preserving explicit ones (e.g. `SetPair (α : Type)`). -/
private def renderStructureItem (decl : Name) (span : RpcSpan)
    (conceptSpec? : Option ConceptSpec := none) : MetaM DocDeclItem := do
  let env ← getEnv
  let shortName := shortConstName decl
  let doc? ← Lean.findDocString? env decl
  let spec? := conceptSpec? <|> findConceptSpec? env decl
  let fields := getStructureFieldsFlattened env decl (includeSubobjectFields := false)
  let atomInfo ← constAtomInfo .definition shortName decl (doc?.map (·.trimAscii.toString))
  let nameAtom := Text.atom atomInfo (.code shortName)
  let (numParams, implicitParamIndices) ← match env.find? decl with
    | some (.inductInfo ind) =>
      let idxs ← forallBoundedTelescope ind.type (some ind.numParams) fun pxs _ => do
        let mut s : Std.HashSet Nat := {}
        for (px, i) in pxs.zipIdx do
          let d ← px.fvarId!.getDecl
          if (d.binderInfo.isImplicit || d.binderInfo.isStrictImplicit) && d.type.isSort then
            s := s.insert i
        return s
      pure (ind.numParams, idxs)
    | _ => pure (0, {})
  let mut fieldPhrases : Array Text := #[]
  for fn in fields do
    let projName := decl ++ fn
    let phrase ← match env.find? projName with
      | some pinfo =>
        forallBoundedTelescope pinfo.type (some (numParams + 1)) fun xs fieldTy => do
          let mut omitted : FVarIdSet := {}
          for (x, i) in xs.zipIdx do
            if implicitParamIndices.contains i then
              omitted := omitted.insert x.fvarId!
          let rctx : RenderContext := { interactive := true, omitted, plainElements := !omitted.isEmpty }
          (describeTypeInEnglish fieldTy (some fn)).run rctx |>.run' {}
      | none =>
        pure (Text.code (toString fn))
    fieldPhrases := fieldPhrases.push phrase

  let mut steps : Array InteractiveStep := #[]
  let header : Text :=
    if let some d := doc? then
      parseCommentRichText d.trimAscii.toString
    else if let some spec := spec? then
      if !spec.definition.isEmpty then parseCommentRichText (spec.definition.capitalize ++ ".")
      else if fieldPhrases.size == 1 then
        "A " ++ nameAtom ++ " is determined by " ++ fieldPhrases[0]! ++ "."
      else
        "A " ++ nameAtom ++ " consists of:"
    else if fieldPhrases.size == 1 then
      "A " ++ nameAtom ++ " is determined by " ++ fieldPhrases[0]! ++ "."
    else
      "A " ++ nameAtom ++ " consists of:"

  if fieldPhrases.size > 1 || (fieldPhrases.size == 1 && (doc?.isSome || spec?.isSome)) then
    for phrase in fieldPhrases, i in [0:fieldPhrases.size] do
      steps := steps.push {
        id := makeDocumentId (toString decl) [.step i]
        kind := "field"
        text := phrase.capitalize ++ "."
        leanSpans := #[span]
        originRelation := "direct"
        nodeIds := #[]
      }
  if let some spec := spec? then
    if let some sing := spec.nounSingular? then
      let plur := spec.nounPlural?.getD (sing ++ "s")
      steps := steps.push {
        id := makeDocumentId (toString decl) [.step steps.size]
        kind := "notation"
        text := Text.plain s!"Elements are called “{sing}” (plural: “{plur}”)."
        leanSpans := #[span]
        originRelation := "direct"
        nodeIds := #[]
      }
  return {
    id := makeDocumentId (toString decl) []
    declName := shortName
    fullName? := some decl
    role := "Definition"
    span
    statement? := some header
    verification := VerificationSummary.fromCheck true true false false #[]
    steps
  }

/-- Renders an `inductive` type declaration into natural textbook English without Lean syntax. -/
private def renderInductiveItem (decl : Name) (ind : InductiveVal) (span : RpcSpan) :
    MetaM DocDeclItem := do
  let env ← getEnv
  let shortName := shortConstName decl
  let doc? ← Lean.findDocString? env decl
  let atomInfo ← constAtomInfo .definition shortName decl (doc?.map (·.trimAscii.toString))
  let nameAtom := Text.atom atomInfo (.code shortName)
  let implicitParamIndices ← forallBoundedTelescope ind.type (some ind.numParams) fun pxs _ => do
    let mut s : Std.HashSet Nat := {}
    for (px, i) in pxs.zipIdx do
      let d ← px.fvarId!.getDecl
      if (d.binderInfo.isImplicit || d.binderInfo.isStrictImplicit) && d.type.isSort then
        s := s.insert i
    return s
  let mut ctorSummaries : Array (String × Array Text) := #[]
  for cn in ind.ctors do
    let shortCtor := cn.getString!
    let argPhrases ← match env.find? cn with
      | some cinfo =>
        forallTelescope cinfo.type fun xs _ => do
          let mut omitted : FVarIdSet := {}
          for (x, i) in xs.zipIdx do
            if implicitParamIndices.contains i then
              omitted := omitted.insert x.fvarId!
          let rctx : RenderContext := { interactive := true, omitted, plainElements := !omitted.isEmpty }
          let mut ps : Array Text := #[]
          for x in xs.extract ind.numParams xs.size do
            let ldecl ← x.fvarId!.getDecl
            if ldecl.binderInfo.isImplicit || ldecl.binderInfo.isInstImplicit then
              continue
            let p ← (describeTypeInEnglish ldecl.type (some ldecl.userName)).run rctx |>.run' {}
            ps := ps.push p
          pure ps
      | none => pure #[]
    ctorSummaries := ctorSummaries.push (shortCtor, argPhrases)

  let isEnum := !ctorSummaries.isEmpty && ctorSummaries.all (fun (_, args) => args.isEmpty)
  if isEnum then
    let valueList := joinOr (ctorSummaries.toList.map fun (nm, _) => Text.code nm)
    let (header, steps) : Text × Array InteractiveStep :=
      if let some d := doc? then
        (parseCommentRichText d.trimAscii.toString, #[{
          id := makeDocumentId (toString decl) [.step 0]
          kind := "constructor"
          text := "Its possible values are " ++ valueList ++ "."
          leanSpans := #[span]
          originRelation := "direct"
          nodeIds := #[]
        }])
      else
        ("A " ++ nameAtom ++ " is one of " ++ valueList ++ ".", #[])
    return {
      id := makeDocumentId (toString decl) []
      declName := shortName
      fullName? := some decl
      role := "Definition"
      span
      statement? := some header
      verification := VerificationSummary.fromCheck true true false false #[]
      steps
    }
  else
    let header : Text :=
      if let some d := doc? then
        parseCommentRichText d.trimAscii.toString
      else
        "A " ++ nameAtom ++ " is constructed in one of the following ways:"
    let mut steps : Array InteractiveStep := #[]
    for ((nm, args), i) in ctorSummaries.zipIdx do
      let ctorText : Text :=
        if args.isEmpty then
          Text.code nm ++ " (base case)."
        else
          Text.code nm ++ ", given " ++ Text.joinAnd args.toList ++ "."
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
      fullName? := some decl
      role := "Definition"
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
    | some d => parseCommentRichText (d.trimAscii.toString ++ " ") ++ propText
    | none => propText
  return {
    id := makeDocumentId (toString decl) []
    declName := shortName
    fullName? := some decl
    role := "Axiom"
    span
    statement? := some statement
    verification := VerificationSummary.fromCheck true true false false #[]
    steps := #[]
  }

/-- Renders a standalone `distill_concept` / `distill_citation` / `distill_noun` command when its
target declaration is imported rather than defined in the current file. -/
def renderStandaloneConceptItem (cmd : ExtractedConceptCmd) : MetaM DocDeclItem := do
  let spec := cmd.spec
  let span := cmd.span
  let atomInfo ← constAtomInfo .definition spec.name spec.decl
    (if spec.definition.isEmpty then none else some spec.definition)
  let targetAtom := Text.atom atomInfo (.code (shortConstName spec.decl))
  let mut parts : List Text := []
  if !spec.definition.isEmpty then
    parts := parts ++ [parseCommentRichText (spec.definition.capitalize ++ ".")]
  if let some sing := spec.nounSingular? then
    let plur := spec.nounPlural?.getD (sing ++ "s")
    parts := parts ++ [Text.plain s!"Elements are called “{sing}” (plural: “{plur}”)."]
  if let some tex := spec.notationTex? then
    parts := parts ++ ["Notation: " ++ Text.math tex ++ "."]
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

/-- Renders a standalone notation instance (when its target definition is imported rather than
defined in the current file). -/
def renderStandaloneNotationItem (n : NotationInstanceInfo) : DocDeclItem :=
  let targetText := match n.targetDecl? with
    | some t => " for " ++ Text.code (shortConstName t)
    | none => .empty
  {
    id := s!"notation:{n.instName}:{n.span.startLine}"
    declName := n.description
    role := "Notation"
    span := n.span
    statement? := some ("We write " ++ Text.math n.notationTex ++ targetText ++ ".")
    verification := VerificationSummary.fromCheck true true false false #[]
    steps := #[]
  }

/-- Extracts non-proof top-level declarations (`def`, `structure`, `inductive`, `axiom`),
detected notation instances, and `distill_concept` commands from a single command `InfoTree`.
Pass `finalEnv?` (the document's final environment) so definitions automatically incorporate
concepts declared later in the same file. -/
def extractDocDeclItems (tree : InfoTree) (seenDecls : Std.HashSet Name)
    (finalEnv? : Option Environment := none) :
    IO (Array DocDeclItem × Array NotationInstanceInfo × Array ExtractedConceptCmd × Std.HashSet Name) := do
  let .context (.commandCtx ci) _ := tree | return (#[], #[], #[], seenDecls)
  let afterEnv := ci.cmdEnv?.getD ci.env
  let lookupEnv := finalEnv?.getD afterEnv
  let ctx : ContextInfo := { ci with env := lookupEnv, mctx := {} }
  let mut items : Array DocDeclItem := #[]
  let mut notations : Array NotationInstanceInfo := #[]
  let mut concepts : Array ExtractedConceptCmd := #[]
  let mut seen := seenDecls

  -- 1. Extract `distill_concept` / `distill_citation` / `distill_noun` commands
  let conceptInfos := tree.collectNodesBottomUp fun _ info _ acc =>
    match info with
    | .ofCustomInfo cust =>
      match cust.value.get? ConceptCommandInfo with
      | some cinfo => cinfo :: acc
      | none => acc
    | _ => acc
  for cinfo in conceptInfos do
    concepts := concepts.push {
      spec := cinfo.spec
      span := stxRpcSpan ci.fileMap cinfo.stx
    }

  -- 2. Diff local constants added by this command
  let mut addedUserNames : Array Name := #[]
  let mut addedInstNames : Array Name := #[]
  for (nm, _) in afterEnv.constants.map₂.toList do
    if !seen.contains nm then
      if isUserTopLevelDecl afterEnv nm then
        addedUserNames := addedUserNames.push nm
      else if (declRangeExt.find? (asyncMode := .local) afterEnv nm).isSome then
        if let some (.defnInfo _) := afterEnv.find? nm then
          if !isSyntaxOrMacroName nm && !nm.isInternal && !nm.isInternalDetail then
            addedInstNames := addedInstNames.push nm

  for nm in addedUserNames do
    seen := seen.insert nm
    let span := envDeclSpan afterEnv nm
    let spec? := findConceptSpec? lookupEnv nm
    match afterEnv.find? nm with
    | some (.defnInfo info) =>
      try
        let item ← ctx.runMetaM {} (renderDefItem nm info span spec?)
        items := items.push item
      catch _ => pure ()
    | some (.inductInfo ind) =>
      try
        let item ← ctx.runMetaM {} do
          if isStructure afterEnv nm then
            renderStructureItem nm span spec?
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

  for nm in addedInstNames do
    seen := seen.insert nm
    let span := envDeclSpan afterEnv nm
    if let some (.defnInfo info) := afterEnv.find? nm then
      try
        if let some nInfo ← ctx.runMetaM {} (detectNotationInstance? afterEnv nm info span) then
          notations := notations.push nInfo
      catch _ => pure ()

  return (items, notations, concepts, seen)

/-! ## Top-Level Comment / Textbook Passage Extraction (with Rich-Text Math & Code) -/

/-- Returns true if 0-based `line` falls inside any occupied declaration span. -/
private def lineInsideAnySpan (line : Nat) (spans : Array RpcSpan) : Bool :=
  spans.any fun sp => line ≥ sp.startLine && line ≤ sp.endLine

/-- Extracts top-level module docstrings (`/-! ... -/`), block comments (`/- ... -/`), and
standalone `-- ...` comment groups from Lean source text with rich-text math/code parsing. -/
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
          statement? := some (parseCommentRichText content)
          verification := VerificationSummary.fromCheck true true false false #[]
          steps := #[]
        }
    else if trimmed.startsWith "--" then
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
          statement? := some (parseCommentRichText content)
          verification := VerificationSummary.fromCheck true true false false #[]
          steps := #[]
        }
    else
      i := i + 1
  return out

end Distill.Informalizer
