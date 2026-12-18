import Lean
import Distill.Core.Registry
import Distill.Core.Document
import Distill.Core.Invariants
import Distill.Informalize.Extract

/-!
# Distill.Informalize.Render

Registry-driven dual-output renderer:
1. Rich UI `RichText` with hoverable semantic `atom` nodes (`definition`, `theorem`, `hypothesis`,
   `variable`, `tactic`) and full `def` bodies on definition hover — for BOTH Lean and English steps.
2. Canonical formalizable `Distill.English` source (`englishSource?`) AND canonical Lean tactic
   source (`leanSource?`) for bidirectional per-step conversion and round-trip verification.
3. Structured `GoalContext` rendering for `Distill.goalAt`.
-/

namespace Distill.Informalize

open Lean Meta Elab Distill.Core

/-- Pretty-print an `Expr` to a clean single-line math string using Lean's native delaborator. -/
def ppExprClean (e : Expr) : MetaM String := do
  let e ← instantiateMVars e
  let fmt ← withOptions (fun o => o.setBool `pp.unicode.fun true) do
    ppExpr e
  let s := (fmt.pretty 1000).replace "\n" " "
  let parts := s.splitOn " " |>.filter (fun w => !w.isEmpty)
  return String.intercalate " " parts

/-- Format a constant's full definition body (when available) for hover tooltips, per user preference. -/
def constHoverInfo (kind : AtomKind) (title : String) (declName : Name) : MetaM AtomInfo := do
  let env ← getEnv
  let leanName := toString declName
  let module? := (env.getModuleIdxFor? declName).bind fun idx =>
    env.header.moduleNames[idx.toNat]?.map toString
  let sourceLine? := (declRangeExt.find? (asyncMode := .local) env declName).map (·.range.pos.line)
  let doc? ← findDocString? env declName
  let mut sig? : Option String := none
  let mut summary? : Option String := doc?
  if let some cinfo := env.find? declName then
    let tyStr ← ppExprClean cinfo.type
    match cinfo with
    | .defnInfo di =>
      let valStr ← ppExprClean di.value
      sig? := some s!"def {declName} : {tyStr} := {valStr}"
      if summary?.isNone then
        summary? := some s!"Definition: `{declName} := {valStr}`"
    | .thmInfo _ =>
      sig? := some s!"theorem {declName} : {tyStr}"
      if summary?.isNone then
        summary? := some s!"Theorem: ${tyStr}$"
    | _ =>
      sig? := some s!"{declName} : {tyStr}"
  return {
    kind
    title
    leanName? := some leanName
    summary?
    leanSignature? := sig?
    module?
    sourceLine?
    doc?
  }

/-- Build a hoverable definition atom `RichText` from a registered concept name. -/
def defAtomText (declName : Name) (label : String) : MetaM RichText := do
  let info ← constHoverInfo .definition label declName
  return #[.atom info #[.text label]]

/-- Build a hoverable theorem atom `RichText` from a declaration name. -/
def thmAtomText (declName : Name) (label : String) : MetaM RichText := do
  let info ← constHoverInfo .theorem label declName
  return #[.atom info #[.text label]]

/-- Format a list of variable names in natural English (`A`, `A and B`, `A, B, and C`). -/
private def formatEnglishList (items : List String) : String :=
  match items with
  | [] => ""
  | [a] => a
  | [a, b] => s!"{a} and {b}"
  | _ =>
    let init := items.dropLast
    let last := items.getLast!
    s!"{String.intercalate ", " init}, and {last}"

/-- Format a list of `RichText` phrases joined with commas and `and`. -/
private def joinRichTextAnd (items : List RichText) : RichText :=
  match items with
  | [] => #[]
  | [a] => a
  | [a, b] => a ++ #[.text " and "] ++ b
  | _ =>
    Id.run do
      let init := items.dropLast
      let last := items.getLast!
      let mut acc : RichText := #[]
      for i in [:init.length] do
        if i > 0 then acc := acc ++ #[.text ", "]
        acc := acc ++ init[i]!
      return acc ++ #[.text ", and "] ++ last

/-- Render a theorem's statement into BOTH:
1. Rich UI `RichText` (with hoverable atoms and math spans)
2. Canonical `Distill.English` statement lines (`Let ... be [a] set[s].\nSuppose that ... .\nThen ... .`) -/
def renderStatement (declName : Name) (declType : Expr) : MetaM (RichText × String) := do
  let env ← getEnv
  forallTelescope declType fun fvars body => do
    let mut setVars : Array String := #[]
    let mut otherVars : Array (String × String) := #[]
    let mut hyps : Array String := #[]
    for fv in fvars do
      let ldecl ← fv.fvarId!.getDecl
      let nm := toString ldecl.userName.eraseMacroScopes
      let ty ← instantiateMVars ldecl.type
      if ty.isSort then
        continue
      else if ← isProp ty then
        let propStr ← ppExprClean ty
        hyps := hyps.push propStr
      else if ty.isAppOf `Distill.Set then
        setVars := setVars.push nm
      else
        let tyStr ← ppExprClean ty
        otherVars := otherVars.push (nm, tyStr)
    let bodyStr ← ppExprClean body
    let mut uiParts : RichText := #[]
    let mut engLines : Array String := #[]
    if !setVars.isEmpty then
      let noun := if setVars.size == 1 then "a set" else "sets"
      let varsMath := joinRichTextAnd (setVars.toList.map fun v => #[.math v])
      let setAtom ← defAtomText `Distill.Set noun
      uiParts := uiParts ++ #[.text "Let "] ++ varsMath ++ #[.text " be "] ++ setAtom ++ #[.text "."]
      engLines := engLines.push s!"  Let {formatEnglishList setVars.toList} be {noun}."
    for (nm, tyStr) in otherVars do
      if !uiParts.isEmpty then uiParts := uiParts ++ #[.text " "]
      uiParts := uiParts ++ #[.text "Let ", .math s!"{nm} : {tyStr}", .text "."]
      engLines := engLines.push s!"  Let {nm} : {tyStr}."
    if !hyps.isEmpty then
      if !uiParts.isEmpty then uiParts := uiParts ++ #[.text " "]
      let hypsMath := joinRichTextAnd (hyps.toList.map fun h => #[.math h])
      uiParts := uiParts ++ #[.text "Suppose that "] ++ hypsMath ++ #[.text "."]
      engLines := engLines.push s!"  Suppose that {formatEnglishList hyps.toList}."
    if !uiParts.isEmpty then uiParts := uiParts ++ #[.text " "]
    uiParts := uiParts ++ #[.text "Then ", .math bodyStr, .text "."]
    engLines := engLines.push s!"  Then {bodyStr}."
    let fallbackTitle := (declName.getString!).replace "_" " "
    let title := (findByDecl? env declName).map (·.phrase) |>.getD fallbackTitle
    let engHeader := s!"distill theorem {title}\n" ++ String.intercalate "\n" engLines.toList
    return (uiParts, engHeader)

/-- Identify newly introduced local declarations between `lctxBefore` and `lctxAfter`. -/
private def newlyIntroducedDecls (lctxBefore lctxAfter : LocalContext) : Array LocalDecl := Id.run do
  let mut out : Array LocalDecl := #[]
  for decl in lctxAfter.decls.toList.filterMap id do
    if !decl.isImplementationDetail && !lctxBefore.contains decl.fvarId then
      out := out.push decl
  return out

/-- Dynamically infer the most relevant registered `@[distill_name]` definition from a goal/claim
expression and used constants (extensible to any user-registered construct like `Set.Diff` or
`Set.Empty`, without hardcoding a closed list of definitions). -/
private def inferConceptDecl? (env : Environment) (e : Expr) (usedConsts : Array Name)
    (extraExprs : Array Expr := #[]) : Option (Name × String) := Id.run do
  -- 1. Check any registered non-type, non-theorem definition appearing in `usedConsts` or `e`
  let mut allConsts : Array Name := usedConsts ++ e.getUsedConstants
  for ex in extraExprs do
    allConsts := allConsts ++ ex.getUsedConstants
  for c in allConsts do
    if let some entry := findByDecl? env c then
      if entry.kind == .definition && c != `Distill.Set then
        return some (c, entry.phrase)
  -- 2. Check typeclass projections (mapping `SDiff.sdiff`, `EmptyCollection.emptyCollection`,
  --    `HasSubset.Subset`, `Inter.inter`, `Union.union` via registered definitions or fallback)
  let findRegisteredByPhrase (ph : String) : Option (Name × String) :=
    (findByPhrase? env ph).map fun entry => (entry.declName, entry.phrase)
  if allConsts.contains `SDiff.sdiff then
    if let some r := findRegisteredByPhrase "difference" then return some r
  if allConsts.contains `EmptyCollection.emptyCollection then
    if let some r := findRegisteredByPhrase "empty set" then return some r
  if e.isAppOf `HasSubset.Subset || allConsts.contains `HasSubset.Subset then
    if let some r := findRegisteredByPhrase "subset" then return some r
  if e.isAppOf `Inter.inter || allConsts.contains `Inter.inter then
    if let some r := findRegisteredByPhrase "intersection" then return some r
  if e.isAppOf `Union.union || allConsts.contains `Union.union then
    if let some r := findRegisteredByPhrase "union" then return some r
  return none

/-- Enrich an English-authored step's text with hoverable definition/theorem atoms when the step
cites `by the definition of <phrase>` or `by <phrase>`. -/
private def renderEnglishStepRichText (raw : String) : MetaM RichText := do
  let env ← getEnv
  let marker := "definition of "
  match raw.splitOn marker with
  | [before, after] =>
    -- Extract the phrase up to `,` or `.`
    let stopChars : List Char := [',', '.']
    let afterChars := after.toList
    let phraseChars := afterChars.takeWhile (fun c => !stopChars.contains c)
    let restChars := afterChars.drop phraseChars.length
    let phrase := (String.ofList phraseChars).trimAscii.toString
    let rest := String.ofList restChars
    if let some entry := findByPhrase? env phrase then
      let atom ← defAtomText entry.declName phrase
      return #[.text (before ++ marker)] ++ atom ++ #[.text rest]
    else
      return #[.text raw]
  | _ => return #[.text raw]

/-- Render recorded `ImplicitDetail` automation steps as expandable `InteractiveStep`s. -/
def renderImplicitDetails (parentId : String) (span : RpcSpan) (details : Array ImplicitDetail) :
    Array InteractiveStep :=
  details.mapIdx fun i d => {
    id := s!"{parentId}:detail:{i}"
    anchorHash := computeAnchorHash d.kind d.summary d.leanTactic
    kind := d.kind
    text := #[.text d.summary, .text " (", .code d.leanTactic, .text ")"]
    leanSpans := #[span]
    tactic? := some d.leanTactic
    sourceMode := .lean
    leanSource? := some d.leanTactic
    hasExpansion := false
  }

partial def renderStep (declName : Name) (step : ExtractedStep) (pathPrefix : List Nat := []) : IO InteractiveStep := do
  let env := step.ctx.env
  let path := pathPrefix ++ [step.idx]
  let stepId := makeDocumentId (toString declName) path
  let renderedChildren ← step.children.mapM fun c => renderStep declName c path
  let hasExp := !renderedChildren.isEmpty || !step.implicitDetails.isEmpty
  let goalBeforeMVar? := step.goalsBefore.head?
  let goalBeforeDecl? := goalBeforeMVar?.bind step.mctxBefore.findDecl?
  let goalAfterDecl? := step.goalsAfter.head?.bind step.mctxAfter.findDecl?
  let lctxBefore := goalBeforeDecl?.map (·.lctx) |>.getD {}
  let lctxAfter := goalAfterDecl?.map (·.lctx) |>.getD lctxBefore

  let ciBefore := { step.ctx with mctx := step.mctxBefore }
  let ciAfter := { step.ctx with mctx := step.mctxAfter }

  let goalFingerprint ←
    match goalBeforeDecl? with
    | some md =>
      try ciBefore.runMetaM md.lctx (ppExprClean md.type) catch _ => pure step.rawSource
    | none => pure step.rawSource

  -- Handle collapsible branch containers (`·`, `case`, `case'`)
  if isBranchContainerKind step.stxKind then
    let uiText ← match goalBeforeDecl? with
      | some md =>
        ciBefore.runMetaM md.lctx do
          let tgtStr ← ppExprClean md.type
          let tagStr := if md.userName.isAnonymous then "" else s!" ({md.userName})"
          return #[.text s!"Subgoal{tagStr}: prove ", .math tgtStr, .text "."]
      | none => pure #[.text "Subgoal branch."]
    let anchor := computeAnchorHash "branch" step.rawSource goalFingerprint
    return {
      id := stepId
      anchorHash := anchor
      kind := "branch"
      text := uiText
      leanSpans := #[step.span]
      tactic? := some ((step.rawSource.splitOn "\n").headD step.rawSource)
      sourceMode := .lean
      englishSource? := none
      leanSource? := some step.rawSource
      children := renderedChildren
      hasExpansion := hasExp
    }

  -- Handle English-authored steps directly (preserving user prose + hoverable atoms + regular Lean tactic)
  if step.sourceMode == .english then
    let introduced := newlyIntroducedDecls lctxBefore lctxAfter
    let introOnly := introduced.filter (·.value?.isNone)
    let haveDecls := introduced.filter (·.value?.isSome)
    let isCleanExpr (s : String) : Bool :=
      s.length ≤ 72 &&
      (s.splitOn "Lean.Grind").length == 1 &&
      (s.splitOn "_distill_cite").length == 1 &&
      (s.splitOn "Classical.").length == 1
    let unfoldPrefix : String :=
      match (step.implicitDetails.filter (·.kind == "unfold"))[0]? with
      | some u => s!"{u.leanTactic}; "
      | none => ""
    let mut leanParts : Array String := #[]
    for d in step.implicitDetails do
      if d.kind == "ext" || d.kind == "split" then
        leanParts := leanParts.push d.leanTactic
    let coreLean ←
      if step.stxKind == `Distill.English.dtShowBothInclusions then
        pure "apply Distill.Set.ext"
      else if step.goalsAfter.isEmpty then
        match step.assignedExpr? with
        | some e =>
          try
            let eStr ← ciAfter.runMetaM lctxBefore (ppExprClean e)
            if isCleanExpr eStr then pure s!"exact {eStr}"
            else pure s!"{unfoldPrefix}grind"
          catch _ => pure s!"{unfoldPrefix}grind"
        | none => pure s!"{unfoldPrefix}grind"
      else if !haveDecls.isEmpty then
        let d := haveDecls.back!
        try
          let tyStr ← ciAfter.runMetaM lctxAfter (ppExprClean d.type)
          let nm := d.userName.eraseMacroScopes
          let rhs ← match d.value? with
            | some v =>
              let vStr ← ciAfter.runMetaM lctxBefore (ppExprClean v)
              if isCleanExpr vStr then pure vStr else pure s!"by {unfoldPrefix}grind"
            | none => pure s!"by {unfoldPrefix}grind"
          pure s!"have {nm} : {tyStr} := {rhs}"
        catch _ => pure s!"{unfoldPrefix}grind"
      else if !introOnly.isEmpty then
        let names := introOnly.map (fun d => toString d.userName.eraseMacroScopes)
        pure s!"intro {String.intercalate " " names.toList}"
      else if let some mdAfter := goalAfterDecl? then
        let changed ← match goalBeforeDecl? with
          | some mdBefore =>
            try
              let bStr ← ciBefore.runMetaM mdBefore.lctx (ppExprClean mdBefore.type)
              let aStr ← ciAfter.runMetaM mdAfter.lctx (ppExprClean mdAfter.type)
              pure (bStr != aStr)
            catch _ => pure true
          | none => pure true
        if changed then
          try
            let targetAfter ← ciAfter.runMetaM mdAfter.lctx (ppExprClean mdAfter.type)
            pure s!"change {targetAfter}"
          catch _ => pure "skip"
        else if !leanParts.isEmpty then pure ""
        else pure "skip"
      else if !leanParts.isEmpty then pure ""
      else pure "skip"
    if !coreLean.isEmpty && !leanParts.contains coreLean then
      leanParts := leanParts.push coreLean
    let leanEquiv := String.intercalate "; " leanParts.toList
    let isIntroStep := !introOnly.isEmpty && haveDecls.isEmpty && !step.goalsAfter.isEmpty
    let uiText ← try ciBefore.runMetaM lctxBefore (renderEnglishStepRichText step.rawSource)
                 catch _ => pure #[.text step.rawSource]
    let kind := if step.goalsAfter.isEmpty then "close" else if isIntroStep then "intro" else if !haveDecls.isEmpty then "have" else "step"
    let anchor := computeAnchorHash kind step.rawSource goalFingerprint
    return {
      id := stepId
      anchorHash := anchor
      kind
      text := uiText
      leanSpans := #[step.span]
      originRelation := "1:1"
      nodeIds := #[step.idx]
      tactic? := some step.rawSource
      sourceMode := .english
      englishSource? := some step.rawSource
      leanSource? := if leanEquiv.isEmpty then none else some leanEquiv
      children := #[]
      hasExpansion := !step.implicitDetails.isEmpty
    }

  -- Lean-authored step: inspect semantic effect (intro, have, exact, ext, sorry, etc.)
  let raw := step.rawSource
  if step.hasSorry then
    let anchor := computeAnchorHash "gap" "sorry" goalFingerprint
    return {
      id := stepId
      anchorHash := anchor
      kind := "gap"
      text := #[.text "Proof omitted (", .code "sorry", .text ")."]
      leanSpans := #[step.span]
      tactic? := some raw
      sourceMode := .lean
      englishSource? := some "sorry"
      leanSource? := some raw
    }

  let introduced := newlyIntroducedDecls lctxBefore lctxAfter

  -- Case 1: `intro ...`
  if raw.startsWith "intro " || raw == "intro" || raw.startsWith "rintro " then
    let (uiText, engSrc) ← ciAfter.runMetaM lctxAfter do
      let mut varNames : Array String := #[]
      let mut propStrs : Array String := #[]
      for d in introduced do
        let nm := toString d.userName.eraseMacroScopes
        if ← isProp d.type then
          propStrs := propStrs.push (← ppExprClean d.type)
        else
          varNames := varNames.push nm
      if varNames.size == 1 && propStrs.size == 1 && propStrs[0]!.startsWith s!"{varNames[0]!} ∈ " then
        let memStr := propStrs[0]!
        return (#[.text "Let ", .math memStr, .text "."], s!"Let {memStr}.")
      else if !varNames.isEmpty && !propStrs.isEmpty then
        let vList := formatEnglishList varNames.toList
        let pList := formatEnglishList propStrs.toList
        let varLines := String.intercalate "\n" (varNames.toList.map fun v => s!"Let {v}.")
        return (
          #[.text "Let ", .math vList, .text " and suppose that ", .math pList, .text "."],
          s!"{varLines}\nSuppose that {pList}."
        )
      else if !varNames.isEmpty then
        let vList := formatEnglishList varNames.toList
        let varLines := String.intercalate "\n" (varNames.toList.map fun v => s!"Let {v}.")
        return (#[.text "Let ", .math vList, .text "."], varLines)
      else if !propStrs.isEmpty then
        let pList := formatEnglishList propStrs.toList
        return (#[.text "Suppose that ", .math pList, .text "."], s!"Suppose that {pList}.")
      else
        return (#[.text "Introduce the goal variables."], raw)
    let anchor := computeAnchorHash "intro" engSrc goalFingerprint
    return {
      id := stepId
      anchorHash := anchor
      kind := "intro"
      text := uiText
      leanSpans := #[step.span]
      tactic? := some raw
      sourceMode := .lean
      englishSource? := some engSrc
      leanSource? := some raw
    }

  -- Case 2: `have h : P := proof` (forward derivation)
  if raw.startsWith "have " then
    let (uiText, engSrc) ← ciAfter.runMetaM lctxAfter do
      match introduced.back? with
      | some d =>
        let claimStr ← ppExprClean d.type
        let mut citedProps : Array String := #[]
        let mut citedTypes : Array Expr := #[]
        let mut citedThm? : Option (Name × String) := none
        let proofTerm? : Option Expr :=
          d.value? <|> (step.assignedExpr?.bind fun ae =>
            let ae := ae.consumeMData
            if ae.isLet then some ae.letValue!
            else if ae.isApp then
              match ae.getAppArgs.find? (fun a => !a.isMVar && !a.isLambda) with
              | some a => some a
              | none => some ae
            else some ae)
        if let some val := proofTerm? then
          let fvSet := (Lean.collectFVars {} val).fvarSet
          for ld in lctxBefore.decls.toList.filterMap id do
            if !ld.isImplementationDetail && fvSet.contains ld.fvarId then
              if ← isProp ld.type then
                citedProps := citedProps.push (← ppExprClean ld.type)
                citedTypes := citedTypes.push ld.type
          let isLogicHelper (c : Name) : Bool :=
            let s := toString c
            s.startsWith "And." || s.startsWith "Or." || s.startsWith "Eq." || s.startsWith "Iff." || s.startsWith "False."
          for c in val.getUsedConstants do
            if let some (.thmInfo _) := env.find? c then
              if citedThm?.isNone && !isLogicHelper c then
                let label := (findByDecl? env c).map (·.phrase) |>.getD (toString c)
                citedThm? := some (c, label)
        let concept? :=
          if citedThm?.isNone then inferConceptDecl? env d.type step.usedConstants citedTypes else none
        let mut ui : RichText := #[]
        let mut eng := ""
        if !citedProps.isEmpty then
          let factsUi := joinRichTextAnd (citedProps.toList.map fun p => #[.math p])
          let factsEng := formatEnglishList citedProps.toList
          ui := ui ++ #[.text "Because "] ++ factsUi ++ #[.text ", we have that ", .math claimStr]
          eng := s!"Because {factsEng}, we have that {claimStr}"
        else
          ui := ui ++ #[.text "We have that ", .math claimStr]
          eng := s!"We have that {claimStr}"
        if let some (thmName, label) := citedThm? then
          let atom ← thmAtomText thmName label
          ui := ui ++ #[.text " by "] ++ atom ++ #[.text "."]
          eng := eng ++ s!" by {label}."
        else if let some (defName, phrase) := concept? then
          let atom ← defAtomText defName phrase
          ui := ui ++ #[.text " by the definition of "] ++ atom ++ #[.text "."]
          eng := eng ++ s!" by the definition of {phrase}."
        else
          ui := ui ++ #[.text "."]
          eng := eng ++ "."
        return (ui, eng)
      | none =>
        return (#[.text "Establish intermediate claim (", .code raw, .text ")."], raw)
    let anchor := computeAnchorHash "have" engSrc goalFingerprint
    return {
      id := stepId
      anchorHash := anchor
      kind := "have"
      text := uiText
      leanSpans := #[step.span]
      tactic? := some raw
      sourceMode := .lean
      englishSource? := some engSrc
      leanSource? := some raw
    }

  -- Case 3: `ext` (set extensionality split)
  let firstLine := ((raw.splitOn "\n").headD raw).trimAscii.toString
  if firstLine == "ext" || firstLine.startsWith "ext " || firstLine.startsWith "apply Set.ext" || firstLine.startsWith "apply Distill.Set.ext" then
    let (uiText, engSrc) ← ciAfter.runMetaM lctxAfter do
      let extAtom ← thmAtomText `Distill.Set.ext "extensionality"
      let subgoals ← step.goalsAfter.mapM fun g =>
        match step.mctxAfter.findDecl? g with
        | some md => ppExprClean md.type
        | none => pure "?"
      if subgoals.length == 2 then
        let s1 := subgoals[0]!
        let s2 := subgoals[1]!
        return (
          #[.text "By "] ++ extAtom ++ #[.text ", we show both inclusions: ", .math s1, .text " and ", .math s2, .text "."],
          "We show both inclusions."
        )
      else
        return (#[.text "By "] ++ extAtom ++ #[.text ", we apply extensionality."], "We show both inclusions.")
    let anchor := computeAnchorHash "split" engSrc goalFingerprint
    return {
      id := stepId
      anchorHash := anchor
      kind := "split"
      text := uiText
      leanSpans := #[step.span]
      tactic? := some raw
      sourceMode := .lean
      englishSource? := some engSrc
      leanSource? := some raw
    }

  -- Case 4: Non-closing structural Lean tactics (`constructor`, `left`, `right`, `rw`, `simp`, `apply`, etc.)
  -- Do NOT emit a bogus `Therefore, <target>.` conversion when the tactic leaves open goals!
  let closedMainGoal := step.goalsAfter.length < step.goalsBefore.length
  if !closedMainGoal && !step.goalsAfter.isEmpty then
    let uiText : RichText := #[.text "Apply ", .code raw, .text "."]
    let anchor := computeAnchorHash "step" raw goalFingerprint
    return {
      id := stepId
      anchorHash := anchor
      kind := "step"
      text := uiText
      leanSpans := #[step.span]
      tactic? := some raw
      sourceMode := .lean
      englishSource? := none
      leanSource? := some raw
    }

  -- Case 5: Goal-closing step (`exact ...`, `rfl`, `grind`, etc.)
  let (uiText, engSrc) ← ciBefore.runMetaM lctxBefore do
    let targetStr ← match goalBeforeDecl? with
      | some md => ppExprClean md.type
      | none => pure ""
    let mut citedProps : Array String := #[]
    let mut citedTypes : Array Expr := #[]
    let mut citedThm? : Option (Name × String) := none
    if let some val := step.assignedExpr? then
      let fvSet := (Lean.collectFVars {} val).fvarSet
      for ld in lctxBefore.decls.toList.filterMap id do
        if !ld.isImplementationDetail && fvSet.contains ld.fvarId then
          if ← isProp ld.type then
            citedProps := citedProps.push (← ppExprClean ld.type)
            citedTypes := citedTypes.push ld.type
      let isLogicHelper (c : Name) : Bool :=
        let s := toString c
        s.startsWith "And." || s.startsWith "Or." || s.startsWith "Eq." || s.startsWith "Iff." || s.startsWith "False."
      for c in val.getUsedConstants do
        if let some (.thmInfo _) := env.find? c then
          if citedThm?.isNone && c != declName && !isLogicHelper c then
            let label := (findByDecl? env c).map (·.phrase) |>.getD (toString c)
            citedThm? := some (c, label)
    let concept? :=
      match goalBeforeDecl? with
      | some md =>
        if citedThm?.isNone then inferConceptDecl? env md.type step.usedConstants citedTypes else none
      | none => none
    let mut ui : RichText := #[]
    let mut eng := ""
    if !citedProps.isEmpty then
      let factsUi := joinRichTextAnd (citedProps.toList.map fun p => #[.math p])
      let factsEng := formatEnglishList citedProps.toList
      ui := ui ++ #[.text "Since "] ++ factsUi ++ #[.text ", ", .math targetStr]
      eng := s!"Since {factsEng}, {targetStr}"
    else
      ui := ui ++ #[.text "Therefore, ", .math targetStr]
      eng := s!"Therefore, {targetStr}"
    if let some (thmName, label) := citedThm? then
      let atom ← thmAtomText thmName label
      ui := ui ++ #[.text " by "] ++ atom ++ #[.text "."]
      eng := eng ++ s!" by {label}."
    else if let some (defName, phrase) := concept? then
      let atom ← defAtomText defName phrase
      ui := ui ++ #[.text " by the definition of "] ++ atom ++ #[.text "."]
      eng := eng ++ s!" by the definition of {phrase}."
    else
      ui := ui ++ #[.text "."]
      eng := eng ++ "."
    return (ui, eng)
  let kind := if step.goalsAfter.isEmpty then "close" else "step"
  let anchor := computeAnchorHash kind engSrc goalFingerprint
  return {
    id := stepId
    anchorHash := anchor
    kind
    text := uiText
    leanSpans := #[step.span]
    tactic? := some raw
    sourceMode := .lean
    englishSource? := some engSrc
    leanSource? := some raw
  }

/-- Render a grouped list of same-type variables in natural English (e.g. `$A$, $B$, and $C$ are sets`). -/
private def renderEnglishVarGroup (names : Array String) (ty : Expr) (tyStr : String) : MetaM RichText := do
  let env ← getEnv
  let ty ← instantiateMVars ty
  let varsMath := joinRichTextAnd (names.toList.map fun v => #[.math v])
  let singular := names.size == 1
  if ty.isAppOf `Distill.Set then
    let noun := if singular then "set" else "sets"
    let atom ← defAtomText `Distill.Set noun
    let verb := if singular then " is a " else " are "
    return varsMath ++ #[.text verb] ++ atom
  else if ty.isProp then
    let phrase := if singular then " is a proposition" else " are propositions"
    return varsMath ++ #[.text phrase]
  else if ty.isConstOf ``Nat then
    let phrase := if singular then " is a natural number" else " are natural numbers"
    return varsMath ++ #[.text phrase]
  else if ty.isConstOf ``Int then
    let phrase := if singular then " is an integer" else " are integers"
    return varsMath ++ #[.text phrase]
  else if ty.isArrow then
    let verb := if singular then " is a function " else " are functions "
    return varsMath ++ #[.text verb, .math tyStr]
  else
    let headName := ty.getAppFn.constName?
    if let some c := headName then
      if let some entry := findByDecl? env c then
        let noun := if singular then entry.phrase else s!"{entry.phrase}s"
        let atom ← defAtomText c noun
        let verb := if singular then " is a " else " are "
        return varsMath ++ #[.text verb] ++ atom
    return varsMath ++ #[.text " : ", .math tyStr]

/-- Render a single `MVarId` goal state into a structured Lean + English `GoalContext`.
Hides implicit sort/typeclass parameters and carrier-typed variables already introduced by a
membership hypothesis (`x ∈ S`), and merges same-type variables (e.g. `A, B, and C are sets`). -/
def renderGoalContext (ci : ContextInfo) (mctx : MetavarContext) (g : MVarId) : IO (Option GoalContext) := do
  let some md := mctx.findDecl? g | return none
  let ci := { ci with mctx }
  try
    let gc ← ci.runMetaM md.lctx do
      let decls := md.lctx.decls.toList.filterMap id |>.filter (fun ld =>
        !ld.isImplementationDetail && !(toString ld.userName.eraseMacroScopes).startsWith "_distill_cite")
      let mut hyps : Array HypContext := #[]
      let mut sortFVars : Std.HashSet FVarId := {}
      let mut propDecls : Array (String × String × Expr) := #[]
      let mut objDecls : Array (FVarId × String × String × Expr × Option String) := #[]
      for ld in decls do
        let nm := toString ld.userName.eraseMacroScopes
        let ty ← instantiateMVars ld.type
        let tyStr ← ppExprClean ty
        let isP ← isProp ty
        let valStr? ← match ld.value? with
          | some v => some <$> ppExprClean v
          | none => pure none
        let engFallback : RichText :=
          if isP then #[.math tyStr]
          else #[.math s!"{nm} : {tyStr}"]
        hyps := hyps.push { name := nm, leanType := tyStr, english := engFallback, isProp := isP, value? := valStr? }
        if ty.isSort then
          sortFVars := sortFVars.insert ld.fvarId
        else if isP then
          propDecls := propDecls.push (nm, tyStr, ty)
        else
          let isInst := (← try isClass? ty catch _ => pure none).isSome
          if !isInst then
            objDecls := objDecls.push (ld.fvarId, nm, tyStr, ty, valStr?)

      -- Identify carrier-typed variables (`x : α` where `α : Type ...`) already introduced by `x ∈ S`
      let mut memMergedVars : Std.HashMap String String := {} -- varName -> first prop hyp name
      for (_, nm, _, ty, valStr?) in objDecls do
        if valStr?.isNone then
          let isImplicitCarrier := match ty with
            | .fvar fv => sortFVars.contains fv
            | _ => false
          if isImplicitCarrier then
            let memPrefix := s!"{nm} ∈ "
            if let some (hNm, _, _) := propDecls.find? (fun (_, pStr, _) => pStr.startsWith memPrefix) then
              memMergedVars := memMergedVars.insert nm hNm

      -- Merge non-Prop objects by type string (preserving first-seen order)
      let mut groupOrder : Array String := #[]
      let mut groupNames : Std.HashMap String (Array String) := {}
      let mut groupTypes : Std.HashMap String Expr := {}
      let mut valuedObjs : Array (String × String) := #[]
      for (_, nm, tyStr, ty, valStr?) in objDecls do
        if memMergedVars.contains nm then
          continue
        match valStr? with
        | some vStr =>
          valuedObjs := valuedObjs.push (nm, vStr)
        | none =>
          if !groupNames.contains tyStr then
            groupOrder := groupOrder.push tyStr
            groupTypes := groupTypes.insert tyStr ty
          let prev := groupNames.getD tyStr #[]
          groupNames := groupNames.insert tyStr (prev.push nm)

      let mut engItems : Array EnglishContextItem := #[]
      let mut idx : Nat := 0
      for tyStr in groupOrder do
        let names := groupNames.getD tyStr #[]
        if let some ty := groupTypes[tyStr]? then
          let text ← renderEnglishVarGroup names ty tyStr
          engItems := engItems.push {
            id := s!"obj-{idx}"
            text
            isProp := false
            leanNames := names
          }
          idx := idx + 1
      for (nm, vStr) in valuedObjs do
        engItems := engItems.push {
          id := s!"let-{idx}"
          text := #[.math s!"{nm} = {vStr}"]
          isProp := false
          leanNames := #[nm]
        }
        idx := idx + 1
      for (hNm, pStr, _) in propDecls do
        let mut linked : Array String := #[hNm]
        for (vNm, ownerHyp) in memMergedVars.toList do
          if ownerHyp == hNm then
            linked := linked.push vNm
        engItems := engItems.push {
          id := s!"hyp-{idx}"
          text := #[.math pStr]
          isProp := true
          leanNames := linked
        }
        idx := idx + 1

      let targetStr ← ppExprClean md.type
      let targetEng : RichText := #[.math targetStr]
      let summary : RichText := #[.text "Goal: ", .math targetStr]
      return {
        tag := if md.userName.isAnonymous then "" else toString md.userName
        hypotheses := hyps
        englishItems := engItems
        targetLean := targetStr
        targetEnglish := targetEng
        englishSummary := summary
      }
    return some gc
  catch _ =>
    return none

end Distill.Informalize
