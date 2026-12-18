import Lean
import Distill.Core.Registry
import Distill.Core.Document
import Distill.Core.Invariants
import Distill.Informalize.Extract

/-!
# Distill.Informalize.Render

Registry-driven dual-output renderer:
1. Rich UI `RichText` with hoverable semantic `atom` nodes (`definition`, `theorem`, `hypothesis`,
   `variable`, `tactic`) and full `def` bodies on definition hover.
2. Canonical formalizable `Distill.English` source (`englishSource?`) AND canonical Lean tactic
   source (`leanSource?`) for bidirectional per-step conversion and round-trip verification.
3. Structured `GoalContext` rendering for `Distill.goalAt`.
-/

namespace Distill.Informalize

open Lean Meta Elab Distill.Core

/-- Pretty-print an `Expr` to a clean single-line math string using Lean's native delaborator. -/
def ppExprClean (e : Expr) : MetaM String := do
  let fmt ← withOptions (fun o => o.setBool `pp.unicode.fun true) do
    ppExpr e
  let s := (fmt.pretty 1000).replace "\n" " "
  -- Collapse repeated spaces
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
2. Canonical `Distill.English` statement lines (`Let ... be sets.\nSuppose that ... .\nThen ... .`) -/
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
        -- Universe/element type parameter `{α : Type u}`: implicit in English prose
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
    -- 1. Variable introductions
    if !setVars.isEmpty then
      let noun := if setVars.size == 1 then "a set" else "sets"
      let engNoun := "sets"
      let varsMath := joinRichTextAnd (setVars.toList.map fun v => #[.math v])
      let setAtom ← defAtomText `Distill.Set noun
      uiParts := uiParts ++ #[.text "Let "] ++ varsMath ++ #[.text " be "] ++ setAtom ++ #[.text "."]
      engLines := engLines.push s!"  Let {formatEnglishList setVars.toList} be {engNoun}."
    for (nm, tyStr) in otherVars do
      if !uiParts.isEmpty then uiParts := uiParts ++ #[.text " "]
      uiParts := uiParts ++ #[.text "Let ", .math s!"{nm} : {tyStr}", .text "."]
      engLines := engLines.push s!"  Let {nm} : {tyStr}."
    -- 2. Hypotheses
    if !hyps.isEmpty then
      if !uiParts.isEmpty then uiParts := uiParts ++ #[.text " "]
      let hypsMath := joinRichTextAnd (hyps.toList.map fun h => #[.math h])
      uiParts := uiParts ++ #[.text "Suppose that "] ++ hypsMath ++ #[.text "."]
      engLines := engLines.push s!"  Suppose that {formatEnglishList hyps.toList}."
    -- 3. Conclusion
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

/-- Infer the most relevant Distill concept (`subset`, `intersection`, `union`, `extensionality`)
from a goal/claim expression or used constants. -/
private def inferConceptDecl? (env : Environment) (e : Expr) (usedConsts : Array Name) : Option (Name × String) :=
  let check (c : Name) : Option (Name × String) :=
    if usedConsts.contains c then
      (findByDecl? env c).map fun entry => (c, entry.phrase)
    else none
  check `Distill.Set.ext <|>
  check `Distill.Set.Intersection <|>
  check `Distill.Set.Union <|>
  check `Distill.Set.Subset <|>
  (if e.isAppOf `HasSubset.Subset || e.isAppOf `Distill.Set.Subset then some (`Distill.Set.Subset, "subset")
   else if e.isAppOf `Inter.inter || e.isAppOf `Distill.Set.Intersection then some (`Distill.Set.Intersection, "intersection")
   else if e.isAppOf `Union.union || e.isAppOf `Distill.Set.Union then some (`Distill.Set.Union, "union")
   else none)

/-- Render a single `ExtractedStep` into an `InteractiveStep` with:
- rich UI `RichText` (with hoverable atoms)
- canonical `englishSource?` (formalizable `Distill.English` tactic)
- canonical `leanSource?` (formalizable Lean tactic)
- deterministic `anchorHash` (Condition 5). -/
def renderStep (declName : Name) (step : ExtractedStep) : IO InteractiveStep := do
  let env := step.ctx.env
  let stepId := makeDocumentId (toString declName) [step.idx]
  -- Determine goal type before step for anchor fingerprint & semantics
  let goalBeforeMVar? := step.goalsBefore.head?
  let goalBeforeDecl? := goalBeforeMVar?.bind step.mctxBefore.findDecl?
  let goalAfterDecl? := step.goalsAfter.head?.bind step.mctxAfter.findDecl?
  let lctxBefore := goalBeforeDecl?.map (·.lctx) |>.getD {}
  let lctxAfter := goalAfterDecl?.map (·.lctx) |>.getD lctxBefore

  -- Run rendering inside MetaM with `mctxBefore` / `lctxBefore`
  let ciBefore := { step.ctx with mctx := step.mctxBefore }
  let ciAfter := { step.ctx with mctx := step.mctxAfter }

  let goalFingerprint ←
    match goalBeforeDecl? with
    | some md =>
      try ciBefore.runMetaM md.lctx (ppExprClean md.type) catch _ => pure step.rawSource
    | none => pure step.rawSource

  -- Handle English-authored steps directly (preserving user prose + computing Lean equivalent)
  if step.sourceMode == .english then
    let leanEquiv? ←
      if step.stxKind == `Distill.English.dtLetMem then
        let introduced := newlyIntroducedDecls lctxBefore lctxAfter
        let names := introduced.map (fun d => toString d.userName.eraseMacroScopes)
        pure (some s!"intro {String.intercalate " " names.toList}")
      else if step.stxKind == `Distill.English.dtLetVar then
        let introduced := newlyIntroducedDecls lctxBefore lctxAfter
        let names := introduced.map (fun d => toString d.userName.eraseMacroScopes)
        pure (some s!"intro {String.intercalate " " names.toList}")
      else if step.stxKind == `Distill.English.dtBySuffices || step.stxKind == `Distill.English.dtSuffices then
        pure (some "change _")
      else if step.goalsAfter.isEmpty then
        match step.assignedExpr? with
        | some e =>
          try
            let eStr ← ciAfter.runMetaM lctxBefore (ppExprClean e)
            pure (some s!"exact {eStr}")
          catch _ => pure (some "grind")
        | none => pure (some "grind")
      else
        let introduced := newlyIntroducedDecls lctxBefore lctxAfter
        match introduced.back? with
        | some d =>
          try
            let tyStr ← ciAfter.runMetaM lctxAfter (ppExprClean d.type)
            pure (some s!"have {d.userName.eraseMacroScopes} : {tyStr} := by grind")
          catch _ => pure none
        | none => pure none
    let kind := if step.goalsAfter.isEmpty then "close" else "step"
    let anchor := computeAnchorHash kind step.rawSource goalFingerprint
    return {
      id := stepId
      anchorHash := anchor
      kind
      text := #[.text step.rawSource]
      leanSpans := #[step.span]
      originRelation := "1:1"
      nodeIds := #[step.idx]
      tactic? := some step.rawSource
      sourceMode := .english
      englishSource? := some step.rawSource
      leanSource? := leanEquiv?
      children := #[]
      hasExpansion := false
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

  -- Case 1: `intro ...` (variable + membership introduction or implication assumption)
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
        return (
          #[.text "Let ", .math vList, .text " and suppose that ", .math pList, .text "."],
          s!"Let {vList}.\nSuppose that {pList}."
        )
      else if !varNames.isEmpty then
        let vList := formatEnglishList varNames.toList
        return (#[.text "Let ", .math vList, .text "."], s!"Let {vList}.")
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
        -- Collect cited local hypotheses and theorems from `d.value?`
        let mut citedProps : Array String := #[]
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
          let isLogicHelper (c : Name) : Bool :=
            let s := toString c
            s.startsWith "And." || s.startsWith "Or." || s.startsWith "Eq." || s.startsWith "Iff."
          for c in val.getUsedConstants do
            if let some (.thmInfo _) := env.find? c then
              if citedThm?.isNone && !isLogicHelper c then
                let label := (findByDecl? env c).map (·.phrase) |>.getD (toString c)
                citedThm? := some (c, label)
        let concept? :=
          if citedThm?.isNone then inferConceptDecl? env d.type step.usedConstants else none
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
  if raw == "ext" || raw.startsWith "ext " then
    let (uiText, engSrc) ← ciBefore.runMetaM lctxBefore do
      let extAtom ← thmAtomText `Distill.Set.ext "extensionality"
      let subgoals ← step.goalsAfter.mapM fun g =>
        match step.mctxAfter.findDecl? g with
        | some md => ppExprClean md.type
        | none => pure "?"
      if subgoals.length == 2 then
        let s1 := subgoals[0]!
        let s2 := subgoals[1]!
        return (
          #[.text "By "] ++ extAtom ++ #[.text ", it suffices to show that ", .math s1, .text " and ", .math s2, .text "."],
          s!"By extensionality, it suffices to show that {s1} and {s2}."
        )
      else
        return (#[.text "By "] ++ extAtom ++ #[.text ", we apply extensionality."], "ext")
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

  -- Case 4: Goal-closing step (`exact ...`, `apply ...`, `rfl`, etc.)
  let (uiText, engSrc) ← ciBefore.runMetaM lctxBefore do
    let targetStr ← match goalBeforeDecl? with
      | some md => ppExprClean md.type
      | none => pure ""
    let mut citedProps : Array String := #[]
    let mut citedThm? : Option (Name × String) := none
    if let some val := step.assignedExpr? then
      let fvSet := (Lean.collectFVars {} val).fvarSet
      for ld in lctxBefore.decls.toList.filterMap id do
        if !ld.isImplementationDetail && fvSet.contains ld.fvarId then
          if ← isProp ld.type then
            citedProps := citedProps.push (← ppExprClean ld.type)
      let isLogicHelper (c : Name) : Bool :=
        let s := toString c
        s.startsWith "And." || s.startsWith "Or." || s.startsWith "Eq." || s.startsWith "Iff."
      for c in val.getUsedConstants do
        if let some (.thmInfo _) := env.find? c then
          if citedThm?.isNone && c != declName && !isLogicHelper c then
            let label := (findByDecl? env c).map (·.phrase) |>.getD (toString c)
            citedThm? := some (c, label)
    let concept? :=
      match goalBeforeDecl? with
      | some md =>
        if citedThm?.isNone then inferConceptDecl? env md.type step.usedConstants else none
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

/-- Render a single `MVarId` goal state into a structured Lean + English `GoalContext`. -/
def renderGoalContext (ci : ContextInfo) (mctx : MetavarContext) (g : MVarId) : IO (Option GoalContext) := do
  let some md := mctx.findDecl? g | return none
  let ci := { ci with mctx }
  try
    let gc ← ci.runMetaM md.lctx do
      let mut hyps : Array HypContext := #[]
      let mut engItems : Array EnglishContextItem := #[]
      for ld in md.lctx.decls.toList.filterMap id do
        if !ld.isImplementationDetail then
          let nm := toString ld.userName.eraseMacroScopes
          let tyStr ← ppExprClean ld.type
          let isP ← isProp ld.type
          let valStr? ← match ld.value? with
            | some v => some <$> ppExprClean v
            | none => pure none
          let engText : RichText :=
            if isP then #[.math tyStr]
            else #[.math s!"{nm} : {tyStr}"]
          hyps := hyps.push { name := nm, leanType := tyStr, english := engText, isProp := isP, value? := valStr? }
          engItems := engItems.push { id := nm, text := engText, isProp := isP, leanNames := #[nm] }
      let targetStr ← ppExprClean md.type
      let targetEng : RichText := #[.math targetStr]
      let summary : RichText := #[.text "Goal: ", .math targetStr]
      return {
        tag := toString md.userName.eraseMacroScopes
        hypotheses := hyps
        englishItems := engItems
        targetLean := targetStr
        targetEnglish := targetEng
        englishSummary := summary
      }
    return some gc
  catch _ => return none

end Distill.Informalize
