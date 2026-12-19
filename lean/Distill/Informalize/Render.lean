import Lean
import Distill.Core.Registry
import Distill.Core.Document
import Distill.Core.Invariants
import Distill.Informalize.Extract
import Distill.Informalize.Plan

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

/-- Build a hoverable variable/symbol atom `RichText`. -/
def varAtomText (varName : String) (tyStr : String) : RichText :=
  let info : AtomInfo := {
    kind := .variable
    title := varName
    summary? := some s!"Symbol `{varName}` of type `${tyStr}$`"
    leanSignature? := some s!"{varName} : {tyStr}"
  }
  #[.atom info #[.math varName]]

/-- Build a hoverable hypothesis atom `RichText`. -/
def hypAtomText (propStr : String) (hypName? : Option String := none) : RichText :=
  let info : AtomInfo := {
    kind := .hypothesis
    title := hypName?.getD "hypothesis"
    summary? := some s!"Hypothesis: `${propStr}$`"
    leanSignature? := some (match hypName? with | some h => s!"{h} : {propStr}" | none => propStr)
  }
  #[.atom info #[.math propStr]]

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
    let mut namedGroups : Array (Name × String × Array String) := #[]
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
      else
        let regType? := ty.getAppFn.constName?.bind (findByDecl? env)
        match regType? with
        | some entry =>
          match namedGroups.findIdx? (fun g => g.1 == entry.declName) with
          | some idx =>
            let (dn, ph, vs) := namedGroups[idx]!
            namedGroups := namedGroups.set! idx (dn, ph, vs.push nm)
          | none =>
            namedGroups := namedGroups.push (entry.declName, entry.phrase, #[nm])
        | none =>
          let tyStr ← ppExprClean ty
          otherVars := otherVars.push (nm, tyStr)
    let bodyStr ← ppExprClean body
    let mut uiParts : RichText := #[]
    let mut engLines : Array String := #[]
    for (declNm, phrase, vars) in namedGroups do
      if !uiParts.isEmpty then uiParts := uiParts ++ #[.text " "]
      let plural :=
        if phrase.endsWith "s" || phrase.endsWith "x" || phrase.endsWith "ch" || phrase.endsWith "sh" then
          s!"{phrase}es"
        else if phrase.endsWith "y" && phrase.length >= 2 then
          let stem := (phrase.dropEnd 1).toString
          if stem.endsWith "a" || stem.endsWith "e" || stem.endsWith "i" || stem.endsWith "o" || stem.endsWith "u" then
            s!"{phrase}s"
          else
            s!"{stem}ies"
        else
          s!"{phrase}s"
      let noun := if vars.size == 1 then s!"a {phrase}" else plural
      let tyLabel := (declNm.getString!).capitalize
      let varsMath := joinRichTextAnd (vars.toList.map fun v => varAtomText v tyLabel)
      let typeAtom ← defAtomText declNm noun
      uiParts := uiParts ++ #[.text "Let "] ++ varsMath ++ #[.text " be "] ++ typeAtom ++ #[.text "."]
      engLines := engLines.push s!"  Let {formatEnglishList vars.toList} be {noun}."
    for (nm, tyStr) in otherVars do
      if !uiParts.isEmpty then uiParts := uiParts ++ #[.text " "]
      uiParts := uiParts ++ #[.text "Let ", .math s!"{nm} : {tyStr}", .text "."]
      engLines := engLines.push s!"  Let {nm} : {tyStr}."
    if !hyps.isEmpty then
      if !uiParts.isEmpty then uiParts := uiParts ++ #[.text " "]
      let hypsMath := joinRichTextAnd (hyps.toList.map fun h => hypAtomText h)
      uiParts := uiParts ++ #[.text "Suppose that "] ++ hypsMath ++ #[.text "."]
      engLines := engLines.push s!"  Suppose that {formatEnglishList hyps.toList}."
    if !uiParts.isEmpty then uiParts := uiParts ++ #[.text " "]
    uiParts := uiParts ++ #[.text "Then ", .math bodyStr, .text "."]
    engLines := engLines.push s!"  Then {bodyStr}."
    let fallbackTitle := (declName.getString!).replace "_" " "
    let title := (findByDecl? env declName).map (·.phrase) |>.getD fallbackTitle
    let engHeader := s!"distill theorem {title}\n" ++ String.intercalate "\n" engLines.toList
    return (uiParts, engHeader)

/-- Render a theorem's Lean signature as a regular Lean `theorem ... := by` header. -/
def renderLeanHeader (declName : Name) (declType : Expr) (title? : Option String := none) : MetaM String := do
  forallTelescope declType fun fvars body => do
    let mut binders : Array String := #[]
    for fv in fvars do
      let ldecl ← fv.fvarId!.getDecl
      let nm := toString ldecl.userName.eraseMacroScopes
      let ty ← instantiateMVars ldecl.type
      let tyStr ← ppExprClean ty
      if ty.isSort || ldecl.binderInfo.isImplicit then
        binders := binders.push s!"\{{nm} : {tyStr}}"
      else
        binders := binders.push s!"({nm} : {tyStr})"
    let bodyStr ← ppExprClean body
    let attrLine := match title? with
      | some t => s!"@[distill_name {t}]\n"
      | none => ""
    let binderStr := if binders.isEmpty then "" else " " ++ String.intercalate " " binders.toList
    return s!"{attrLine}theorem {declName}{binderStr} : {bodyStr} := by"

/-- Strip synthetic `_distill_cite_*` let-bindings and beta-redexes from a proof term so
synthesized Lean tactics reference real local hypotheses (e.g. `hCA x hx1`, `⟨h3, h4⟩`). -/
private partial def stripDistillCites (e : Expr) : Expr :=
  match e with
  | .letE n t v b _ =>
    let v' := stripDistillCites v
    if (toString n.eraseMacroScopes).startsWith "_distill_cite" then
      stripDistillCites (b.instantiate1 v')
    else
      .letE n (stripDistillCites t) v' (stripDistillCites b) false
  | .app f a =>
    let f' := stripDistillCites f
    let a' := stripDistillCites a
    match f' with
    | .lam n _ b _ =>
      if (toString n.eraseMacroScopes).startsWith "_distill_cite" then
        stripDistillCites (b.instantiate1 a')
      else
        .app f' a'
    | _ => .app f' a'
  | .mdata _ inner => stripDistillCites inner
  | .lam n t b bi => .lam n (stripDistillCites t) (stripDistillCites b) bi
  | _ => e

/-- Extract the proof value `v` from a `have`-generated assignment `((fun h : T => ?m) v)` or `let h : T := v; ?m`. -/
private partial def extractHaveValue (e : Expr) : Option Expr :=
  match stripDistillCites e with
  | .letE _ _ v _ _ => some v
  | .app (.lam _ _ _ _) v => some v
  | .app (.mvar _) v => some v
  | .mdata _ inner => extractHaveValue inner
  | _ => none

/-- Pretty-print a proof term cleanly for `exact ...` / `have ... := ...`, rendering `And.intro a b` as `⟨a, b⟩`. -/
private partial def formatCleanProofTerm (e : Expr) : MetaM String := do
  let e := stripDistillCites (← instantiateMVars e)
  if e.isAppOfArity ``And.intro 4 then
    let args := e.getAppArgs
    let aStr ← formatCleanProofTerm args[2]!
    let bStr ← formatCleanProofTerm args[3]!
    return s!"⟨{aStr}, {bStr}⟩"
  ppExprClean e

/-- Sandbox-verify a candidate Lean tactic string against `goalBefore` using Lean's real tactic elaborator.
Returns `true` only when Lean parses and elaborates the tactic with 0 errors (and closes the goal when `expectClosed := true`). -/
private def verifyLeanTactic (declName : Name) (ci : ContextInfo) (mctx : MetavarContext) (g : MVarId)
    (tacStr : String) (expectClosed : Bool) : IO Bool := do
  let some md := mctx.findDecl? g | return false
  let tacStr := tacStr.trimAscii.toString
  if tacStr.isEmpty then return false
  let ciBefore := { ci with mctx }
  try
    ciBefore.runMetaM md.lctx do
      Lean.withDeclNameForAuxNaming declName do
        let mut stxs : Array Syntax := #[]
        match Parser.runParserCategory (← getEnv) `tactic tacStr "<verify>" with
        | .ok stx => stxs := #[stx]
        | .error _ =>
          let pieces := (tacStr.splitOn ";").map (·.trimAscii.toString) |>.filter (!·.isEmpty)
          if pieces.isEmpty then return false
          for p in pieces do
            match Parser.runParserCategory (← getEnv) `tactic p "<verify>" with
            | .error _ => return false
            | .ok stx => stxs := stxs.push stx
        let prevErrs := (← getThe Core.State).messages.hasErrors
        let remaining ← (Elab.Tactic.run g (do
          for s in stxs do
            Elab.Tactic.evalTactic s)).run' {} {}
        if (← getThe Core.State).messages.hasErrors && !prevErrs then return false
        if expectClosed then return remaining.isEmpty
        return true
  catch _ =>
    return false

/-- Pick the first candidate Lean tactic that actually elaborates cleanly against `goalBefore`. -/
private def pickVerifiedLeanTactic (declName : Name) (ci : ContextInfo) (mctx : MetavarContext) (g? : Option MVarId)
    (candidates : Array String) (expectClosed : Bool) : IO (Option String) := do
  let some g := g? | return candidates[0]?
  for cand in candidates do
    let c := cand.trimAscii.toString
    if !c.isEmpty then
      if ← verifyLeanTactic declName ci mctx g c expectClosed then
        return some c
  return none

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
  -- 2. Reverse-lookup any notation/typeclass head registered via `@[distill_unfold]`
  if let .const head _ := e.getAppFn then
    if let some r := findDeclByUnfoldHead? env head then return some r
  for c in allConsts do
    if let some r := findDeclByUnfoldHead? env c then return some r
  return none

/-- Enrich an English-authored step's text with hoverable definition/theorem atoms when the step
cites `by the definition of <phrase>` or `by <phrase>`. -/
private def renderEnglishStepRichText (raw : String) : MetaM RichText := do
  let env ← getEnv
  let marker := "definition of "
  let parts := raw.splitOn marker
  if parts.length <= 1 then
    return #[.text raw]
  let mut out : RichText := #[.text parts.head!]
  let stopChars : List Char := [',', '.', ';']
  for seg in parts.tail! do
    out := out.push (.text marker)
    let segChars := seg.toList
    let phraseChars := segChars.takeWhile (fun c => !stopChars.contains c)
    let restChars := segChars.drop phraseChars.length
    let phrase := (String.ofList phraseChars).trimAscii.toString
    let rest := String.ofList restChars
    if let some entry := findByPhrase? env phrase then
      let atom ← defAtomText entry.declName phrase
      out := out ++ atom
    else
      out := out.push (.text phrase)
    if !rest.isEmpty then
      out := out.push (.text rest)
  return out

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

/-- Synthesize a kernel-verified Lean tactic equivalent for an English-authored `ExtractedStep`. -/
private def synthesizeVerifiedLeanForEnglish (declName : Name) (step : ExtractedStep) (isDefSuff : Bool) : IO (Option String) := do
  if isDefSuff then
    return none
  let ciAfter : ContextInfo := { step.ctx with mctx := step.mctxAfter }
  let goalBeforeMVar? := step.goalsBefore.head?
  let goalBeforeDecl? := goalBeforeMVar?.bind fun g => step.mctxBefore.findDecl? g
  let goalAfterDecl? := step.goalsAfter.head?.bind fun g => step.mctxAfter.findDecl? g
  let lctxBefore := goalBeforeDecl?.map (·.lctx) |>.getD {}
  let lctxAfter := goalAfterDecl?.map (·.lctx) |>.getD lctxBefore
  let introduced := newlyIntroducedDecls lctxBefore lctxAfter
  let targetUnchanged : Bool ←
    match goalBeforeDecl?, goalAfterDecl? with
    | some mdB, some mdA =>
      try
        ciAfter.runMetaM lctxAfter (isDefEq mdB.type mdA.type)
      catch _ => pure false
    | _, _ => pure false
  let haveDecls :=
    if targetUnchanged then introduced
    else introduced.filter (·.value?.isSome)
  let introOnly :=
    if targetUnchanged then #[]
    else introduced.filter (fun d => d.value?.isNone)
  let isCleanExpr (s : String) : Bool :=
    !s.isEmpty && !s.contains '?' && !s.contains '✝' &&
    (s.splitOn "_distill_cite").length == 1 &&
    (s.splitOn "._match_").length == 1 &&
    (s.splitOn "_proof_").length == 1
  let structPrefix : Array String := step.implicitDetails.filterMap fun d =>
    if d.kind == "ext" || d.kind == "split" || d.kind == "unpack" || d.kind == "contradiction" then
      let t := d.leanTactic.trimAscii.toString
      if t.isEmpty then none else some t
    else none
  let unfoldParts : Array String := Id.run do
    let mut parts : Array String := #[]
    for d in step.implicitDetails do
      if d.kind == "unfold" then
        let t := d.leanTactic.trimAscii.toString
        if !t.isEmpty && !parts.contains t then parts := parts.push t
    return parts
  let unfoldPrefix : String :=
    if unfoldParts.isEmpty then "" else String.intercalate "; " unfoldParts.toList ++ "; "
  let unfoldAtAll : String :=
    if unfoldParts.isEmpty then "" else String.intercalate "; " (unfoldParts.map (s!"{·} at *")).toList ++ "; "
  let withPrefix (main : String) : String :=
    let pref := String.intercalate "; " structPrefix.toList
    if pref.isEmpty then main
    else if main.isEmpty then pref
    else s!"{pref}; {main}"
  if step.goalsAfter.length < step.goalsBefore.length || step.goalsAfter.isEmpty then
    let mut cands : Array String := #[]
    if let some e := step.assignedExpr? then
      try
        let eStr ← ciAfter.runMetaM lctxBefore (formatCleanProofTerm e)
        if isCleanExpr eStr then
          cands := cands.push (withPrefix s!"exact {eStr}")
      catch _ => pure ()
    cands := cands.push (withPrefix "assumption")
    cands := cands.push (withPrefix "rfl")
    if !unfoldPrefix.isEmpty then
      cands := cands.push (withPrefix s!"{unfoldPrefix}grind")
      cands := cands.push (withPrefix s!"{unfoldPrefix}exact ⟨by assumption, by assumption⟩")
    cands := cands.push (withPrefix "grind")
    let regCloseNames : Array String := Id.run do
      let env := step.ctx.env
      let mut names : Array String := #["Membership.mem", "HasSubset.Subset", "Inter.inter", "Union.union", "SDiff.sdiff", "EmptyCollection.emptyCollection"]
      for (declNm, entry) in (nameRegistryExt.getState env).byDecl.toList do
        if entry.kind == .definition then
          let s := toString declNm
          if !names.contains s then names := names.push s
          for h in getUnfoldAliases env declNm do
            let hs := toString h
            if !names.contains hs then names := names.push hs
      return names
    let closeSimpList := String.intercalate ", " regCloseNames.toList
    cands := cands.push (withPrefix s!"simp only [{closeSimpList}] at *; grind")
    pickVerifiedLeanTactic declName step.ctx step.mctxBefore goalBeforeMVar? cands true
  else if introOnly.isEmpty && step.implicitDetails.any (fun d => (d.kind == "unpack" || d.kind == "split") && !d.leanTactic.trimAscii.toString.isEmpty) then
    let tac := withPrefix ""
    pickVerifiedLeanTactic declName step.ctx step.mctxBefore goalBeforeMVar? #[tac] false
  else if !haveDecls.isEmpty then
    let d := haveDecls.back!
    let mut cands : Array String := #[]
    try
      let tyStr ← ciAfter.runMetaM lctxAfter (ppExprClean d.type)
      let nm := d.userName.eraseMacroScopes
      let val? := d.value? <|> (step.assignedExpr?.bind extractHaveValue)
      if let some v := val? then
        let vStr ← ciAfter.runMetaM lctxBefore (formatCleanProofTerm v)
        if isCleanExpr vStr then
          cands := cands.push (withPrefix s!"have {nm} : {tyStr} := {vStr}")
      if !unfoldPrefix.isEmpty then
        cands := cands.push (withPrefix s!"have {nm} : {tyStr} := by \{ {unfoldAtAll}grind }")
        cands := cands.push (withPrefix s!"have {nm} : {tyStr} := by \{ {unfoldPrefix}grind }")
      cands := cands.push (withPrefix s!"have {nm} : {tyStr} := by grind")
      let regSimpNames : Array String := Id.run do
        let env := step.ctx.env
        let mut names : Array String := #["Membership.mem", "HasSubset.Subset", "Inter.inter", "Union.union", "SDiff.sdiff", "EmptyCollection.emptyCollection"]
        for (declNm, entry) in (nameRegistryExt.getState env).byDecl.toList do
          if entry.kind == .definition then
            let s := toString declNm
            if !names.contains s then names := names.push s
            for h in getUnfoldAliases env declNm do
              let hs := toString h
              if !names.contains hs then names := names.push hs
        return names
      let simpList := String.intercalate ", " regSimpNames.toList
      cands := cands.push (withPrefix s!"have {nm} : {tyStr} := by \{ simp only [{simpList}] at *; grind }")
    catch _ => pure ()
    pickVerifiedLeanTactic declName step.ctx step.mctxBefore goalBeforeMVar? cands false
  else if !introOnly.isEmpty then
    let names := introOnly.map (fun d => toString d.userName.eraseMacroScopes)
    let tac := withPrefix s!"intro {String.intercalate " " names.toList}"
    pickVerifiedLeanTactic declName step.ctx step.mctxBefore goalBeforeMVar? #[tac] false
  else if !structPrefix.isEmpty then
    pickVerifiedLeanTactic declName step.ctx step.mctxBefore goalBeforeMVar? #[withPrefix ""] false
  else
    pure none

/-- Render a semantic `PlannedStep` into an `InteractiveStep` (zero tactic-text branching). -/
partial def renderPlannedStep (declName : Name) (ctx : ContextInfo) (pstep : PlannedStep)
    (pathPrefix : List Nat := []) : IO InteractiveStep := do
  let path := pathPrefix ++ [pstep.idx]
  let stepId := makeDocumentId (toString declName) path
  let renderedChildren ← pstep.children.mapM fun c => renderPlannedStep declName ctx c path
  let renderedGrouped ← pstep.groupedChildren.mapM fun c => renderPlannedStep declName ctx c (path ++ [99])
  let allChildren := if !renderedChildren.isEmpty then renderedChildren else renderedGrouped
  let goalFingerprint :=
    match pstep.primaryStep? with
    | some st => s!"{st.goalsBefore.length}->{st.goalsAfter.length}"
    | none => "term"

  match pstep.action with
  | .englishRaw raw isDefSuff =>
    let (uiText, leanEquiv?, kind) ←
      match pstep.primaryStep? with
      | some step =>
        let ciBefore : ContextInfo := { step.ctx with mctx := step.mctxBefore }
        let goalBeforeDecl? := step.goalsBefore.head?.bind fun g => step.mctxBefore.findDecl? g
        let goalAfterDecl? := step.goalsAfter.head?.bind fun g => step.mctxAfter.findDecl? g
        let lctxBefore := goalBeforeDecl?.map (·.lctx) |>.getD {}
        let lctxAfter := goalAfterDecl?.map (·.lctx) |>.getD lctxBefore
        let introduced := newlyIntroducedDecls lctxBefore lctxAfter
        let ciAfter : ContextInfo := { step.ctx with mctx := step.mctxAfter }
        let targetUnchanged : Bool ←
          match goalBeforeDecl?, goalAfterDecl? with
          | some mdB, some mdA =>
            try ciAfter.runMetaM lctxAfter (isDefEq mdB.type mdA.type)
            catch _ => pure false
          | _, _ => pure false
        let haveDecls := if targetUnchanged then introduced else introduced.filter (·.value?.isSome)
        let introOnly := if targetUnchanged then #[] else introduced.filter (fun d => d.value?.isNone)
        let leanEq ← synthesizeVerifiedLeanForEnglish declName step isDefSuff
        let ui ← try ciBefore.runMetaM lctxBefore (renderEnglishStepRichText raw)
                 catch _ => pure #[.text raw]
        let isIntro := !introOnly.isEmpty && haveDecls.isEmpty && !step.goalsAfter.isEmpty
        let k := if step.goalsAfter.isEmpty then "close" else if isIntro then "intro" else if !haveDecls.isEmpty then "have" else "step"
        pure (ui, leanEq, k)
      | none =>
        pure (#[.text raw], none, "step")
    let anchor := computeAnchorHash kind raw goalFingerprint
    return {
      id := stepId
      anchorHash := anchor
      kind
      text := uiText
      leanSpans := pstep.spans
      originRelation := "1:1"
      nodeIds := #[pstep.idx]
      tactic? := some raw
      sourceMode := .english
      englishSource? := some raw
      leanSource? := leanEquiv?
      children := allChildren
      hasExpansion := !pstep.implicitDetails.isEmpty || !allChildren.isEmpty
      implicitDetails := pstep.implicitDetails
    }

  | .gap =>
    let anchor := computeAnchorHash "gap" "sorry" goalFingerprint
    return {
      id := stepId
      anchorHash := anchor
      kind := "gap"
      text := #[.text "Proof omitted (", .code "sorry", .text ")."]
      leanSpans := pstep.spans
      tactic? := some pstep.rawSource
      sourceMode := .lean
      englishSource? := some "sorry"
      leanSource? := some pstep.rawSource
      implicitDetails := pstep.implicitDetails
    }

  | .branchContainer label =>
    let prefixWord := if pstep.idx == 0 then "First, we show that " else "Next, we show that "
    let uiText : RichText :=
      if label.isEmpty then #[.text "Subgoal:"]
      else #[.text prefixWord, .math label, .text "."]
    let anchor := computeAnchorHash "branch" label goalFingerprint
    return {
      id := stepId
      anchorHash := anchor
      kind := "branch"
      text := uiText
      leanSpans := pstep.spans
      originRelation := "1:N"
      nodeIds := #[pstep.idx]
      tactic? := some pstep.rawSource
      sourceMode := .lean
      englishSource? := none
      leanSource? := some pstep.rawSource
      children := allChildren
      hasExpansion := !allChildren.isEmpty
      implicitDetails := pstep.implicitDetails
    }

  | .introduce varNames propStrs =>
    let (uiText, engSrc) : RichText × String :=
      if varNames.size == 1 && propStrs.size == 1 && propStrs[0]!.startsWith s!"{varNames[0]!} ∈ " then
        let memStr := propStrs[0]!
        (#[.text "Let ", .math memStr, .text "."], s!"Let {memStr}.")
      else if !varNames.isEmpty && !propStrs.isEmpty then
        let vList := formatEnglishList varNames.toList
        let pList := formatEnglishList propStrs.toList
        let varLines := String.intercalate "\n" (varNames.toList.map fun v => s!"Let {v}.")
        (#[.text "Let ", .math vList, .text " and suppose that ", .math pList, .text "."],
         s!"{varLines}\nSuppose that {pList}.")
      else if !varNames.isEmpty then
        let vList := formatEnglishList varNames.toList
        let varLines := String.intercalate "\n" (varNames.toList.map fun v => s!"Let {v}.")
        (#[.text "Let ", .math vList, .text "."], varLines)
      else if !propStrs.isEmpty then
        let pList := formatEnglishList propStrs.toList
        (#[.text "Suppose that ", .math pList, .text "."], s!"Suppose that {pList}.")
      else
        (#[.text "Introduce the goal variables."], pstep.rawSource)
    let anchor := computeAnchorHash "intro" engSrc goalFingerprint
    return {
      id := stepId
      anchorHash := anchor
      kind := "intro"
      text := uiText
      leanSpans := pstep.spans
      originRelation := if !renderedGrouped.isEmpty then "N:1" else "1:1"
      nodeIds := #[pstep.idx]
      tactic? := some pstep.rawSource
      sourceMode := .lean
      englishSource? := some engSrc
      leanSource? := some pstep.rawSource
      children := allChildren
      hasExpansion := !allChildren.isEmpty || !pstep.implicitDetails.isEmpty
      implicitDetails := pstep.implicitDetails
    }

  | .derive claimStrs citedProps citedThm? concept? =>
    let (uiText, engSrc) ← ctx.runMetaM {} do
      let claimText := formatEnglishList claimStrs.toList
      let claimUi := joinRichTextAnd (claimStrs.toList.map fun c => #[.math c])
      let mut ui : RichText := #[]
      let mut eng := ""
      if !citedProps.isEmpty then
        let factsUi := joinRichTextAnd (citedProps.toList.map fun p => hypAtomText p)
        let factsEng := formatEnglishList citedProps.toList
        ui := ui ++ #[.text "Because "] ++ factsUi ++ #[.text ", we have that "] ++ claimUi
        eng := s!"Because {factsEng}, we have that {claimText}"
      else
        ui := ui ++ #[.text "We have that "] ++ claimUi
        eng := s!"We have that {claimText}"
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
    let anchor := computeAnchorHash "have" engSrc goalFingerprint
    return {
      id := stepId
      anchorHash := anchor
      kind := "have"
      text := uiText
      leanSpans := pstep.spans
      tactic? := some pstep.rawSource
      sourceMode := .lean
      englishSource? := some engSrc
      leanSource? := some pstep.rawSource
      children := allChildren
      hasExpansion := !allChildren.isEmpty || !pstep.implicitDetails.isEmpty
      implicitDetails := pstep.implicitDetails
    }

  | .splitGoal subgoalStrs extDecl? isCaseSplit =>
    let (uiText, engSrc) ← ctx.runMetaM {} do
      if isCaseSplit then
        let sgUi := joinRichTextAnd (subgoalStrs.toList.map fun s => #[.math s])
        return (#[.text "We consider two cases: "] ++ sgUi ++ #[.text "."], "We consider two cases.")
      else if let some (extName, label) := extDecl? then
        let atom ← thmAtomText extName label
        if subgoalStrs.size == 2 then
          return (
            #[.text "By "] ++ atom ++ #[.text ", we show both inclusions: ", .math subgoalStrs[0]!, .text " and ", .math subgoalStrs[1]!, .text "."],
            "We show both inclusions."
          )
        else
          return (#[.text "By "] ++ atom ++ #[.text ", we apply extensionality."], "We apply extensionality.")
      else
        let sgUi := joinRichTextAnd (subgoalStrs.toList.map fun s => #[.math s])
        return (#[.text "We prove both subgoals: "] ++ sgUi ++ #[.text "."], "We prove both directions.")
    let anchor := computeAnchorHash "split" engSrc goalFingerprint
    return {
      id := stepId
      anchorHash := anchor
      kind := "split"
      text := uiText
      leanSpans := pstep.spans
      tactic? := some pstep.rawSource
      sourceMode := .lean
      englishSource? := some engSrc
      leanSource? := some pstep.rawSource
      children := allChildren
      hasExpansion := !allChildren.isEmpty || !pstep.implicitDetails.isEmpty
      implicitDetails := pstep.implicitDetails
    }

  | .selectBranch side newTargetStr =>
    let uiText : RichText := #[.text s!"It suffices to prove the {side} disjunct: ", .math newTargetStr, .text "."]
    let engSrc := s!"It suffices to show that {newTargetStr}."
    let anchor := computeAnchorHash "step" engSrc goalFingerprint
    return {
      id := stepId
      anchorHash := anchor
      kind := "step"
      text := uiText
      leanSpans := pstep.spans
      tactic? := some pstep.rawSource
      sourceMode := .lean
      englishSource? := some engSrc
      leanSource? := some pstep.rawSource
      implicitDetails := pstep.implicitDetails
    }

  | .unfoldOrReduce _ afterTarget concept? =>
    let (uiText, engSrc) ← ctx.runMetaM {} do
      if let some (defName, phrase) := concept? then
        let atom ← defAtomText defName phrase
        return (
          #[.text "By the definition of "] ++ atom ++ #[.text ", it suffices to show that ", .math afterTarget, .text "."],
          s!"By the definition of {phrase}, it suffices to show that {afterTarget}."
        )
      else
        return (
          #[.text "It suffices to show that ", .math afterTarget, .text "."],
          s!"It suffices to show that {afterTarget}."
        )
    let anchor := computeAnchorHash "unfold" engSrc goalFingerprint
    return {
      id := stepId
      anchorHash := anchor
      kind := "unfold"
      text := uiText
      leanSpans := pstep.spans
      tactic? := some pstep.rawSource
      sourceMode := .lean
      englishSource? := some engSrc
      leanSource? := some pstep.rawSource
      implicitDetails := pstep.implicitDetails
    }

  | .conclude targetStr citedProps citedThm? concept? isRefl isAssumption isProjection =>
    let (uiText, engSrc) ← ctx.runMetaM {} do
      let mut ui : RichText := #[]
      let mut eng := ""
      if isRefl && citedProps.isEmpty then
        ui := #[.text "We conclude that ", .math targetStr, .text " by reflexivity of equality."]
        eng := s!"Therefore, {targetStr}."
        return (ui, eng)
      if isAssumption && citedThm?.isNone && concept?.isNone then
        ui := #[.text "We already know that "] ++ hypAtomText targetStr ++ #[.text ", which is what we needed to show."]
        eng := s!"Therefore, {targetStr}."
        return (ui, eng)
      if isProjection && citedThm?.isNone && concept?.isNone then
        ui := #[.text "In particular, "] ++ hypAtomText targetStr ++ #[.text "."]
        eng := s!"In particular, {targetStr}."
        return (ui, eng)
      if !citedProps.isEmpty then
        let factsUi := joinRichTextAnd (citedProps.toList.map fun p => hypAtomText p)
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
    let anchor := computeAnchorHash "close" engSrc goalFingerprint
    return {
      id := stepId
      anchorHash := anchor
      kind := "close"
      text := uiText
      leanSpans := pstep.spans
      tactic? := some pstep.rawSource
      sourceMode := .lean
      englishSource? := some engSrc
      leanSource? := some pstep.rawSource
      implicitDetails := pstep.implicitDetails
    }

  | .opaqueStep raw beforeTarget afterTarget =>
    let uiText : RichText :=
      if !beforeTarget.isEmpty && !afterTarget.isEmpty && beforeTarget != afterTarget then
        #[.text "Apply ", .code raw, .text " (reducing ", .math beforeTarget, .text " to ", .math afterTarget, .text ")."]
      else
        #[.text "Apply ", .code raw, .text "."]
    let anchor := computeAnchorHash "step" raw goalFingerprint
    return {
      id := stepId
      anchorHash := anchor
      kind := "step"
      text := uiText
      leanSpans := pstep.spans
      tactic? := some raw
      sourceMode := .lean
      englishSource? := none
      leanSource? := some raw
      implicitDetails := pstep.implicitDetails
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
