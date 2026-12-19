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
2. Canonical formalizable `Distill.English` source (`englishSource?`) AND recorded Lean tactic
   source (`leanSource?`, built directly from `RecordedLeanTactic` info-tree records captured
   during English elaboration — zero post-hoc candidate search or hardcoded simp lists).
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
  let nots := getNotationsForDecl env declName
  if !nots.isEmpty then
    let notDesc := String.intercalate ", " (nots.toList.map fun n =>
        if n.symbol.isEmpty then s!"LaTeX `{n.latex}`"
        else s!"`{n.symbol}` (LaTeX `{n.latex}`)")
    summary? := match summary? with
      | some base => some s!"{base} · Notation: {notDesc}"
      | none => some s!"Notation: {notDesc}"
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
def renderStatement (declName : Name) (declType : Expr) (role : String := "theorem") : MetaM (RichText × String) := do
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
    let engHeader :=
      if role == "example" then
        "distill example\n" ++ String.intercalate "\n" engLines.toList
      else
        let kw := if role == "lemma" then "lemma" else "theorem"
        s!"distill {kw} {title}\n" ++ String.intercalate "\n" engLines.toList
    return (uiParts, engHeader)

/-- Render a theorem's Lean signature as a regular Lean `theorem ... := by` header. -/
def renderLeanHeader (declName : Name) (declType : Expr) (title? : Option String := none) (role : String := "theorem") : MetaM String := do
  -- Count leading named or dependent binders; preserve trailing non-dependent arrows (`P → Q`) in the goal.
  let rec countExplicitBinders : Expr → Nat
    | .forallE n _ b _ =>
      let c := n.eraseMacroScopes; if b.hasLooseBVar 0 || (!c.isAnonymous && !n.hasMacroScopes) then 1 + countExplicitBinders b else 0
    | _ => 0
  let maxBinders := countExplicitBinders declType
  forallBoundedTelescope declType (some maxBinders) fun fvars body => do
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
    if role == "example" then
      return s!"example{binderStr} : {bodyStr} := by"
    else
      return s!"{attrLine}theorem {declName}{binderStr} : {bodyStr} := by"

/-- Format attached `NotationEntry` lines for canonical `Distill.English` declarations. -/
private def formatEnglishNotationLines (nots : Array NotationEntry) : Array String :=
  nots.map fun n =>
    let escSym := n.symbol.replace "\\" "\\\\"
    let latexPart := if n.isTemplate || n.latex != deriveDefaultLatex n.symbol then s!" in LaTeX \"{n.latex}\"" else ""
    if n.symbol.isEmpty then
      s!"  LaTeX \"{n.latex}\""
    else if n.fixity == "prefix" then
      s!"  prefix notation \"{escSym}\"{latexPart}"
    else if n.fixity == "postfix" then
      s!"  postfix notation \"{escSym}\"{latexPart}"
    else if n.fixity == "constant" then
      s!"  symbol \"{escSym}\"{latexPart}"
    else
      s!"  notation \"{escSym}\"{latexPart}"

/-- Format attached `NotationEntry` lines for Lean declarations. -/
private def formatLeanNotationLines (declName : Name) (nots : Array NotationEntry) : Array String := Id.run do
  let mut out : Array String := #[]
  for n in nots do
    if !n.symbol.isEmpty then
      let escSym := n.symbol.replace "\\" "\\\\"
      if n.fixity == "prefix" then
        out := out.push s!"prefix:{n.precedence} \"{escSym}\" => {declName}"
      else if n.fixity == "postfix" then
        out := out.push s!"postfix:{n.precedence} \"{escSym}\" => {declName}"
      else if n.fixity == "constant" then
        out := out.push s!"notation \"{escSym}\" => {declName}"
      else
        out := out.push s!"infixl:{n.precedence} \" {escSym} \" => {declName}"
    if n.isTemplate || n.symbol.isEmpty || n.latex != deriveDefaultLatex n.symbol then
      let escLatex := n.latex.replace "\\" "\\\\"
      out := out.push s!"attribute [distill_latex \"{escLatex}\"] {declName}"
  return out

/-- Render a non-proof declaration (`definition`, `structure`, `inductive`) into:
`(uiRichText, canonicalEnglishSource, leanSource)`. -/
def renderNonProofDecl (declName : Name) (role : String) (declType : Expr)
    (title? : Option String) (attachedNotations : Array NotationEntry)
    (leanText? : Option String := none) : MetaM (RichText × String × String) := do
  let env ← getEnv
  let shortTitle := title?.getD declName.toString
  let notUi : RichText :=
    if attachedNotations.isEmpty then #[]
    else
      let syms := attachedNotations.filterMap fun n =>
        if n.symbol.isEmpty then none else some n.symbol
      if syms.isEmpty then #[]
      else #[.text "  (notation ", .math (String.intercalate ", " syms.toList), .text ")"]
  let engNotLines := formatEnglishNotationLines attachedNotations
  let leanNotLines := formatLeanNotationLines declName attachedNotations
  let attrLine := match title? with
    | some t => s!"@[distill_name {t}]\n"
    | none => ""

  match env.find? declName with
  | some (.defnInfo di) =>
    lambdaTelescope di.value fun fvars body => do
      let mut binders : Array String := #[]
      for fv in fvars do
        let ldecl ← fv.fvarId!.getDecl
        let nm := toString ldecl.userName.eraseMacroScopes
        let tyStr ← ppExprClean (← instantiateMVars ldecl.type)
        if ldecl.binderInfo.isImplicit || ldecl.type.isSort then
          binders := binders.push s!"\{{nm} : {tyStr}}"
        else
          binders := binders.push s!"({nm} : {tyStr})"
      let bodyTy ← inferType body
      let retStr ← ppExprClean (← instantiateMVars bodyTy)
      let bodyStr0 ← ppExprClean (← instantiateMVars body)
      let isCompiledRec := (bodyStr0.splitOn ".brecOn").length > 1 || (bodyStr0.splitOn "._f").length > 1 || (bodyStr0.splitOn "✝").length > 1
      let bStr := if binders.isEmpty then "" else " " ++ String.intercalate " " binders.toList
      let (uiBody, eng) :=
        if isCompiledRec then
          match leanText? with
          | some lt =>
            -- Preserve user-written pattern-matching equations cleanly instead of kernel `brecOn`
            let stripped :=
              let shortNm := toString declName.getString!
              let afterDef :=
                match lt.splitOn "def " with
                | _ :: rest => (String.intercalate "def " rest).trimAscii.toString
                | _ => lt.trimAscii.toString
              let restAfter := (afterDef.drop shortNm.length).toString
              let validBoundary :=
                match restAfter.toList.head? with
                | none => true
                | some c => c.isWhitespace || c == ':' || c == '(' || c == '{' || c == '['
              if afterDef.startsWith shortNm && validBoundary then
                restAfter.trimAscii.toString
              else
                s!" : {retStr} := {bodyStr0}"
            let engHdr := s!"distill def {shortTitle}"
            let engAll :=
              if engNotLines.isEmpty then s!"{engHdr} {stripped}"
              else s!"{engHdr} {stripped}\n" ++ String.intercalate "\n" engNotLines.toList
            (s!"{declName} {stripped}", engAll)
          | none =>
            let engLines := #[s!"distill def {shortTitle}{bStr}"] ++ engNotLines ++ #[s!"  : {retStr} := {bodyStr0}"]
            (s!"{declName}{bStr} : {retStr} := {bodyStr0}", String.intercalate "\n" engLines.toList)
        else
          let engLines := #[s!"distill def {shortTitle}{bStr}"] ++ engNotLines ++ #[s!"  : {retStr} := {bodyStr0}"]
          (s!"{declName}{bStr} : {retStr} := {bodyStr0}", String.intercalate "\n" engLines.toList)
      let ui : RichText :=
        #[.text s!"Define {shortTitle}: ", .math uiBody] ++ notUi
      let lean := leanText?.getD (
        let base := s!"{attrLine}def {declName}{bStr} : {retStr} := {bodyStr0}"
        if leanNotLines.isEmpty then base
        else base ++ "\n" ++ String.intercalate "\n" leanNotLines.toList)
      return (ui, eng, lean)
  | some (.inductInfo ind) =>
    if role == "structure" || isStructure env declName then
      let fieldNames := getStructureFields env declName
      let (paramStr, fieldLines) ← forallBoundedTelescope ind.type (some ind.numParams) fun pfvars _ => do
        let mut pBinders : Array String := #[]
        for fv in pfvars do
          let ldecl ← fv.fvarId!.getDecl
          let nm := toString ldecl.userName.eraseMacroScopes
          let tyStr ← ppExprClean (← instantiateMVars ldecl.type)
          pBinders := pBinders.push s!"({nm} : {tyStr})"
        let mut fls : Array String := #[]
        for fn in fieldNames do
          let projName := declName ++ fn
          if let some pinfo := env.find? projName then
            -- Skip numParams + 1 (self) binders from projection type
            let ftyStr ← forallBoundedTelescope pinfo.type (some (ind.numParams + 1)) fun _ fty =>
              ppExprClean fty
            fls := fls.push s!"  {fn} : {ftyStr}"
        return (String.intercalate " " pBinders.toList, fls)
      let pPart := if paramStr.isEmpty then "" else s!" {paramStr}"
      let uiFields := String.intercalate "; " (fieldLines.toList.map (·.trimAscii.toString))
      let ui : RichText :=
        #[.text s!"Structure {shortTitle} with fields: ", .math uiFields] ++ notUi
      let engLines := #[s!"distill structure {shortTitle}{pPart}"] ++ engNotLines ++ #["where"] ++ fieldLines
      let eng := String.intercalate "\n" engLines.toList
      let lean := leanText?.getD (
        let base := s!"{attrLine}structure {declName}{pPart} where\n" ++ String.intercalate "\n" fieldLines.toList
        if leanNotLines.isEmpty then base
        else base ++ "\n" ++ String.intercalate "\n" leanNotLines.toList)
      return (ui, eng, lean)
    else
      let (paramStr, ctorLines) ← forallBoundedTelescope ind.type (some ind.numParams) fun pfvars _ => do
        let mut pBinders : Array String := #[]
        for fv in pfvars do
          let ldecl ← fv.fvarId!.getDecl
          let nm := toString ldecl.userName.eraseMacroScopes
          let tyStr ← ppExprClean (← instantiateMVars ldecl.type)
          pBinders := pBinders.push s!"({nm} : {tyStr})"
        let mut cls : Array String := #[]
        for cname in ind.ctors do
          if let some cinfo := env.find? cname then
            let cShort := cname.getString!
            let ctyStr ← forallBoundedTelescope cinfo.type (some ind.numParams) fun _ cty =>
              ppExprClean cty
            cls := cls.push s!"  | {cShort} : {ctyStr}"
        return (String.intercalate " " pBinders.toList, cls)
      let pPart := if paramStr.isEmpty then "" else s!" {paramStr}"
      let uiCtors := String.intercalate " | " (ctorLines.toList.map fun l => let t := l.trimAscii.toString; if t.startsWith "| " then (t.drop 2).toString else t)
      let ui : RichText :=
        #[.text s!"Inductive type {shortTitle}: ", .math uiCtors] ++ notUi
      let engLines := #[s!"distill inductive {shortTitle}{pPart} where"] ++ ctorLines
      let eng := String.intercalate "\n" engLines.toList
      let lean := leanText?.getD (
        s!"{attrLine}inductive {declName}{pPart} where\n" ++ String.intercalate "\n" ctorLines.toList)
      return (ui, eng, lean)
  | _ =>
    let tyStr ← ppExprClean declType
    let ui : RichText := #[.text s!"{role.capitalize} {shortTitle}: ", .math tyStr] ++ notUi
    return (ui, s!"distill def {shortTitle} : {tyStr}", leanText?.getD s!"def {declName} : {tyStr}")

/-- Identify newly introduced local declarations between `lctxBefore` and `lctxAfter`. -/
private def newlyIntroducedDecls (lctxBefore lctxAfter : LocalContext) : Array LocalDecl := Id.run do
  let mut out : Array LocalDecl := #[]
  for decl in lctxAfter.decls.toList.filterMap id do
    if !decl.isImplementationDetail && !lctxBefore.contains decl.fvarId then
      out := out.push decl
  return out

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

/-- Render a semantic `PlannedStep` into an `InteractiveStep` (zero tactic-text branching,
and English→Lean built strictly from recorded `RecordedLeanTactic` info-tree data). -/
partial def renderPlannedStep (declName : Name) (ctx : ContextInfo) (pstep : PlannedStep)
    (pathPrefix : List Nat := []) : IO InteractiveStep := do
  let path := pathPrefix ++ [pstep.idx]
  let depth := pathPrefix.length
  let stepId := makeDocumentId (toString declName) path
  let renderedChildren ← pstep.children.mapM fun c => renderPlannedStep declName ctx c path
  let renderedGrouped ← pstep.groupedChildren.mapM fun c => renderPlannedStep declName ctx c (path ++ [99])
  let allChildren := if !renderedChildren.isEmpty then renderedChildren else renderedGrouped
  let goalFingerprint :=
    match pstep.primaryStep? with
    | some st => s!"{st.goalsBefore.length}->{st.goalsAfter.length}"
    | none => "term"

  match pstep.action with
  | .englishRaw raw =>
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
        -- Build Lean view directly from recorded `RecordedLeanTactic` info-tree data (no guessing!)
        let leanEq? : Option String :=
          if step.recordedLeanTactics.isEmpty then none
          else some (String.intercalate "\n" step.recordedLeanTactics.toList)
        let ui ← try ciBefore.runMetaM lctxBefore (renderEnglishStepRichText raw)
                 catch _ => pure #[.text raw]
        let isIntro := !introOnly.isEmpty && haveDecls.isEmpty && !step.goalsAfter.isEmpty
        let k := if step.goalsAfter.isEmpty then "close" else if isIntro then "intro" else if !haveDecls.isEmpty then "have" else "step"
        pure (ui, leanEq?, k)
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
      nestingDepth := depth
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
      nestingDepth := depth
      tactic? := some pstep.rawSource
      sourceMode := .lean
      englishSource? := some "sorry"
      leanSource? := some pstep.rawSource
      implicitDetails := pstep.implicitDetails
    }

  | .induction varName =>
    let uiText : RichText := #[.text "By induction on ", .math varName, .text "."]
    let engSrc := s!"By induction on {varName}."
    let anchor := computeAnchorHash "induction" engSrc goalFingerprint
    return {
      id := stepId
      anchorHash := anchor
      kind := "induction"
      text := uiText
      leanSpans := pstep.spans
      nestingDepth := depth
      tactic? := some pstep.rawSource
      sourceMode := .lean
      englishSource? := some engSrc
      leanSource? := some pstep.rawSource
      children := allChildren
      hasExpansion := !allChildren.isEmpty
      implicitDetails := pstep.implicitDetails
    }
  | .rewrite ruleName afterTarget =>
    let uiText : RichText :=
      if afterTarget.isEmpty then #[.text s!"Rewriting by {ruleName}."]
      else #[.text s!"Rewriting by {ruleName}, it suffices to show ", .math afterTarget, .text "."]
    let engSrc := s!"Rewriting by {ruleName}."
    let anchor := computeAnchorHash "rewrite" engSrc goalFingerprint
    return {
      id := stepId
      anchorHash := anchor
      kind := "rewrite"
      text := uiText
      leanSpans := pstep.spans
      nestingDepth := depth
      tactic? := some pstep.rawSource
      sourceMode := .lean
      englishSource? := some engSrc
      leanSource? := some pstep.rawSource
      children := allChildren
      hasExpansion := !allChildren.isEmpty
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
      nestingDepth := depth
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
      nestingDepth := depth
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
      nestingDepth := depth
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
      nestingDepth := depth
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
      nestingDepth := depth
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
      nestingDepth := depth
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
      nestingDepth := depth
      tactic? := some pstep.rawSource
      sourceMode := .lean
      englishSource? := some engSrc
      leanSource? := some (
        let r := pstep.rawSource.trimAscii.toString
        if pstep.primaryStep?.isNone && !r.isEmpty && !r.startsWith "exact " && r != "rfl" && !r.startsWith "rfl " && !r.startsWith "apply " && r != "simp" && !r.startsWith "simp " && !r.startsWith "simp[" && !r.startsWith "rw " && !r.startsWith "rw[" then
          s!"exact {r}"
        else pstep.rawSource)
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
      nestingDepth := depth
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
      let mut memMergedVars : Std.HashMap String String := {}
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
