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
abbrev ppExprClean := ppExprPlan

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
  return { kind, title, leanName? := some leanName, summary?, leanSignature? := sig?, module?, sourceLine?, doc? }

/-- Build a hoverable definition atom `RichText` from a registered concept name. -/
def defAtomText (declName : Name) (label : String) : MetaM RichText := do
  let info ← constHoverInfo .definition label declName
  return #[.atom info #[.text label]]

/-- Build a hoverable theorem atom `RichText` from a declaration name. -/
def thmAtomText (declName : Name) (label : String) : MetaM RichText := do
  let kind : AtomKind := match (← getEnv).find? declName with | some (.axiomInfo _) => .axiom | _ => .theorem
  let info ← constHoverInfo kind label declName
  return #[.atom info #[.text label]]

/-- Build a hoverable theorem atom `RichText` for a `CitedThm` (never leaking Lean identifiers). -/
def citedThmAtomText (ct : CitedThm) : MetaM RichText := do
  let kind : AtomKind := match (← getEnv).find? ct.declName with | some (.axiomInfo _) => .axiom | _ => .theorem
  match ct.display with
  | .named phrase =>
    let info ← constHoverInfo kind phrase ct.declName
    return #[.atom info #[.text phrase]]
  | .stmtMath mathStr =>
    let info ← constHoverInfo kind mathStr ct.declName
    return #[.atom info #[.math mathStr]]
  | .genericLib =>
    let info ← constHoverInfo kind "a lemma from the Lean library" ct.declName
    return #[.atom info #[.text "a lemma from the Lean library"]]

/-- English text label for a `CitedThm` (never contains Lean identifiers). -/
def citedThmEnglishText (ct : CitedThm) : String :=
  match ct.display with
  | .named phrase => phrase
  | .stmtMath mathStr => mathStr
  | .genericLib => "a lemma from the Lean library" 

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
  let rec countExplicitBinders : Expr → Nat
    | .forallE n _ b _ =>
      let c := n.eraseMacroScopes; if b.hasLooseBVar 0 || (!c.isAnonymous && !n.hasMacroScopes) then 1 + countExplicitBinders b else 0
    | _ => 0
  forallBoundedTelescope declType (some (countExplicitBinders declType)) fun fvars body => do
    let mut namedGroups : Array (Name × String × Array String) := #[]
    let mut otherVars : Array (String × String) := #[]
    let mut hyps : Array String := #[]
    for fv in fvars do
      let ldecl ← fv.fvarId!.getDecl
      let nm := toString ldecl.userName.eraseMacroScopes
      let ty ← instantiateMVars ldecl.type
      if ty.isSort then
        continue
      else if (← isProp ty) && !body.containsFVar fv.fvarId! then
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
        if ["s","x","ch","sh"].any (phrase.endsWith ·) then s!"{phrase}es"
        else if phrase.endsWith "y" && phrase.length >= 2 then
          let stem := (phrase.dropEnd 1).toString
          if ["a","e","i","o","u"].any (stem.endsWith ·) then s!"{phrase}s" else s!"{stem}ies"
        else s!"{phrase}s"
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
    let rawTitle := declName.getString!
    let reserved := ["match", "exists", "fun", "let", "have", "if", "then", "else", "do", "by", "with", "in", "where", "theorem", "lemma", "def", "proof", "axiom", "structure", "inductive", "class", "instance", "open", "namespace", "end", "import", "section", "variable", "universe", "return", "for", "while", "try", "catch", "finally", "sorry", "admit", "set", "type", "prop", "sort", "forall"]
    let fallbackTitle := if (rawTitle.splitOn "_").any (fun w => reserved.contains w.toLower) then rawTitle else rawTitle.replace "_" " "
    let title := (findByDecl? env declName).map (·.phrase) |>.getD fallbackTitle
    let engHeader :=
      if role == "example" then
        "distill example\n" ++ String.intercalate "\n" engLines.toList
      else
        let kw := if role == "lemma" then "lemma" else "theorem"
        s!"distill {kw} {title}\n" ++ String.intercalate "\n" engLines.toList
    return (uiParts, engHeader)

/-- Render a theorem's Lean signature as a regular Lean `theorem ... := by` header. -/
def renderLeanHeader (declName : Name) (declType : Expr) (title? : Option String := none) (role : String := "theorem") (currNs : Name := .anonymous) : MetaM String := do
  let localDeclName := declName.replacePrefix currNs .anonymous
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
      return s!"{attrLine}theorem {localDeclName}{binderStr} : {bodyStr} := by"

/-- Format attached `NotationEntry` lines for canonical `Distill.English` declarations. -/
private def formatEnglishNotationLines (nots : Array NotationEntry) : Array String :=
  nots.map fun n =>
    let escSym := n.symbol.replace "\\" "\\\\"
    let lp := if n.isTemplate || n.latex != deriveDefaultLatex n.symbol then s!" in LaTeX \"{n.latex}\"" else ""
    if n.symbol.isEmpty then s!"  LaTeX \"{n.latex}\""
    else if n.fixity == "prefix" then s!"  prefix notation \"{escSym}\"{lp}"
    else if n.fixity == "postfix" then s!"  postfix notation \"{escSym}\"{lp}"
    else if n.fixity == "constant" then s!"  symbol \"{escSym}\"{lp}"
    else s!"  notation \"{escSym}\"{lp}"

private def formatLeanNotationLines (declName : Name) (nots : Array NotationEntry) : Array String := Id.run do
  let mut out : Array String := #[]
  for n in nots do
    if !n.symbol.isEmpty then
      let escSym := n.symbol.replace "\\" "\\\\"
      let line := match n.fixity with
        | "prefix" => s!"prefix:{n.precedence} \"{escSym}\" => {declName}"
        | "postfix" => s!"postfix:{n.precedence} \"{escSym}\" => {declName}"
        | "constant" => s!"notation \"{escSym}\" => {declName}"
        | _ => s!"infixl:{n.precedence} \" {escSym} \" => {declName}"
      out := out.push line
    if n.isTemplate || n.symbol.isEmpty || n.latex != deriveDefaultLatex n.symbol then
      out := out.push s!"attribute [distill_latex \"{n.latex.replace "\\" "\\\\"}\"] {declName}"
  return out

/-- Render a non-proof declaration (`definition`, `structure`, `inductive`) into:
`(uiRichText, canonicalEnglishSource, leanSource)`. -/
def renderNonProofDecl (declName : Name) (role : String) (declType : Expr)
    (title? : Option String) (attachedNotations : Array NotationEntry)
    (leanText? : Option String := none) (declBodyText? : Option String := none)
    (currNs : Name := .anonymous) : MetaM (RichText × String × String) := do
  let env ← getEnv
  let localName := declName.replacePrefix currNs .anonymous
  let localStr := localName.toString
  let shortTitle := title?.getD localStr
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
  let engAttrSuffix := match title? with
    | some t => if t.trimAscii.toString != localStr then s!"\nattribute [distill_name {t}] {localStr}" else ""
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
      let isCompiledRec :=
        body.getUsedConstants.any fun c =>
          match c with
          | .str _ "brecOn" => true
          | .str _ "recOn" => true
          | _ => Lean.Meta.isMatcherCore env c
      let bStr := if binders.isEmpty then "" else " " ++ String.intercalate " " binders.toList
      let (uiBody, eng) :=
        if isCompiledRec then
          match declBodyText? with
          | some stripped =>
            -- Preserve user-written pattern-matching equations cleanly via syntax-span slice after `declId`
            let engHdr := s!"distill def {localStr}"
            let engAll :=
              if engNotLines.isEmpty then s!"{engHdr} {stripped}"
              else s!"{engHdr} {stripped}\n" ++ String.intercalate "\n" engNotLines.toList
            (s!"{declName} {stripped}", engAll)
          | none =>
            let engLines := #[s!"distill def {localStr}{bStr}"] ++ engNotLines ++ #[s!"  : {retStr} := {bodyStr0}"]
            (s!"{declName}{bStr} : {retStr} := {bodyStr0}", String.intercalate "\n" engLines.toList)
        else
          let engLines := #[s!"distill def {localStr}{bStr}"] ++ engNotLines ++ #[s!"  : {retStr} := {bodyStr0}"]
          (s!"{declName}{bStr} : {retStr} := {bodyStr0}", String.intercalate "\n" engLines.toList)
      let ui : RichText :=
        #[.text s!"Define {shortTitle}: ", .math uiBody] ++ notUi
      let lean := leanText?.getD (
        let base := s!"{attrLine}def {localStr}{bStr} : {retStr} := {bodyStr0}"
        if leanNotLines.isEmpty then base
        else base ++ "\n" ++ String.intercalate "\n" leanNotLines.toList)
      return (ui, eng ++ engAttrSuffix, lean)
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
      let engLines := #[s!"distill structure {localStr}{pPart}"] ++ #["where"] ++ fieldLines
      let eng := String.intercalate "\n" engLines.toList ++ engAttrSuffix
      let lean := leanText?.getD (
        let base := s!"{attrLine}structure {localStr}{pPart} where\n" ++ String.intercalate "\n" fieldLines.toList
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
      let engLines := #[s!"distill inductive {localStr}{pPart} where"] ++ ctorLines
      let eng := String.intercalate "\n" engLines.toList ++ engAttrSuffix
      let lean := leanText?.getD (
        s!"{attrLine}inductive {localStr}{pPart} where\n" ++ String.intercalate "\n" ctorLines.toList)
      return (ui, eng, lean)
  | other =>
    let tyStr ← ppExprClean declType
    let ui : RichText := #[.text s!"{role.capitalize} {shortTitle}: ", .math tyStr] ++ notUi
    let uPart := match other with
      | some (.axiomInfo ai) => if ai.levelParams.isEmpty then "" else ".{" ++ String.intercalate ", " (ai.levelParams.map toString) ++ "}"
      | _ => ""
    let kw := if role == "axiom" then "axiom" else "def"
    let eng := (if role == "axiom" then s!"axiom {localStr}{uPart} : {tyStr}" else s!"distill def {localStr} : {tyStr}") ++ engAttrSuffix
    return (ui, eng, leanText?.getD s!"{kw} {localStr}{uPart} : {tyStr}")

/-- Identify newly introduced local declarations between `lctxBefore` and `lctxAfter`. -/
private def tacticAtomText (title summary leanSig : String) (label : String := title) : RichText :=
  #[.atom { kind := .tactic, title, summary? := some summary, leanSignature? := some leanSig } #[.text label]]

private def renderEnglishStepRichText (raw : String) : MetaM RichText := do
  let env ← getEnv
  let lctx ← getLCtx
  let stopChars : List Char := [',', '.', ';', ')', ']', ':']
  let mut out : RichText := #[]
  -- Helper: attach hover atoms for proof methods, local lemmas, and cited laws on plain segments
  let enrichPlain (seg : String) : MetaM RichText := do
    if seg.isEmpty then return #[]
    -- Check proof method phrases
    for (pat, title, summ, sig) in [
      ("set extensionality", "extensionality", "Prove set equality by showing mutual inclusion (both subsets).", "apply Distill.Set.ext"),
      ("extensionality", "extensionality", "Prove equality by showing both objects have the same elements or inclusions.", "apply Distill.Set.ext"),
      ("reflexivity", "reflexivity", "Close an equality goal where both sides are definitionally equal.", "rfl")
    ] do
      let sp := seg.splitOn pat
      if sp.length > 1 then
        let mut acc : RichText := #[.text sp.head!]
        for tail in sp.tail! do
          acc := acc ++ tacticAtomText title summ sig pat ++ #[.text tail]
        return acc
    -- Check local lemma reference (`Applying this inclusion/lemma/result`)
    for phrase in ["this inclusion", "this lemma", "this result", "this claim"] do
      let sp := seg.splitOn phrase
      if sp.length > 1 then
        let mut localLem? : Option LocalDecl := none
        for d in lctx.decls.toList.reverse.filterMap id do
          if !d.isImplementationDetail then
            if (← try isProp d.type catch _ => pure false) && (← try pure (← whnf d.type).isForall catch _ => pure false) then
              localLem? := some d; break
        if let some ld := localLem? then
          let tyStr ← try ppExprClean ld.type catch _ => pure ""
          let nm := toString ld.userName.eraseMacroScopes
          let atom : RichText := #[.atom {
            kind := .theorem, title := nm, leanName? := some nm,
            summary? := some s!"Local lemma: ${tyStr}$",
            leanSignature? := some s!"have {nm} : {tyStr}"
          } #[.text phrase]]
          let mut acc : RichText := #[.text sp.head!]
          for tail in sp.tail! do
            acc := acc ++ atom ++ #[.text tail]
          return acc
    -- Check `by <registered law/theorem>`
    let byParts := seg.splitOn "by "
    if byParts.length > 1 then
      let mut acc : RichText := #[.text byParts.head!]
      for bseg in byParts.tail! do
        acc := acc.push (.text "by ")
        let cs := bseg.toList
        let pChars := cs.takeWhile (fun c => !stopChars.contains c)
        let rChars := cs.drop pChars.length
        let rawSeg := String.ofList pChars
        let phrase := rawSeg.trimAscii.toString
        let rest := String.ofList rChars
        let resolved? : Option Name :=
          (findByPhrase? env phrase).map (·.declName)
        if let some dName := resolved? then
          acc := acc ++ (← thmAtomText dName phrase)
          if rawSeg.endsWith " " then acc := acc.push (.text " ")
        else
          acc := acc.push (.text rawSeg)
        if !rest.isEmpty then acc := acc.push (.text rest)
      return acc
    return #[.text seg]
  let marker := "definition of "
  let parts := raw.splitOn marker
  if parts.length <= 1 then
    return ← enrichPlain raw
  out := out ++ (← enrichPlain parts.head!)
  for seg in parts.tail! do
    let segChars := seg.toList
    let phraseChars := segChars.takeWhile (fun c => !stopChars.contains c)
    let restChars := segChars.drop phraseChars.length
    let phrase := (String.ofList phraseChars).trimAscii.toString
    let rest := String.ofList restChars
    if let some entry := findByPhrase? env phrase then
      -- Wrap BOTH "definition of " and the concept phrase so hovering either shows the definition
      let atom ← defAtomText entry.declName (marker ++ phrase)
      out := out ++ atom
    else
      out := out.push (.text (marker ++ phrase))
    if !rest.isEmpty then
      out := out ++ (← enrichPlain rest)
  return out

/-- Render recorded `ImplicitDetail` automation steps as expandable `InteractiveStep`s. -/
def renderImplicitDetailsM (parentId : String) (span : RpcSpan) (details : Array ImplicitDetail) :
    MetaM (Array InteractiveStep) := do
  let mut roots : Array InteractiveStep := #[]
  for i in [:details.size] do
    let d := details[i]!
    let rt ← renderEnglishStepRichText d.summary
    let step : InteractiveStep := {
      id := s!"{parentId}:detail:{i}"
      anchorHash := computeAnchorHash d.kind d.summary d.leanTactic
      kind := d.kind
      text := rt
      leanSpans := #[span]
      tactic? := some d.leanTactic
      sourceMode := .english
      origin := "generated"
      englishSource? := some d.summary
      leanSource? := some d.leanTactic
      hasExpansion := false
    }
    if d.depth > 0 && !roots.isEmpty then
      let lastIdx := roots.size - 1
      let parent := roots[lastIdx]!
      roots := roots.set! lastIdx { parent with children := parent.children.push step, hasExpansion := true }
    else
      roots := roots.push step
  return roots

def renderImplicitDetails (parentId : String) (span : RpcSpan) (details : Array ImplicitDetail) :
    Array InteractiveStep :=
  details.mapIdx fun i d => {
    id := s!"{parentId}:detail:{i}"
    anchorHash := computeAnchorHash d.kind d.summary d.leanTactic
    kind := d.kind
    text := #[.text d.summary]
    leanSpans := #[span]
    tactic? := some d.leanTactic
    sourceMode := .english
    origin := "generated"
    englishSource? := some d.summary
    leanSource? := some d.leanTactic
    hasExpansion := false
  }

/-- Render a semantic `PlannedStep` into an `InteractiveStep` (zero tactic-text branching,
and English→Lean built strictly from recorded `RecordedLeanTactic` info-tree data). -/
partial def renderPlannedStep (declName : Name) (ctx : ContextInfo) (pstep : PlannedStep)
    (pathPrefix : List Nat := []) (isFirstBranch : Bool := false) : IO InteractiveStep := do
  let path := pathPrefix ++ [pstep.idx]
  let depth := pathPrefix.length
  let stepId := makeDocumentId (toString declName) path
  let mut renderedChildren : Array InteractiveStep := #[]; let mut seenChildBr := false
  for c in pstep.children do
    let isBr := match c.action with | .branchContainer _ => true | _ => false
    renderedChildren := renderedChildren.push (← renderPlannedStep declName ctx c path (isFirstBranch := isBr && !seenChildBr)); if isBr then seenChildBr := true
  let renderedGrouped ← pstep.groupedChildren.mapM fun c => renderPlannedStep declName ctx c (path ++ [99])
  let allChildren := if !renderedChildren.isEmpty then renderedChildren else renderedGrouped
  let goalFingerprint :=
    match pstep.primaryStep? with
    | some st => s!"{st.goalsBefore.length}->{st.goalsAfter.length}"
    | none => "term"
  let mkStep (kind anchorText : String) (text : RichText)
      (englishSource? : Option String) (leanSource? : Option String := some pstep.rawSource)
      (sourceMode : StepSourceMode := .lean) (children : Array InteractiveStep := #[])
      (hasExpansion : Bool := false) (originRelation : String := "direct")
      (nodeIds : Array Nat := #[]) (tactic? : Option String := some pstep.rawSource) : InteractiveStep := {
    id := stepId
    anchorHash := computeAnchorHash kind anchorText goalFingerprint
    kind, text, leanSpans := pstep.spans, originRelation, nodeIds, nestingDepth := depth
    tactic?, sourceMode, englishSource?, leanSource?, children, hasExpansion
    implicitDetails := pstep.implicitDetails
    verifiedGivenAdmitted := pstep.admittedDeps
  }
  let appendReason (ui : RichText) (eng : String) (citedThms : Array CitedThm) (concept? : Option (Name × String)) : MetaM (RichText × String) := do
    if !citedThms.isEmpty then
      let atoms ← citedThms.toList.mapM citedThmAtomText
      let allStmt := citedThms.all fun ct => match ct.display with | .stmtMath _ => true | _ => false
      let conn := if allStmt then " since " else " by "
      return (ui ++ #[.text conn] ++ joinRichTextAnd atoms ++ #[.text "."], eng ++ s!"{conn}{formatEnglishList (citedThms.toList.map citedThmEnglishText)}.")
    else if let some (defName, phrase) := concept? then
      return (ui ++ #[.text " by the "] ++ (← defAtomText defName s!"definition of {phrase}") ++ #[.text "."], eng ++ s!" by the definition of {phrase}.")
    else return (ui ++ #[.text "."], eng ++ ".")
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
        let introduced := newlyIntroducedDeclsPlan lctxBefore lctxAfter
        let ciAfter : ContextInfo := { step.ctx with mctx := step.mctxAfter }
        let targetUnchanged : Bool ←
          match goalBeforeDecl?, goalAfterDecl? with
          | some mdB, some mdA => try ciAfter.runMetaM lctxAfter (isDefEq mdB.type mdA.type) catch _ => pure false
          | _, _ => pure false
        let haveDecls := if targetUnchanged then introduced else introduced.filter (·.value?.isSome)
        let introOnly := if targetUnchanged then #[] else introduced.filter (fun d => d.value?.isNone)
        let leanEq? : Option String :=
          if step.recordedLeanTactics.isEmpty then none
          else some (String.intercalate "\n" step.recordedLeanTactics.toList)
        let ui ← try ciBefore.runMetaM lctxBefore (renderEnglishStepRichText raw) catch _ => pure #[.text raw]
        let isIntro := !introOnly.isEmpty && haveDecls.isEmpty && !step.goalsAfter.isEmpty
        let k := if step.goalsAfter.isEmpty then "close" else if isIntro then "intro" else if !haveDecls.isEmpty then "have" else "step"
        pure (ui, leanEq?, k)
      | none => pure (#[.text raw], none, "step")
    let genDetails ←
      if !pstep.implicitDetails.isEmpty then
        let sp := pstep.spans[0]?.getD { startLine := 0, startChar := 0, endLine := 0, endChar := 0 }
        match pstep.primaryStep? with
        | some step =>
          let ciB : ContextInfo := { step.ctx with mctx := step.mctxBefore }
          let lctxB := (step.goalsBefore.head?.bind fun g => step.mctxBefore.findDecl? g).map (·.lctx) |>.getD {}
          try ciB.runMetaM lctxB (renderImplicitDetailsM stepId sp pstep.implicitDetails)
          catch _ => pure (renderImplicitDetails stepId sp pstep.implicitDetails)
        | none => pure (renderImplicitDetails stepId sp pstep.implicitDetails)
      else pure #[]
    let mergedChildren := if allChildren.isEmpty then genDetails else allChildren ++ genDetails
    return mkStep kind raw uiText (some raw) leanEquiv? .english mergedChildren
      (!mergedChildren.isEmpty) "1:1" #[pstep.idx] (some raw)
  | .gap =>
    return mkStep "gap" "sorry" #[.text "Proof omitted (gap)."] (some "Proof omitted.")
  | .branchContainer label =>
    let prefixWord := if isFirstBranch || pstep.idx == 0 then "First, we show that " else "Next, we show that "
    let uiText : RichText :=
      if label.isEmpty then #[.text "Subgoal:"] else #[.text prefixWord, .math label, .text "."]
    let engSrc? := if label.isEmpty then none else some s!"{prefixWord}{label}."
    return mkStep "branch" label uiText engSrc? (children := allChildren) (hasExpansion := !allChildren.isEmpty)
      (originRelation := "1:N") (nodeIds := #[pstep.idx])
  | .introduce varNames propStrs ordered =>
    let hasInterleaved := Id.run do
      let mut seenProp := false
      for (isP, _) in ordered do
        if isP then seenProp := true
        else if seenProp then return true
      return false
    let (uiText, engSrc) : RichText × String :=
      if hasInterleaved then
        let lines := Id.run do
          let mut out : Array String := #[]; let mut i := 0
          while i < ordered.size do
            let (isP, txt) := ordered[i]!
            let isAtomMem (p : String) := (p.splitOn " ∧ ").length == 1 && (p.splitOn " ∨ ").length == 1 && (p.splitOn " → ").length == 1 && (p.splitOn " ↔ ").length == 1
            if !isP && i + 1 < ordered.size && ordered[i + 1]!.1 && ordered[i + 1]!.2.startsWith s!"{txt} ∈ " && isAtomMem ordered[i + 1]!.2 then
              out := out.push s!"Let {ordered[i + 1]!.2}."; i := i + 2
            else if !isP then out := out.push s!"Let {txt}."; i := i + 1
            else out := out.push s!"Suppose that {txt}."; i := i + 1
          return out
        (#[.text (String.intercalate " " lines.toList)], String.intercalate "\n" lines.toList)
      else if varNames.size == 1 && propStrs.size == 1 && propStrs[0]!.startsWith s!"{varNames[0]!} ∈ " && (propStrs[0]!.splitOn " ∧ ").length == 1 && (propStrs[0]!.splitOn " ∨ ").length == 1 && (propStrs[0]!.splitOn " → ").length == 1 && (propStrs[0]!.splitOn " ↔ ").length == 1 then
        (#[.text "Let ", .math propStrs[0]!, .text "."], s!"Let {propStrs[0]!}.")
      else if !varNames.isEmpty && !propStrs.isEmpty then
        let vUi := joinRichTextAnd (varNames.toList.map fun v => #[.math v])
        let pUi := joinRichTextAnd (propStrs.toList.map fun p => #[.math p])
        let propLines := String.intercalate "\n" (propStrs.toList.map fun p => s!"Suppose that {p}.")
        let varLines := String.intercalate "\n" (varNames.toList.map fun v => s!"Let {v}.")
        (#[.text "Let "] ++ vUi ++ #[.text " and suppose that "] ++ pUi ++ #[.text "."], s!"{varLines}\n{propLines}")
      else if !varNames.isEmpty then
        (#[.text "Let "] ++ joinRichTextAnd (varNames.toList.map fun v => #[.math v]) ++ #[.text "."], String.intercalate "\n" (varNames.toList.map fun v => s!"Let {v}."))
      else if !propStrs.isEmpty then
        (#[.text "Suppose that "] ++ joinRichTextAnd (propStrs.toList.map fun p => #[.math p]) ++ #[.text "."], String.intercalate "\n" (propStrs.toList.map fun p => s!"Suppose that {p}."))
      else (#[.text "Introduce the goal variables."], pstep.rawSource)
    return mkStep "intro" engSrc uiText (some engSrc) (children := allChildren)
      (hasExpansion := !allChildren.isEmpty || !pstep.implicitDetails.isEmpty)
      (originRelation := if !renderedGrouped.isEmpty then "N:1" else "1:1") (nodeIds := #[pstep.idx])
  | .derive claimStrs citedProps citedThms concept? =>
    let (uiText, engSrc0) ← ctx.runMetaM {} do
      let claimText := formatEnglishList claimStrs.toList
      let claimUi := joinRichTextAnd (claimStrs.toList.map fun c => #[.math c])
      let (ui0, eng0) :=
        if !citedProps.isEmpty then
          (#[.text "Because "] ++ joinRichTextAnd (citedProps.toList.map fun p => hypAtomText p) ++ #[.text ", we have that "] ++ claimUi,
           s!"Because {formatEnglishList citedProps.toList}, we have that {claimText}")
        else (#[.text "We have that "] ++ claimUi, s!"We have that {claimText}")
      if !allChildren.isEmpty then return (ui0 ++ #[.text "."], eng0 ++ ".")
      else appendReason ui0 eng0 citedThms concept?
    let engSrc :=
      if !allChildren.isEmpty && allChildren.all (fun c => c.children.isEmpty && c.englishSource?.isSome) then
        let claimText := formatEnglishList claimStrs.toList
        let subSteps := allChildren.toList.filterMap fun c =>
          c.englishSource?.map fun raw =>
            let t := raw.trimAscii.toString
            if t.endsWith "." then (t.dropEnd 1).toString else t
        if !subSteps.isEmpty then s!"Observe that {claimText} : {String.intercalate "; " subSteps}."
        else engSrc0
      else engSrc0
    return mkStep "have" engSrc uiText (some engSrc) (children := allChildren)
      (hasExpansion := !allChildren.isEmpty || !pstep.implicitDetails.isEmpty)
  | .splitGoal subgoalStrs extDecl? isIff citedThms =>
    let (uiText, engSrc) ← ctx.runMetaM {} do
      if let some (extName, label) := extDecl? then
        let atom ← thmAtomText extName label
        if subgoalStrs.size == 2 then
          return (#[.text "By "] ++ atom ++ #[.text ", we show both inclusions: ", .math subgoalStrs[0]!, .text " and ", .math subgoalStrs[1]!, .text "."], "We show both inclusions.")
        else return (#[.text "By "] ++ atom ++ #[.text ", we apply extensionality."], "We apply extensionality.")
      else if isIff then
        return (#[.text "We prove both directions: "] ++ joinRichTextAnd (subgoalStrs.toList.map fun s => #[.math s]) ++ #[.text "."], "We prove both directions.")
      else
        let nP := if !subgoalStrs.isEmpty then subgoalStrs.size else allChildren.size
        let pPhrase := match nP with | 2 => "We prove both parts" | 3 => "We prove all three parts" | 4 => "We prove all four parts" | _ => if nP > 4 then "We prove all parts" else "We prove the parts"
        let (leadUi, leadEng) ←
          if !citedThms.isEmpty then
            let atoms ← citedThms.toList.mapM citedThmAtomText
            let allStmt := citedThms.all fun ct => match ct.display with | .stmtMath _ => true | _ => false
            let conn := if allStmt then "Since " else "By "
            pure (#[.text conn] ++ joinRichTextAnd atoms ++ #[.text s!", {pPhrase.toLower}"], s!"{conn}{formatEnglishList (citedThms.toList.map citedThmEnglishText)}, {pPhrase.toLower}")
          else pure (#[.text pPhrase], pPhrase)
        let ui := if subgoalStrs.isEmpty then leadUi ++ #[.text "."] else leadUi ++ #[.text ": "] ++ joinRichTextAnd (subgoalStrs.toList.map fun s => #[.math s]) ++ #[.text "."]
        return (ui, s!"{leadEng}.")
    return mkStep "split" engSrc uiText (some engSrc) (children := allChildren)
      (hasExpansion := !allChildren.isEmpty || !pstep.implicitDetails.isEmpty)
  | .unfoldOrReduce _ afterTarget citedThms concept? =>
    let (uiText, engSrc) ← ctx.runMetaM {} do
      if !citedThms.isEmpty then
        let atoms ← citedThms.toList.mapM citedThmAtomText
        let allStmt := citedThms.all fun ct => match ct.display with | .stmtMath _ => true | _ => false
        let lead := if allStmt then "Since " else "By "
        return (#[.text lead] ++ joinRichTextAnd atoms ++ #[.text ", it suffices to show that ", .math afterTarget, .text "."],
                s!"{lead}{formatEnglishList (citedThms.toList.map citedThmEnglishText)}, it suffices to show that {afterTarget}.")
      else if let some (defName, phrase) := concept? then
        let atom ← defAtomText defName phrase
        return (#[.text "By the definition of "] ++ atom ++ #[.text ", it suffices to show that ", .math afterTarget, .text "."],
                s!"By the definition of {phrase}, it suffices to show that {afterTarget}.")
      else
        return (#[.text "It suffices to show that ", .math afterTarget, .text "."], s!"It suffices to show that {afterTarget}.")
    return mkStep "unfold" engSrc uiText (some engSrc)
  | .conclude targetStr citedProps citedThms concept? isRefl isAssumption isProjection =>
    let (uiText, engSrc) ← ctx.runMetaM {} do
      if isRefl && (citedProps.isEmpty || (targetStr.splitOn "⋯").length > 1) then
        if (targetStr.splitOn "⋯").length > 1 then return (#[.text "We conclude by reflexivity of equality."], "Therefore, the two sides are equal.")
        return (#[.text "We conclude that ", .math targetStr, .text " by reflexivity of equality."], s!"Therefore, {targetStr}.")
      if isAssumption && citedThms.isEmpty && concept?.isNone then
        return (#[.text "We already know that "] ++ hypAtomText targetStr ++ #[.text ", which is what we needed to show."], s!"Therefore, {targetStr}.")
      if isProjection && citedThms.isEmpty && concept?.isNone then
        return (#[.text "In particular, "] ++ hypAtomText targetStr ++ #[.text "."], s!"In particular, {targetStr}.")
      let (ui0, eng0) :=
        if !citedProps.isEmpty then (#[.text "Since "] ++ joinRichTextAnd (citedProps.toList.map fun p => hypAtomText p) ++ #[.text ", ", .math targetStr], s!"Since {formatEnglishList citedProps.toList}, {targetStr}")
        else (#[.text "Therefore, ", .math targetStr], s!"Therefore, {targetStr}")
      appendReason ui0 eng0 citedThms concept?
    let leanSrc :=
      let r := pstep.rawSource.trimAscii.toString
      if pstep.primaryStep?.isNone && !r.isEmpty && !r.startsWith "exact " && r != "rfl" && !r.startsWith "rfl " && !r.startsWith "apply " then
        s!"exact {r}"
      else pstep.rawSource
    return mkStep "close" engSrc uiText (some engSrc) (some leanSrc)
  | .opaqueStep tacHead beforeTarget afterTargets =>
    let (uiText, engText) : RichText × String :=
      if beforeTarget.isEmpty then
        (#[.text "This step is proved in Lean (by ", .code tacHead, .text "); no English explanation is available."],
         s!"This step is proved in Lean (by {tacHead}); no English explanation is available.")
      else if afterTargets.isEmpty then
        (#[.text "This step is proved in Lean (by ", .code tacHead, .text "); no English explanation is available. Goal before: ", .math beforeTarget, .text " (closed)."],
         s!"This step is proved in Lean (by {tacHead}); no English explanation is available. Goal before: {beforeTarget} (closed).")
      else if afterTargets.size == 1 then
        (#[.text "This step is proved in Lean (by ", .code tacHead, .text "); no English explanation is available. Goal before: ", .math beforeTarget, .text ". Goal after: ", .math afterTargets[0]!, .text "."],
         s!"This step is proved in Lean (by {tacHead}); no English explanation is available. Goal before: {beforeTarget}. Goal after: {afterTargets[0]!}.")
      else
        let afterUi := joinRichTextAnd (afterTargets.toList.map fun g => #[.math g])
        let afterStr := formatEnglishList afterTargets.toList
        (#[.text "This step is proved in Lean (by ", .code tacHead, .text "); no English explanation is available. Goal before: ", .math beforeTarget, .text ". Goals after: "] ++ afterUi ++ #[.text "."],
         s!"This step is proved in Lean (by {tacHead}); no English explanation is available. Goal before: {beforeTarget}. Goals after: {afterStr}.")
    return mkStep "opaque" engText uiText (some engText) (some pstep.rawSource) (children := allChildren)
      (hasExpansion := !allChildren.isEmpty) (tactic? := some pstep.rawSource)

/-- Render a grouped list of same-type variables in natural English (e.g. `$A$, $B$, and $C$ are sets`). -/
private def renderEnglishVarGroup (names : Array String) (ty : Expr) (tyStr : String) : MetaM RichText := do
  let (env, ty, s) := (← getEnv, ← instantiateMVars ty, names.size == 1)
  let varsMath := joinRichTextAnd (names.toList.map fun v => #[.math v])
  if ty.isProp then return varsMath ++ #[.text (if s then " is a proposition" else " are propositions")]
  if ty.isConstOf ``Nat then return varsMath ++ #[.text (if s then " is a natural number" else " are natural numbers")]
  if ty.isConstOf ``Int then return varsMath ++ #[.text (if s then " is an integer" else " are integers")]
  if ty.isArrow then return varsMath ++ #[.text (if s then " is a function " else " are functions "), .math tyStr]
  if let some c := ty.getAppFn.constName? then
    if let some e := findByDecl? env c then
      return varsMath ++ #[.text (if s then " is a " else " are ")] ++ (← defAtomText c (if s then e.phrase else s!"{e.phrase}s"))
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
        !ld.isImplementationDetail &&
        !(toString ld.userName.eraseMacroScopes).startsWith "_distill_cite" &&
        !ld.type.hasSorry && !ld.type.getUsedConstants.contains ``sorryAx)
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
