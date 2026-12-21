import Lean
import Distill.Core.Registry
import Distill.Core.Document
import Distill.Core.Invariants
import Distill.Informalize.Extract
import Distill.Informalize.Plan

/-!
# Distill.Informalize.Render

Registry-driven renderer for the supported core set (`intro`, `exact`, `apply`, `have`, `ext`,
term-mode equivalents, gaps, and honest opaque fallback):
1. Hoverable UI `RichText` (`atom` nodes for definitions, theorems, hypotheses, variables, tactics).
2. Canonical `Distill.English` source (`englishSource?`) and recorded Lean source (`leanSource?`).
3. Structured `GoalContext` rendering for `Distill.goalAt`.
-/

namespace Distill.Informalize

open Lean Meta Elab Distill.Core

/-- Pretty-printer alias shared across rendering helpers (suppresses universe/explicit noise). -/
abbrev ppExprClean := ppExprPlan

/-- Build rich hover metadata (`AtomInfo`) for a global constant (definition, theorem, axiom,
or type), including its signature, definition body, docstring, source location, and notations. -/
def constHoverInfo (kind : AtomKind) (title : String) (declName : Name) : MetaM AtomInfo := do
  let env ← getEnv
  let module? := (env.getModuleIdxFor? declName).bind fun i =>
    env.header.moduleNames[i.toNat]?.map toString
  let sourceLine? := (declRangeExt.find? (asyncMode := .local) env declName).map (·.range.pos.line)
  let doc? ← findDocString? env declName
  let mut sig? : Option String := none
  let mut summary? : Option String := doc?
  if let some ci := env.find? declName then
    let tyStr ← ppExprClean ci.type
    match ci with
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
    let parts := nots.toList.map fun n =>
      if n.symbol.isEmpty then s!"LaTeX `{n.latex}`" else s!"`{n.symbol}` (LaTeX `{n.latex}`)"
    let desc := String.intercalate ", " parts
    summary? := some <|
      match summary? with
      | some b => s!"{b} · Notation: {desc}"
      | none => s!"Notation: {desc}"
  return {
    kind
    title
    leanName? := some (toString declName)
    summary?
    leanSignature? := sig?
    module?
    sourceLine?
    doc?
  }

private def defAtomText (declName : Name) (label : String) : MetaM RichText := do
  return #[.atom (← constHoverInfo .definition label declName) #[.text label]]

private def thmAtomText (declName : Name) (label : String) : MetaM RichText := do
  let kind : AtomKind :=
    match (← getEnv).find? declName with
    | some (.axiomInfo _) => .axiom
    | _ => .theorem
  return #[.atom (← constHoverInfo kind label declName) #[.text label]]

private def citedThmAtomText (ct : CitedThm) : MetaM RichText := do
  let kind : AtomKind :=
    match (← getEnv).find? ct.declName with
    | some (.axiomInfo _) => .axiom
    | _ => .theorem
  match ct.display with
  | .named ph =>
    return #[.atom (← constHoverInfo kind ph ct.declName) #[.text ph]]
  | .rawName nm =>
    return #[.atom (← constHoverInfo kind nm ct.declName) #[.code nm]]
  | .stmtMath m =>
    return #[.atom (← constHoverInfo kind m ct.declName) #[.math m]]
  | .genericLib =>
    let label := "a lemma from the Lean library"
    return #[.atom (← constHoverInfo kind label ct.declName) #[.text label]]

private def citedThmText : CitedThm → String
  | { display := .named ph, .. } => ph
  | { display := .rawName nm, .. } => nm
  | { display := .stmtMath m, .. } => m
  | { display := .genericLib, .. } => "a lemma from the Lean library"

private def varAtomText (name tyStr : String) : RichText :=
  let info : AtomInfo := {
    kind := .variable
    title := name
    summary? := some s!"Symbol `{name}` of type `${tyStr}$`"
    leanSignature? := some s!"{name} : {tyStr}"
  }
  #[.atom info #[.math name]]

private def hypAtomText (propStr : String) : RichText :=
  let info : AtomInfo := {
    kind := .hypothesis
    title := "hypothesis"
    summary? := some s!"Hypothesis: `${propStr}$`"
    leanSignature? := some propStr
  }
  #[.atom info #[.math propStr]]

private def formatEnglishList : List String → String
  | [] => ""
  | [a] => a
  | [a, b] => s!"{a} and {b}"
  | xs => s!"{String.intercalate ", " xs.dropLast}, and {xs.getLast!}"

private def joinRichTextAnd : List RichText → RichText
  | [] => #[]
  | [a] => a
  | [a, b] => a ++ #[.text " and "] ++ b
  | xs =>
    let prefixRt := xs.dropLast.foldl (init := #[]) fun acc x =>
      if acc.isEmpty then x else acc ++ #[.text ", "] ++ x
    prefixRt ++ #[.text ", and "] ++ xs.getLast!

private def formatCitations (citedThms : Array CitedThm) : MetaM (Bool × RichText × String) := do
  let atoms ← citedThms.toList.mapM citedThmAtomText
  let allStmt := citedThms.all fun ct =>
    match ct.display with
    | .stmtMath _ => true
    | _ => false
  return (allStmt, joinRichTextAnd atoms, formatEnglishList (citedThms.toList.map citedThmText))

/-- Format a sequence of telescope `FVar`s into merged Lean binder groups (e.g. `{A B C : Set α}`).
When `omitAutoTypes := true`, implicit universe/type variables that Lean auto-binds are omitted
if they appear in a later binder or the body. -/
private def formatFVarBinders (fvars : Array Expr) (respectImplicit : Bool := true)
    (body? : Option Expr := none) (omitAutoTypes : Bool := false) : MetaM String := do
  let env ← getEnv
  let mut types : Array Expr := #[]
  for fv in fvars do
    types := types.push (← instantiateMVars (← fv.fvarId!.getDecl).type)
  let mut groups : Array (Bool × String × Array String) := #[]
  for i in [:fvars.size] do
    let fv := fvars[i]!
    let ld ← fv.fvarId!.getDecl
    let cleanNm := ld.userName.eraseMacroScopes
    let nm := toString cleanNm
    let ty := types[i]!
    if omitAutoTypes && ty.isSort && !ty.isProp &&
       ld.binderInfo.isImplicit && (env.find? cleanNm).isNone then
      let usedLater :=
        (body?.map (·.containsFVar fv.fvarId!) |>.getD false) ||
        (types.extract (i + 1) types.size).any (·.containsFVar fv.fvarId!)
      if usedLater then continue
    let tyStr ← ppExprClean ty
    let isImpl := respectImplicit && (ty.isSort || ld.binderInfo.isImplicit)
    match groups.back? with
    | some (prevImpl, prevTy, prevNms) =>
      if prevImpl == isImpl && prevTy == tyStr then
        groups := groups.set! (groups.size - 1) (prevImpl, prevTy, prevNms.push nm)
      else
        groups := groups.push (isImpl, tyStr, #[nm])
    | none =>
      groups := groups.push (isImpl, tyStr, #[nm])
  let bs := groups.map fun (isImpl, tyStr, nms) =>
    let nmStr := String.intercalate " " nms.toList
    if isImpl then s!"\{{nmStr} : {tyStr}}" else s!"({nmStr} : {tyStr})"
  return if bs.isEmpty then "" else " " ++ String.intercalate " " bs.toList

private def pluralize (phrase : String) : String :=
  if ["s", "x", "ch", "sh"].any (phrase.endsWith ·) then
    s!"{phrase}es"
  else if phrase.endsWith "y" && phrase.length >= 2 then
    let stem := (phrase.dropEnd 1).toString
    if ["a", "e", "i", "o", "u"].any (stem.endsWith ·) then s!"{phrase}s" else s!"{stem}ies"
  else
    s!"{phrase}s"

/-- Render a theorem's statement into UI `RichText` and canonical `Distill.English` header lines. -/
def renderStatement (declName : Name) (declType : Expr) (role : String := "theorem") :
    MetaM (RichText × String) := do
  let env ← getEnv
  forallBoundedTelescope declType (some (← countExplicitBindersM declType)) fun fvars body => do
    let builtinTypePhrase? (ty : Expr) : Option (Name × String) :=
      if ty.isConstOf ``Nat then some (``Nat, "natural number")
      else if ty.isConstOf ``Int then some (``Int, "integer")
      else if ty.isProp then some (`Prop, "proposition")
      else none
    let mut namedGroups : Array (Name × String × Array String) := #[]
    let mut otherGroups : Array (String × Array String) := #[]
    let mut hyps : Array String := #[]
    for fv in fvars do
      let ld ← fv.fvarId!.getDecl
      let nm := toString ld.userName.eraseMacroScopes
      let ty ← instantiateMVars ld.type
      if ty.isSort && !ty.isProp then
        continue
      else if (← isProp ty) && !body.containsFVar fv.fvarId! then
        hyps := hyps.push (← ppExprClean ty)
      else
        let regPhrase? :=
          (ty.getAppFn.constName?.bind (findByDecl? env)).map fun e => (e.declName, e.phrase)
        match regPhrase? <|> builtinTypePhrase? ty with
        | some (dn, ph) =>
          match namedGroups.findIdx? (·.1 == dn) with
          | some i =>
            let (d0, p0, vs) := namedGroups[i]!
            namedGroups := namedGroups.set! i (d0, p0, vs.push nm)
          | none =>
            namedGroups := namedGroups.push (dn, ph, #[nm])
        | none =>
          let tyStr ← ppExprClean ty
          if ← try isProp ty catch _ => pure false then
            otherGroups := otherGroups.push (tyStr, #[nm])
          else
            match otherGroups.findIdx? (·.1 == tyStr) with
            | some i =>
              let (t0, vs) := otherGroups[i]!
              otherGroups := otherGroups.set! i (t0, vs.push nm)
            | none =>
              otherGroups := otherGroups.push (tyStr, #[nm])
    let bodyStr ← ppExprClean body
    let mut ui : RichText := #[]
    let mut eng : Array String := #[]
    let addSep (u : RichText) := if u.isEmpty then u else u.push (.text " ")
    for (dn, ph, vs) in namedGroups do
      let noun :=
        if vs.size == 1 then
          let art := if ["a", "e", "i", "o", "u"].any (ph.toLower.startsWith ·) then "an" else "a"
          s!"{art} {ph}"
        else pluralize ph
      let varAtoms := vs.toList.map fun v => varAtomText v (dn.getString!).capitalize
      ui := addSep ui ++ #[.text "Let "] ++ joinRichTextAnd varAtoms ++
        #[.text " be "] ++ (← defAtomText dn noun) ++ #[.text "."]
      eng := eng.push s!"  Let {formatEnglishList vs.toList} be {noun}."
    for (tyStr, vs) in otherGroups do
      let vList := formatEnglishList vs.toList
      let varAtoms := vs.toList.map fun v => varAtomText v tyStr
      ui := addSep ui ++ #[.text "Let "] ++ joinRichTextAnd varAtoms ++
        #[.text " : ", .math tyStr, .text "."]
      eng := eng.push s!"  Let {vList} : {tyStr}."
    if !hyps.isEmpty then
      ui := addSep ui ++ #[.text "Suppose that "] ++
        joinRichTextAnd (hyps.toList.map hypAtomText) ++ #[.text "."]
      eng := eng.push s!"  Suppose that {formatEnglishList hyps.toList}."
    ui := addSep ui ++ #[.text "Then ", .math bodyStr, .text "."]
    eng := eng.push s!"  Then {bodyStr}."
    let rawTitle := declName.getString!
    let reserved := [
      "where", "proof", "class", "instance", "open", "namespace", "end", "import",
      "section", "variable", "universe", "return", "while", "try", "catch", "finally", "forall"
    ]
    let fallback :=
      if (rawTitle.splitOn "_").any (fun w => reserved.contains w.toLower) then rawTitle
      else rawTitle.replace "_" " "
    let title := (findByDecl? env declName).map (·.phrase) |>.getD fallback
    let hdr :=
      if role == "example" then "distill example"
      else s!"distill {if role == "lemma" then "lemma" else "theorem"} {title}"
    return (ui, hdr ++ "\n" ++ String.intercalate "\n" eng.toList)

/-- Render the canonical Lean 4 declaration header (`@[distill_name ...]\ntheorem ... := by`)
corresponding to a proof declaration. -/
def renderLeanHeader (declName : Name) (declType : Expr) (title? : Option String := none)
    (role : String := "theorem") (currNs : Name := .anonymous) : MetaM String := do
  let localName := declName.replacePrefix currNs .anonymous
  forallBoundedTelescope declType (some (← countExplicitBindersM declType)) fun fvars body => do
    let bStr ← formatFVarBinders fvars true (some body) true
    let bodyStr ← ppExprClean body
    if role == "example" then return s!"example{bStr} : {bodyStr} := by"
    let attr := title?.map (s!"@[distill_name {·}]\n") |>.getD ""
    return s!"{attr}theorem {localName}{bStr} : {bodyStr} := by"

private def formatEnglishNotationLines (nots : Array NotationEntry) : Array String :=
  nots.map fun n =>
    let sym := n.symbol.replace "\\" "\\\\"
    let lp :=
      if n.isTemplate || n.latex != deriveDefaultLatex n.symbol then s!" in LaTeX \"{n.latex}\""
      else ""
    if n.symbol.isEmpty then s!"  LaTeX \"{n.latex}\""
    else
      match n.fixity with
      | "prefix" => s!"  prefix notation \"{sym}\"{lp}"
      | "postfix" => s!"  postfix notation \"{sym}\"{lp}"
      | "constant" => s!"  symbol \"{sym}\"{lp}"
      | _ => s!"  notation \"{sym}\"{lp}"

private def formatLeanNotationLines
    (declName : Name) (nots : Array NotationEntry) : Array String := Id.run do
  let mut out : Array String := #[]
  for n in nots do
    if !n.symbol.isEmpty then
      let sym := n.symbol.replace "\\" "\\\\"
      let line :=
        match n.fixity with
        | "prefix" => s!"prefix:{n.precedence} \"{sym}\" => {declName}"
        | "postfix" => s!"postfix:{n.precedence} \"{sym}\" => {declName}"
        | "constant" => s!"notation \"{sym}\" => {declName}"
        | _ => s!"infixl:{n.precedence} \" {sym} \" => {declName}"
      out := out.push line
    if n.isTemplate || n.symbol.isEmpty || n.latex != deriveDefaultLatex n.symbol then
      let escLatex := n.latex.replace "\\" "\\\\"
      out := out.push s!"attribute [distill_latex \"{escLatex}\"] {declName}"
  return out

/-- Render a non-proof declaration (`def`, `structure`, `inductive`, `axiom`, `opaque`) into UI
`RichText`, canonical `Distill.English` source, and Lean 4 source. -/
def renderNonProofDecl (declName : Name) (role : String) (declType : Expr)
    (title? : Option String) (attachedNotations : Array NotationEntry)
    (leanText? : Option String := none) (declBodyText? : Option String := none)
    (currNs : Name := .anonymous) : MetaM (RichText × String × String) := do
  let env ← getEnv
  let localStr := (declName.replacePrefix currNs .anonymous).toString
  let shortTitle := title?.getD localStr
  let syms := attachedNotations.filterMap fun n =>
    if n.symbol.isEmpty then none else some n.symbol
  let notUi : RichText :=
    if syms.isEmpty then #[]
    else #[.text "  (notation ", .math (String.intercalate ", " syms.toList), .text ")"]
  let engNots := formatEnglishNotationLines attachedNotations
  let leanNots := formatLeanNotationLines declName attachedNotations
  let attrLine := title?.map (s!"@[distill_name {·}]\n") |>.getD ""
  let engAttr :=
    match title? with
    | some t =>
      if t.trimAscii.toString != localStr then s!"\nattribute [distill_name {t}] {localStr}"
      else ""
    | none => ""
  let appendLeanNots (base : String) :=
    if leanNots.isEmpty then base else base ++ "\n" ++ String.intercalate "\n" leanNots.toList
  match env.find? declName with
  | some (.defnInfo di) =>
    lambdaTelescope di.value fun fvars body => do
      let bStr ← formatFVarBinders fvars
      let retStr ← ppExprClean (← instantiateMVars (← inferType body))
      let bodyStr ← ppExprClean (← instantiateMVars body)
      let isCompiledRec := body.getUsedConstants.any fun c =>
        Lean.isAuxRecursor env c || Lean.isRecCore env c || Lean.Meta.isMatcherCore env c
      let (uiBody, eng) :=
        match isCompiledRec, declBodyText? with
        | true, some stripped =>
          let hdr := s!"distill def {localStr} {stripped}"
          let engStr :=
            if engNots.isEmpty then hdr else hdr ++ "\n" ++ String.intercalate "\n" engNots.toList
          (s!"{declName} {stripped}", engStr)
        | _, _ =>
          let lines :=
            #[s!"distill def {localStr}{bStr}"] ++ engNots ++ #[s!"  : {retStr} := {bodyStr}"]
          (s!"{declName}{bStr} : {retStr} := {bodyStr}", String.intercalate "\n" lines.toList)
      let fallbackLean := appendLeanNots s!"{attrLine}def {localStr}{bStr} : {retStr} := {bodyStr}"
      return (
        #[.text s!"Define {shortTitle}: ", .math uiBody] ++ notUi,
        eng ++ engAttr,
        leanText?.getD fallbackLean
      )
  | some (.inductInfo ind) =>
    if role == "structure" || isStructure env declName then
      let (pPart, fieldLines) ←
        forallBoundedTelescope ind.type (some ind.numParams) fun pfvars _ => do
        let pStr ← formatFVarBinders pfvars false
        let mut fls : Array String := #[]
        for fn in getStructureFields env declName do
          if let some pi := env.find? (declName ++ fn) then
            let ftStr ← forallBoundedTelescope pi.type (some (ind.numParams + 1)) fun _ ft =>
              ppExprClean ft
            fls := fls.push s!"  {fn} : {ftStr}"
        return (pStr, fls)
      let uiFields := String.intercalate "; " (fieldLines.toList.map (·.trimAscii.toString))
      let engLines := #[s!"distill structure {localStr}{pPart}", "where"] ++ fieldLines
      let eng := String.intercalate "\n" engLines.toList ++ engAttr
      let leanBase :=
        s!"{attrLine}structure {localStr}{pPart} where\n" ++
        String.intercalate "\n" fieldLines.toList
      return (
        #[.text s!"Structure {shortTitle} with fields: ", .math uiFields] ++ notUi,
        eng,
        leanText?.getD (appendLeanNots leanBase)
      )
    else
      let (pPart, ctorLines) ←
        forallBoundedTelescope ind.type (some ind.numParams) fun pfvars _ => do
        let pStr ← formatFVarBinders pfvars false
        let mut cls : Array String := #[]
        for cn in ind.ctors do
          if let some ci := env.find? cn then
            let ctStr ← forallBoundedTelescope ci.type (some ind.numParams) fun _ ct =>
              ppExprClean ct
            cls := cls.push s!"  | {cn.getString!} : {ctStr}"
        return (pStr, cls)
      let uiCtorList := ctorLines.toList.map fun l =>
        let t := l.trimAscii.toString
        if t.startsWith "| " then (t.drop 2).toString else t
      let uiCtors := String.intercalate " | " uiCtorList
      let engLines := #[s!"distill inductive {localStr}{pPart} where"] ++ ctorLines
      let eng := String.intercalate "\n" engLines.toList ++ engAttr
      let leanBase :=
        s!"{attrLine}inductive {localStr}{pPart} where\n" ++
        String.intercalate "\n" ctorLines.toList
      return (
        #[.text s!"Inductive type {shortTitle}: ", .math uiCtors] ++ notUi,
        eng,
        leanText?.getD leanBase
      )
  | other =>
    let tyStr ← ppExprClean declType
    let uPart :=
      match other with
      | some (.axiomInfo ai) =>
        if ai.levelParams.isEmpty then ""
        else ".{" ++ String.intercalate ", " (ai.levelParams.map toString) ++ "}"
      | _ => ""
    let kw := if role == "axiom" then "axiom" else "def"
    let engHead :=
      if role == "axiom" then s!"axiom {localStr}{uPart} : {tyStr}"
      else s!"distill def {localStr} : {tyStr}"
    return (
      #[.text s!"{role.capitalize} {shortTitle}: ", .math tyStr] ++ notUi,
      engHead ++ engAttr,
      leanText?.getD s!"{kw} {localStr}{uPart} : {tyStr}"
    )

private def splitReplaceAtom (seg pat : String) (atom : RichText) : Option RichText :=
  match seg.splitOn pat with
  | [_] | [] => none
  | hd :: tl =>
    some (tl.foldl (init := #[.text hd]) fun acc t => acc ++ atom ++ #[.text t])

/-- Enrich an English-authored proof sentence with hoverable `AtomInfo` nodes for referenced
definitions (`definition of ...`), theorems (`by ...`), local claims (`this lemma`), and
extensionality tactics. -/
private def renderEnglishStepRichText (raw : String) : MetaM RichText := do
  let env ← getEnv
  let lctx ← getLCtx
  let stops : List Char := [',', '.', ';', ')', ']', ':']
  let enrichPlain (seg : String) : MetaM RichText := do
    if seg.isEmpty then return #[]
    let extPats := [
      ("set extensionality", "extensionality",
        "Prove set equality by showing mutual inclusion (both subsets).",
        "apply Distill.Set.ext"),
      ("extensionality", "extensionality",
        "Prove equality by showing both objects have the same elements or inclusions.",
        "apply Distill.Set.ext")
    ]
    for (pat, title, summ, sig) in extPats do
      let info : AtomInfo := {
        kind := .tactic
        title
        summary? := some summ
        leanSignature? := some sig
      }
      if let some rt := splitReplaceAtom seg pat #[.atom info #[.text pat]] then
        return rt
    for phrase in ["this inclusion", "this lemma", "this result", "this claim"] do
      if (seg.splitOn phrase).length > 1 then
        for d in lctx.decls.toList.reverse.filterMap id do
          let isLocalForall ←
            if !d.isImplementationDetail then
              let isP ← try isProp d.type catch _ => pure false
              let isF ← try pure (← whnf d.type).isForall catch _ => pure false
              pure (isP && isF)
            else pure false
          if isLocalForall then
            let tyStr ← try ppExprClean d.type catch _ => pure ""
            let nm := toString d.userName.eraseMacroScopes
            let info : AtomInfo := {
              kind := .theorem
              title := nm
              leanName? := some nm
              summary? := some s!"Local lemma: ${tyStr}$"
              leanSignature? := some s!"have {nm} : {tyStr}"
            }
            if let some rt := splitReplaceAtom seg phrase #[.atom info #[.text phrase]] then
              return rt
    match seg.splitOn "by " with
    | hd :: tl@(_ :: _) =>
      let mut acc : RichText := #[.text hd]
      for bseg in tl do
        acc := acc.push (.text "by ")
        let cs := bseg.toList
        let pChars := cs.takeWhile (!stops.contains ·)
        let rawSeg := String.ofList pChars
        let phrase := rawSeg.trimAscii.toString
        let rest := String.ofList (cs.drop pChars.length)
        if let some e := findByPhrase? env phrase then
          acc := acc ++ (← thmAtomText e.declName phrase)
          if rawSeg.endsWith " " then acc := acc.push (.text " ")
        else
          acc := acc.push (.text rawSeg)
        if !rest.isEmpty then acc := acc.push (.text rest)
      return acc
    | _ => return #[.text seg]
  let marker := "definition of "
  match raw.splitOn marker with
  | [_] | [] => enrichPlain raw
  | hd :: tl =>
    let mut out ← enrichPlain hd
    for seg in tl do
      let cs := seg.toList
      let pChars := cs.takeWhile (!stops.contains ·)
      let phrase := (String.ofList pChars).trimAscii.toString
      let rest := String.ofList (cs.drop pChars.length)
      let atomRt ←
        match findByPhrase? env phrase with
        | some e => defAtomText e.declName (marker ++ phrase)
        | none => pure #[.text (marker ++ phrase)]
      out := out ++ atomRt
      if !rest.isEmpty then out := out ++ (← enrichPlain rest)
    return out

/-- Attach persistent IDs, spans, anchor hashes, and hoverable `RichText` to generated child
steps recorded during elaboration of a parent step, nesting depth-1 children under their
immediately preceding depth-0 generated parent. -/
private def enrichGeneratedChildren (parentId : String) (span : RpcSpan)
    (raws : Array InteractiveStep) (st? : Option ExtractedStep) : IO (Array InteractiveStep) := do
  if raws.isEmpty then return #[]
  let enrichOne (g : InteractiveStep) (i : Nat) (rt : RichText) : InteractiveStep :=
    let hash := computeAnchorHash g.kind.toWire (g.englishSource?.getD "") (g.leanSource?.getD "")
    { g with id := s!"{parentId}:gen:{i}", leanSpans := #[span], text := rt, anchorHash := hash }
  let built ←
    match st? with
    | some st =>
      let lctxB :=
        (st.goalsBefore.head?.bind fun g => st.mctxBefore.findDecl? g).map (·.lctx) |>.getD {}
      try
        ({ st.ctx with mctx := st.mctxBefore }).runMetaM lctxB do
          raws.mapIdxM fun i (g : InteractiveStep) => do
            let rt ← renderEnglishStepRichText (g.englishSource?.getD "")
            pure (enrichOne g i rt)
      catch _ =>
        pure (raws.mapIdx fun i g => enrichOne g i g.text)
    | none =>
      pure (raws.mapIdx fun i g => enrichOne g i g.text)
  let mut roots : Array InteractiveStep := #[]
  for step in built do
    if step.nestingDepth > 0 && !roots.isEmpty then
      let p := roots.back!
      let updated := { p with children := p.children.push step, hasExpansion := true }
      roots := roots.set! (roots.size - 1) updated
    else
      roots := roots.push step
  return roots

/-- Render a `PlannedStep` (and recursively all its children) into an `InteractiveStep` with
persistent IDs, `anchorHash`, UI `RichText`, canonical `englishSource?`, and `leanSource?`. -/
partial def renderPlannedStep (declName : Name) (ctx : ContextInfo) (pstep : PlannedStep)
    (pathPrefix : List Nat := []) (isFirstBranch : Bool := false) : IO InteractiveStep := do
  let path := pathPrefix ++ [pstep.idx]
  let stepId := makeDocumentId (toString declName) path
  let mut renderedChildren : Array InteractiveStep := #[]
  let mut seenBr := false
  for c in pstep.children do
    let isBr :=
      match c.action with
      | .branchContainer _ _ => true
      | _ => false
    let rc ← renderPlannedStep declName ctx c path (isFirstBranch := isBr && !seenBr)
    renderedChildren := renderedChildren.push rc
    if isBr then seenBr := true
  let renderedGrouped ← pstep.groupedChildren.mapM fun c =>
    renderPlannedStep declName ctx c (path ++ [99])
  let sp0 := pstep.spans[0]?.getD { startLine := 0, startChar := 0, endLine := 0, endChar := 0 }
  let genChildren ← enrichGeneratedChildren stepId sp0 pstep.generatedChildren pstep.primaryStep?
  let baseChildren := if !renderedChildren.isEmpty then renderedChildren else renderedGrouped
  let allChildren := baseChildren ++ genChildren
  let goalFp :=
    match pstep.primaryStep? with
    | some st => s!"{st.goalsBefore.length}->{st.goalsAfter.length}"
    | none => "term"
  let mkStep (kind : StepKind) (anchorText : String) (text : RichText)
      (englishSource? : Option String)
      (leanSource? : Option String := some pstep.rawSource)
      (sourceMode : StepSourceMode := .lean)
      (children : Array InteractiveStep := #[])
      (hasExpansion : Bool := false)
      (originRelation : String := "direct")
      (nodeIds : Array Nat := #[])
      (tactic? : Option String := some pstep.rawSource) : InteractiveStep := {
    id := stepId
    anchorHash := computeAnchorHash kind.toWire anchorText goalFp
    kind
    text
    leanSpans := pstep.spans
    originRelation
    nodeIds
    nestingDepth := pathPrefix.length
    tactic?
    sourceMode
    origin := pstep.origin
    folded := pstep.folded
    englishSource?
    leanSource?
    children
    hasExpansion
    verifiedGivenAdmitted := pstep.admittedDeps
    admitted := pstep.isAdmitted || children.any (·.admitted)
  }
  let appendReason (ui : RichText) (eng : String)
      (citedThms : Array CitedThm) (concept? : Option (Name × String)) :
      MetaM (RichText × String) := do
    if !citedThms.isEmpty then
      let (allStmt, atoms, names) ← formatCitations citedThms
      let conn := if allStmt then " since " else " by "
      return (ui ++ #[.text conn] ++ atoms ++ #[.text "."], eng ++ s!"{conn}{names}.")
    else if let some (defName, phrase) := concept? then
      let defAtom ← defAtomText defName s!"definition of {phrase}"
      let uiOut := ui ++ #[.text " by the "] ++ defAtom ++ #[.text "."]
      return (uiOut, eng ++ s!" by the definition of {phrase}.")
    else
      return (ui ++ #[.text "."], eng ++ ".")
  match pstep.action with
  | .englishRaw raw =>
    let (uiText, leanEq?, kind) ←
      match pstep.primaryStep? with
      | some step =>
        let ciB : ContextInfo := { step.ctx with mctx := step.mctxBefore }
        let ciA : ContextInfo := { step.ctx with mctx := step.mctxAfter }
        let gB? := step.goalsBefore.head?.bind fun g => step.mctxBefore.findDecl? g
        let gA? := step.goalsAfter.head?.bind fun g => step.mctxAfter.findDecl? g
        let lctxB := gB?.map (·.lctx) |>.getD {}
        let lctxA := gA?.map (·.lctx) |>.getD lctxB
        let introduced := newlyIntroducedDeclsPlan lctxB lctxA
        let targetSame ←
          match gB?, gA? with
          | some a, some b => try ciA.runMetaM lctxA (isDefEq a.type b.type) catch _ => pure false
          | _, _ => pure false
        let haveDecls := if targetSame then introduced else introduced.filter (·.value?.isSome)
        let introOnly := if targetSame then #[] else introduced.filter (·.value?.isNone)
        let leanEq? :=
          if step.recordedLeanTactics.isEmpty then none
          else some (String.intercalate "\n" step.recordedLeanTactics.toList)
        let ui ←
          try ciB.runMetaM lctxB (renderEnglishStepRichText raw) catch _ => pure #[.text raw]
        let k : StepKind :=
          if !renderedChildren.isEmpty then .goal
          else if step.goalsAfter.isEmpty then .close
          else if !introOnly.isEmpty && haveDecls.isEmpty then .intro
          else if !haveDecls.isEmpty then .«have»
          else .step
        pure (ui, leanEq?, k)
      | none => pure (#[.text raw], none, .step)
    return mkStep kind raw uiText (some raw) leanEq? .english
      allChildren (!allChildren.isEmpty) "1:1" #[pstep.idx] (some raw)
  | .gap =>
    return mkStep .gap "sorry" #[.text "Proof omitted (gap)."]
      (some "Proof omitted.") (some "sorry") (sourceMode := pstep.sourceMode)
  | .branchContainer label caseHyps =>
    if !caseHyps.isEmpty then
      let verb := if caseHyps.size == 1 then "holds" else "hold"
      let ui := #[.text "Case "] ++ joinRichTextAnd (caseHyps.toList.map hypAtomText) ++
        #[.text s!" {verb}."]
      let eng := s!"Case {formatEnglishList caseHyps.toList} {verb}."
      return mkStep .branch eng ui (some eng)
        (children := allChildren) (hasExpansion := !allChildren.isEmpty)
        (originRelation := "1:N") (nodeIds := #[pstep.idx])
    let pfx :=
      if isFirstBranch || pstep.idx == 0 then "First, we show that " else "Next, we show that "
    let ui :=
      if label.isEmpty then #[.text "Subgoal:"] else #[.text pfx, .math label, .text "."]
    let eng? := if label.isEmpty then none else some s!"{pfx}{label}."
    return mkStep .branch label ui eng?
      (children := allChildren) (hasExpansion := !allChildren.isEmpty)
      (originRelation := "1:N") (nodeIds := #[pstep.idx])
  | .introduce items =>
    let itemEng : IntroItem → String
      | .var _ nm | .varMem _ nm => s!"Let {nm}."
      | .prop _ ps => s!"Suppose that {ps}."
    let (uiText, engSrc) : RichText × String :=
      match items.toList with
      | [] => (#[.text "Introduce the goal variables."], pstep.rawSource)
      | [.varMem _ memStr] => (#[.text "Let ", .math memStr, .text "."], s!"Let {memStr}.")
      | _ =>
        let eng := String.intercalate "\n" (items.toList.map itemEng)
        let vars := items.filterMap fun
          | .var _ nm => some nm
          | _ => none
        let props := items.filterMap fun
          | .prop _ ps => some ps
          | _ => none
        let ordered := (items.foldl (init := (false, true)) fun (seenProp, ok) it =>
          match it with
          | .prop _ _ => (true, ok)
          | _ => (seenProp, ok && !seenProp)).2
        let isVarsThenProps := vars.size + props.size == items.size && ordered
        if isVarsThenProps then
          let vUi := joinRichTextAnd (vars.toList.map fun v => #[.math v])
          let pUi := joinRichTextAnd (props.toList.map fun p => #[.math p])
          let ui :=
            if !vars.isEmpty && !props.isEmpty then
              #[.text "Let "] ++ vUi ++ #[.text " and suppose that "] ++ pUi ++ #[.text "."]
            else if !vars.isEmpty then
              #[.text "Let "] ++ vUi ++ #[.text "."]
            else
              #[.text "Suppose that "] ++ pUi ++ #[.text "."]
          (ui, eng)
        else
          let ui := items.foldl (init := #[]) fun acc it =>
            let sep : RichText := if acc.isEmpty then #[] else #[.text " "]
            match it with
            | .var _ nm | .varMem _ nm => acc ++ sep ++ #[.text "Let ", .math nm, .text "."]
            | .prop _ ps => acc ++ sep ++ #[.text "Suppose that ", .math ps, .text "."]
          (ui, eng)
    let rel := if !renderedGrouped.isEmpty then "N:1" else "1:1"
    return mkStep .intro engSrc uiText (some engSrc)
      (children := allChildren) (hasExpansion := !allChildren.isEmpty)
      (originRelation := rel) (nodeIds := #[pstep.idx])
  | .goalStep targetStr citedThms =>
    let (ui, eng) ← ctx.runMetaM {} do
      if !citedThms.isEmpty then
        let (_, atoms, _) ← formatCitations citedThms
        let uiOut := #[.text "We show that ", .math targetStr, .text " (by "] ++
          atoms ++ #[.text ")."]
        return (uiOut, s!"We show that {targetStr}.")
      else
        return (#[.text "We show that ", .math targetStr, .text "."], s!"We show that {targetStr}.")
    return mkStep .goal targetStr ui (some eng)
      (children := allChildren) (hasExpansion := !allChildren.isEmpty)
  | .derive claimStrs citedProps citedThms concept? isSimilar =>
    let (uiText, engSrc0) ← ctx.runMetaM {} do
      let claimText := formatEnglishList claimStrs.toList
      let claimUi := joinRichTextAnd (claimStrs.toList.map fun c => #[.math c])
      let (ui0, eng0) :=
        if !citedProps.isEmpty then
          let lead := if isSimilar then "Similarly, because " else "Because "
          let ui := #[.text lead] ++ joinRichTextAnd (citedProps.toList.map hypAtomText) ++
            #[.text ", we have that "] ++ claimUi
          (ui, s!"{lead}{formatEnglishList citedProps.toList}, we have that {claimText}")
        else
          let lead := if isSimilar then "Similarly, we have that " else "We have that "
          (#[.text lead] ++ claimUi, s!"{lead}{claimText}")
      if !allChildren.isEmpty then return (ui0 ++ #[.text "."], eng0 ++ ".")
      else appendReason ui0 eng0 citedThms concept?
    let canInlineKids :=
      !allChildren.isEmpty &&
      allChildren.all fun c =>
        c.kind.isInlinableChild &&
        (c.children.filter (·.origin != .generated)).isEmpty &&
        c.englishSource?.isSome
    let engSrc :=
      if canInlineKids then
        let subSteps := allChildren.toList.filterMap fun c =>
          c.englishSource?.map fun r =>
            let t := r.trimAscii.toString
            if t.endsWith "." then (t.dropEnd 1).toString else t
        if !subSteps.isEmpty then
          let claims := formatEnglishList claimStrs.toList
          s!"Observe that {claims} : {String.intercalate "; " subSteps}."
        else engSrc0
      else engSrc0
    return mkStep .«have» engSrc uiText (some engSrc)
      (children := allChildren) (hasExpansion := !allChildren.isEmpty)
  | .splitGoal subgoalStrs extDecl? citedThms allSubgoalsSubset =>
    let (uiText, engSrc) ← ctx.runMetaM {} do
      if let some (extName, label) := extDecl? then
        let atom ← thmAtomText extName label
        if subgoalStrs.size == 2 && allSubgoalsSubset then
          let ui := #[.text "By "] ++ atom ++ #[.text ", we show both inclusions: ",
            .math subgoalStrs[0]!, .text " and ", .math subgoalStrs[1]!, .text "."]
          return (ui, "We show both inclusions.")
        else if subgoalStrs.size == 2 then
          let ui := #[.text "By "] ++ atom ++ #[.text ", we show both parts: ",
            .math subgoalStrs[0]!, .text " and ", .math subgoalStrs[1]!, .text "."]
          return (ui, "We prove both parts.")
        else
          let ui := #[.text "By "] ++ atom ++ #[.text ", we apply extensionality."]
          return (ui, "We apply extensionality.")
      else
        let nP := if !subgoalStrs.isEmpty then subgoalStrs.size else allChildren.size
        let pPhrase := if nP == 2 then "We prove both parts" else "We prove all parts"
        let numbered := subgoalStrs.toList.mapIdx fun i g => #[.text s!"({i + 1}) ", .math g]
        let (leadUi, leadEng) ←
          if !citedThms.isEmpty then
            let (allStmt, atoms, names) ← formatCitations citedThms
            let conn := if allStmt then "Since " else "By "
            let uiLead :=
              if subgoalStrs.isEmpty then #[.text conn] ++ atoms ++ #[.text s!", {pPhrase.toLower}"]
              else #[.text conn] ++ atoms ++ #[.text ", it suffices to show "]
            pure (uiLead, s!"{conn}{names}, {pPhrase.toLower}")
          else
            let uiLead :=
              if subgoalStrs.isEmpty then #[.text pPhrase]
              else #[.text "It suffices to show "]
            pure (uiLead, pPhrase)
        let ui :=
          if subgoalStrs.isEmpty then leadUi ++ #[.text "."]
          else leadUi ++ joinRichTextAnd numbered ++ #[.text "."]
        return (ui, s!"{leadEng}.")
    return mkStep .split engSrc uiText (some engSrc)
      (children := allChildren) (hasExpansion := !allChildren.isEmpty)
  | .reduce afterTarget citedThms concept? =>
    let (uiText, engSrc) ← ctx.runMetaM {} do
      if !citedThms.isEmpty then
        let (allStmt, atoms, names) ← formatCitations citedThms
        let lead := if allStmt then "Since " else "By "
        let ui := #[.text lead] ++ atoms ++
          #[.text ", it suffices to show that ", .math afterTarget, .text "."]
        return (ui, s!"{lead}{names}, it suffices to show that {afterTarget}.")
      else if let some (defName, phrase) := concept? then
        let ui := #[.text "By the definition of "] ++ (← defAtomText defName phrase) ++
          #[.text ", it suffices to show that ", .math afterTarget, .text "."]
        return (ui, s!"By the definition of {phrase}, it suffices to show that {afterTarget}.")
      else
        let ui := #[.text "It suffices to show that ", .math afterTarget, .text "."]
        return (ui, s!"It suffices to show that {afterTarget}.")
    return mkStep .unfold engSrc uiText (some engSrc)
  | .conclude targetStr citedProps citedThms concept? isAssumption isProjection =>
    let (uiText, engSrc) ← ctx.runMetaM {} do
      if isAssumption && citedThms.isEmpty && concept?.isNone then
        let ui := #[.text "We already know that "] ++ hypAtomText targetStr ++
          #[.text ", which is what we needed to show."]
        return (ui, s!"Therefore, {targetStr}.")
      if isProjection && citedThms.isEmpty && concept?.isNone then
        let ui := #[.text "In particular, "] ++ hypAtomText targetStr ++ #[.text "."]
        return (ui, s!"In particular, {targetStr}.")
      let hasRawName := citedThms.any fun ct =>
        match ct.display with
        | .rawName _ => true
        | _ => false
      if hasRawName then
        let (_, atoms, names) ← formatCitations citedThms
        if !citedProps.isEmpty then
          let ui := #[.text "By "] ++ atoms ++ #[.text ", since "] ++
            joinRichTextAnd (citedProps.toList.map hypAtomText) ++
            #[.text ", ", .math targetStr, .text "."]
          return (ui, s!"By {names}, since {formatEnglishList citedProps.toList}, {targetStr}.")
        else
          let ui := #[.text "By "] ++ atoms ++ #[.text ", ", .math targetStr, .text "."]
          return (ui, s!"By {names}, {targetStr}.")
      let (ui0, eng0) :=
        if !citedProps.isEmpty then
          let ui := #[.text "Since "] ++ joinRichTextAnd (citedProps.toList.map hypAtomText) ++
            #[.text ", ", .math targetStr]
          (ui, s!"Since {formatEnglishList citedProps.toList}, {targetStr}")
        else
          (#[.text "Therefore, ", .math targetStr], s!"Therefore, {targetStr}")
      appendReason ui0 eng0 citedThms concept?
    let r := pstep.rawSource.trimAscii.toString
    let leanSrc :=
      if pstep.primaryStep?.isNone && !r.isEmpty &&
         !r.startsWith "exact " && !r.startsWith "apply " then
        s!"exact {r}"
      else pstep.rawSource
    return mkStep .close engSrc uiText (some engSrc) (some leanSrc)
  | .opaqueStep isTerm beforeTarget afterTargets branchHyps splitDisj? =>
    let tacHead :=
      if isTerm then "term"
      else
        let rawTrim := pstep.rawSource.trimAscii.toString
        let tk := rawTrim.takeWhile fun c => c.isAlphanum || c == '_' || c == '\''
        if tk.isEmpty then "tactic" else tk.toString
    let baseUi : RichText :=
      #[.text "This step is proved in Lean (by ", .code tacHead,
        .text "); no English explanation is available."]
    let baseEng :=
      s!"This step is proved in Lean (by {tacHead}); no English explanation is available."
    let hasBranchHyps := afterTargets.size >= 2 && branchHyps.any (!·.isEmpty)
    if let some disjStr := splitDisj? then
      let txt := s!"Since {disjStr}, we consider two cases."
      let ui : RichText := #[.text "Since ", .math disjStr, .text ", we consider two cases."]
      return mkStep .split txt ui (some txt) (some pstep.rawSource)
        (children := allChildren) (hasExpansion := !allChildren.isEmpty)
    if !isTerm && hasBranchHyps && afterTargets.size == 2 && tacHead == "by_cases" then
      let txt := "We consider two cases."
      return mkStep .split txt #[.text txt] (some txt) (some pstep.rawSource)
        (children := allChildren) (hasExpansion := !allChildren.isEmpty)
    let (uiText, engText) : RichText × String :=
      if beforeTarget.isEmpty then
        (baseUi, baseEng)
      else if afterTargets.isEmpty then
        (baseUi ++ #[.text " Goal before: ", .math beforeTarget, .text " (closed)."],
         s!"{baseEng} Goal before: {beforeTarget} (closed).")
      else if afterTargets.size == 1 then
        let g0 := afterTargets[0]!
        (baseUi ++ #[.text " Goal before: ", .math beforeTarget,
          .text ". Goal after: ", .math g0, .text "."],
         s!"{baseEng} Goal before: {beforeTarget}. Goal after: {g0}.")
      else if hasBranchHyps then
        (baseUi ++ #[.text " Goal before: ", .math beforeTarget, .text "."],
         s!"{baseEng} Goal before: {beforeTarget}.")
      else
        let afterUi := joinRichTextAnd (afterTargets.toList.map fun g => #[.math g])
        (baseUi ++ #[.text " Goal before: ", .math beforeTarget,
          .text ". Goals after: "] ++ afterUi ++ #[.text "."],
         let afterList := formatEnglishList afterTargets.toList
         s!"{baseEng} Goal before: {beforeTarget}. Goals after: {afterList}.")
    return mkStep .opaque engText uiText (some engText) (some pstep.rawSource)
      (children := allChildren) (hasExpansion := !allChildren.isEmpty)

private def renderEnglishVarGroup
    (names : Array String) (ty : Expr) (tyStr : String) : MetaM RichText := do
  let env ← getEnv
  let ty ← instantiateMVars ty
  let s := names.size == 1
  let varsMath := joinRichTextAnd (names.toList.map fun v => #[.math v])
  if ty.isProp then
    return varsMath ++ #[.text (if s then " is a proposition" else " are propositions")]
  if ty.isConstOf ``Nat then
    return varsMath ++ #[.text (if s then " is a natural number" else " are natural numbers")]
  if ty.isConstOf ``Int then
    return varsMath ++ #[.text (if s then " is an integer" else " are integers")]
  if ty.isArrow then
    return varsMath ++ #[.text (if s then " is a function " else " are functions "), .math tyStr]
  if let some c := ty.getAppFn.constName? then
    if let some e := findByDecl? env c then
      let phrase := if s then e.phrase else s!"{e.phrase}s"
      return varsMath ++ #[.text (if s then " is a " else " are ")] ++ (← defAtomText c phrase)
  return varsMath ++ #[.text " : ", .math tyStr]

/-- Render a single `MVarId` goal state into a structured Lean + English `GoalContext`. -/
def renderGoalContext
    (ci : ContextInfo) (mctx : MetavarContext) (g : MVarId) : IO (Option GoalContext) := do
  let some md := mctx.findDecl? g | return none
  try
    let gc ← ({ ci with mctx }).runMetaM md.lctx do
      let decls := (md.lctx.decls.toList.filterMap id).filter fun (ld : LocalDecl) =>
        let nm := toString ld.userName.eraseMacroScopes
        !ld.isImplementationDetail && !nm.startsWith "_distill_cite" &&
        !ld.type.hasSorry && !ld.type.getUsedConstants.contains ``sorryAx
      let mut hyps : Array HypContext := #[]
      let mut sortFVars : Std.HashSet FVarId := {}
      let mut propDecls : Array (String × String × Expr) := #[]
      let mut objDecls : Array (FVarId × String × String × Expr × Option String) := #[]
      for ld in decls do
        let nm := toString ld.userName.eraseMacroScopes
        let ty ← instantiateMVars ld.type
        let tyStr ← ppExprClean ty
        let isP ← isProp ty
        let valStr? ← ld.value?.mapM ppExprClean
        hyps := hyps.push {
          name := nm
          leanType := tyStr
          english := #[.math (if isP then tyStr else s!"{nm} : {tyStr}")]
          isProp := isP
          value? := valStr?
        }
        if ty.isSort then
          sortFVars := sortFVars.insert ld.fvarId
        else if isP then
          propDecls := propDecls.push (nm, tyStr, ty)
        else if (← try isClass? ty catch _ => pure none).isNone then
          objDecls := objDecls.push (ld.fvarId, nm, tyStr, ty, valStr?)
      -- Fold bare carrier elements `x : α` into their membership hypothesis `x ∈ S` when present.
      let mut memMerged : Std.HashMap String String := {}
      for (fvObj, nm, _, ty, valStr?) in objDecls do
        if valStr?.isNone then
          let isCarrier :=
            match ty with
            | .fvar fv => sortFVars.contains fv
            | _ => false
          if isCarrier then
            let hit? := propDecls.find? fun (p : String × String × Expr) => isMemOfFVar p.2.2 fvObj
            if let some (hNm, _, _) := hit? then
              memMerged := memMerged.insert nm hNm
      let mut groupOrder : Array String := #[]
      let mut groupNames : Std.HashMap String (Array String) := {}
      let mut groupTypes : Std.HashMap String Expr := {}
      let mut valuedObjs : Array (String × String) := #[]
      for (_, nm, tyStr, ty, valStr?) in objDecls do
        if memMerged.contains nm then continue
        match valStr? with
        | some vStr => valuedObjs := valuedObjs.push (nm, vStr)
        | none =>
          if !groupNames.contains tyStr then
            groupOrder := groupOrder.push tyStr
            groupTypes := groupTypes.insert tyStr ty
          groupNames := groupNames.insert tyStr ((groupNames.getD tyStr #[]).push nm)
      let mut engItems : Array EnglishContextItem := #[]
      let mut idx := 0
      for tyStr in groupOrder do
        let names := groupNames.getD tyStr #[]
        if let some ty := groupTypes[tyStr]? then
          let text ← renderEnglishVarGroup names ty tyStr
          engItems := engItems.push {
            id := s!"obj-{idx}", text, isProp := false, leanNames := names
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
        let linked : Array String := memMerged.toList.foldl (init := #[hNm]) fun acc (v, owner) =>
          if owner == hNm then acc.push v else acc
        engItems := engItems.push {
          id := s!"hyp-{idx}"
          text := #[.math pStr]
          isProp := true
          leanNames := linked
        }
        idx := idx + 1
      let targetStr ← ppExprClean md.type
      return {
        tag := if md.userName.isAnonymous then "" else toString md.userName
        hypotheses := hyps
        englishItems := engItems
        targetLean := targetStr
        targetEnglish := #[.math targetStr]
        englishSummary := #[.text "Goal: ", .math targetStr]
      }
    return some gc
  catch _ => return none

end Distill.Informalize
