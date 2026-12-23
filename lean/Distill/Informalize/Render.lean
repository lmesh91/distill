import Lean
import Distill.Core.StepRender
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

private def variablePhrase (name type : String) : Phrase :=
  let info : AtomInfo := {
    kind := .variable
    title := name
    summary? := some s!"Symbol `{name}` of type `${type}$`"
    leanSignature? := some s!"{name} : {type}"
  }
  { text := #[.atom info #[.math name]], source := name }

/-- Format a sequence of telescope `FVar`s into merged Lean binder groups (e.g. `{A B C : Set α}`).
When `omitAutoTypes := true`, implicit universe/type variables that Lean auto-binds are omitted
if they appear in a later binder or the body. -/
private def formatFVarBinders (fvars : Array Expr) (respectImplicit : Bool := true)
    (body? : Option Expr := none) (omitAutoTypes : Bool := false) : MetaM String := do
  let env ← getEnv
  let mut types : Array Expr := #[]
  for fv in fvars do
    types := types.push (← instantiateMVars (← fv.fvarId!.getDecl).type)
  let mut groups : Array (BinderInfo × String × Array String) := #[]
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
    let info := if respectImplicit then ld.binderInfo else .default
    match groups.back? with
    | some (prevInfo, prevTy, prevNms) =>
      if prevInfo == info && prevTy == tyStr && !info.isInstImplicit then
        groups := groups.set! (groups.size - 1) (prevInfo, prevTy, prevNms.push nm)
      else
        groups := groups.push (info, tyStr, #[nm])
    | none =>
      groups := groups.push (info, tyStr, #[nm])
  let bs := groups.map fun (info, tyStr, nms) =>
    let nmStr := String.intercalate " " nms.toList
    match info with
    | .instImplicit => s!"[{nmStr} : {tyStr}]"
    | .default => s!"({nmStr} : {tyStr})"
    | _ => s!"\{{nmStr} : {tyStr}}"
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
def renderStatement (declName : Name) (declType : Expr) (role : String := "theorem")
    (currNs : Name := .anonymous) (arity? : Option Nat := none) : MetaM (RichText × String) := do
  let env ← getEnv
  let arity ← arity?.getDM (countExplicitBindersM declType)
  forallBoundedTelescope declType (some arity) fun fvars body => do
  let inaccessible := (← fvars.filterM fun x => return hasMadeUpName (← x.fvarId!.getDecl)).map (·.fvarId!)
  withLCtx (← withReadableNames (← getLCtx)) (← getLocalInstances) do
    -- `Let A be a set.` says `A : Set α`, so say it only of a type that means the same.
    let types ← fvars.mapM (·.fvarId!.getDecl)
    let typeVars := types.filter fun d => d.type.isSort && !d.type.isProp
    let namedConst? (ty : Expr) := ty.getAppFn.constName?.bind (findByDecl? env)
    let objects ← types.filterM fun d => return !d.type.isSort && !(← isProp d.type)
    let quantifiesOver (v : Expr) (e : Expr) : Bool :=
      (e.find? fun e => e.isForall && e.bindingDomain! == v).isSome
    let isShown (v : Expr) : Bool :=
      objects.any (fun d => (namedConst? d.type).isNone && d.type.containsFVar v.fvarId!) ||
      types.any (quantifiesOver v ·.type) || quantifiesOver v body
    let saysSameType (ty : Expr) : Bool :=
      -- "a homomorphism" does not say between what.
      if (ty.getAppArgs.filter fun arg => typeVars.any (arg == .fvar ·.fvarId)).size > 1 then false else
      match ty.getAppArgs[0]? with
      | none => true
      | some arg => match typeVars.find? (arg == .fvar ·.fvarId) with
        | none => false
        -- With α and β, "a set" could be about either.
          | some v => typeVars.size == 1 && (v.userName.eraseMacroScopes == `α || !isShown arg)
    -- "Let G be a group" is about a type and its instance.
    let structures ← types.filterMapM fun d => do
      let some said ← conceptOf? d.type [.ofType] | return none
      let #[.fvar g] := said.subjects | return none
      return some (g, d.fvarId, said)
    -- An object that comes after an assumption is introduced after it.
    let mut parts : Array (Array Expr) := #[#[]]
    let mut hasFact := false
    for fv in fvars do
      let ld ← fv.fvarId!.getDecl
      let isFact ← isProp ld.type
      if hasFact && !isFact && !ld.binderInfo.isInstImplicit then
        parts := parts.push #[]
        hasFact := false
      hasFact := hasFact || (isFact && !ld.binderInfo.isInstImplicit)
      parts := parts.modify (parts.size - 1) (·.push fv)
    let mut sentences : Array Phrase := #[]
    for part in parts do
      -- Objects of the same kind are introduced together: what to call the kind, and the names.
      let mut kinds : Array (Phrase × Phrase × String × Array String) := #[]
      let mut otherGroups : Array (String × Array String) := #[]
      let mut hyps : Array Formula := #[]
      let mut (unnamed, elements) : Array String × Array String := (#[], #[])
      -- Everything else is about the types, and the structures on them come next.
      let mut sorts : Array Phrase := #[]
      let mut instances : Array Phrase := #[]
      for fv in part do
        let ld ← fv.fvarId!.getDecl
        let nm := toString ld.userName.eraseMacroScopes
        let ty ← instantiateMVars ld.type
        if structures.any (·.2.1 == ld.fvarId) then continue
        -- Lean works out a type from the objects of that type. If there are none, say it.
        if ty.isSort && !ty.isProp && !structures.any (·.1 == ld.fvarId) then
          if ← objects.anyM fun d =>
            return d.type.containsFVar fv.fvarId! && (← isClass? d.type).isNone then continue
        let isUnnamed := ld.binderInfo.isInstImplicit && inaccessible.contains ld.fvarId
        if let (true, some entry, some carrier) := (isUnnamed, namedConst? ty, ty.getAppArgs[0]?) then
          -- `[Lattice α]` says something about α, and has a name only for Lean.
          let noun := withArticle (← definitionPhrase entry.declName entry.phrase)
          let text := say "Let {x} be {noun}." [("x", mathPhrase (← ppExprClean carrier)), ("noun", noun)]
          let shown ← ppExprClean ty
          let type := if saysSameType ty then " be " ++ noun else " : " ++ mathPhrase shown
          let source := say "Let {x}{type}." [("x", mathPhrase nm), ("type", type)]
          instances := instances.push { text with source := source.source }
          continue
        let isFact ← isProp ty
        let noun? ← if isFact then pure none else match structures.find? (·.1 == ld.fvarId) with
          | some (_, _, said) => pure (some (said.one, said.many))
          | none =>
            if let some said ← typeNoun? ty then pure (some (said.one, said.many))
            else if !saysSameType ty then pure none
            else (namedConst? ty).mapM fun e => do
              return (← definitionPhrase e.declName e.phrase, ← definitionPhrase e.declName (pluralize e.phrase))
        if let some (one, many) := noun? then
          let type ← ppExprClean ty
          kinds := match kinds.findIdx? (·.1.source == one.source) with
            | some i => kinds.modify i fun (a, b, t, vs) => (a, b, t, vs.push nm)
            | none => kinds.push (one, many, type, #[nm])
        else if ty.isSort && !ty.isProp then
          sorts := sorts.push <| say "Let {x} : {type}." [("x", mathPhrase nm), ("type", mathPhrase (← ppExprClean ty))]
        else if isFact && !body.containsFVar fv.fvarId! then
          hyps := hyps.push (← Formula.of ty)
        else
          let tyStr ← ppExprClean ty
          if isUnnamed then unnamed := unnamed.push tyStr
          if ty.isFVar then elements := elements.push tyStr
          otherGroups :=
            if isFact then otherGroups.push (tyStr, #[nm])
            else match otherGroups.findIdx? (·.1 == tyStr) with
              | some i => let (t0, vs) := otherGroups[i]!; otherGroups.set! i (t0, vs.push nm)
              | none => otherGroups.push (tyStr, #[nm])
      sentences := sentences ++ sorts ++ instances
      for (one, many, type, vs) in kinds do
        sentences := sentences.push <| say "Let {xs} be {noun}."
          [("xs", listPhrases (vs.toList.map (variablePhrase · type))),
           ("noun", if vs.size == 1 then withArticle one else many)]
      for (type, vs) in otherGroups do
        let sentence := say "Let {xs} : {type}."
          [("xs", listPhrases (vs.toList.map (variablePhrase · type))), ("type", mathPhrase type)]
        let text := if elements.contains type then
            -- To a reader, a group is a set.
            (say (if vs.size == 1 then "Let {xs} be an element of {type}." else "Let {xs} be elements of {type}.")
              [("xs", listPhrases (vs.toList.map (variablePhrase · type))), ("type", mathPhrase type)]).text
          else if !unnamed.contains type then sentence.text
          else (say "Suppose that {type}." [("type", mathPhrase type)]).text
        sentences := sentences.push { sentence with text }
      if !hyps.isEmpty then
        -- A fact that needs words gets a sentence of its own, so that it is clear where it ends.
        let suppose (facts : List Phrase) : Phrase := say "Suppose that {facts}." [("facts", listPhrases facts)]
        let mut listed := []
        for h in hyps do
          let said ← h.asClaim
          -- "f is injective and g is injective" is as clear as a list of formulas.
          if said.hasWords && !h.isListed then
            unless listed.isEmpty do sentences := sentences.push (suppose listed)
            listed := []
            sentences := sentences.push (suppose [said])
          else listed := listed ++ [← h.asFact]
        unless listed.isEmpty do sentences := sentences.push (suppose listed)
    -- "Then" follows on from something. A claim by itself is stated by itself.
    let said ← sayProp body
    let said ← if said.hasWords then pure said else pure (mathPhrase (← ppClaim body))
    let claim := say "{claim}." [("claim", if sentences.isEmpty then said.capitalize else said)]
    sentences := sentences.push (if sentences.isEmpty then claim else "Then " ++ claim)
    let ui := (joinSentences (sentences.toList.filter (!·.text.isEmpty))).text
    -- "union comm" would lose which one it is, `Set.union_comm` or `Finset.union_comm`.
    let name := (privateToUserName declName).replacePrefix currNs .anonymous
    let name := if name.isAtomic then name.toString.replace "_" " " else name.toString
    let title := (findByDecl? env declName).map (·.phrase) |>.getD name
    let hdr :=
      if role == "example" then "distill example"
      else s!"distill {if role == "lemma" then "lemma" else "theorem"} {title}"
    return (ui, hdr ++ String.join (sentences.toList.map ("\n  " ++ ·.source)))

/-- Render the canonical Lean 4 declaration header (`@[distill_name ...]\ntheorem ... := by`)
corresponding to a proof declaration. The first `arity` of its variables and assumptions come before
the colon, because its proof begins with them. -/
def renderLeanHeader (declName : Name) (declType : Expr) (title? : Option String := none)
    (role : String := "theorem") (currNs : Name := .anonymous) (arity? : Option Nat := none) :
    MetaM String := do
  let localName := declName.replacePrefix currNs .anonymous
  let arity ← match arity? with
    | some arity => pure arity
    | none => countExplicitBindersM declType
  forallBoundedTelescope declType (some arity) fun fvars body => do
    let bStr ← formatFVarBinders fvars true (some body) true
    let bodyStr ← ppClaim body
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
    let isStruct := role == "structure" || isStructure env declName
    let (pPart, memberLines) ←
      forallBoundedTelescope ind.type (some ind.numParams) fun pfvars _ => do
      let pStr ← formatFVarBinders pfvars false
      let mut mls : Array String := #[]
      if isStruct then
        for fn in getStructureFields env declName do
          if let some pi := env.find? (declName ++ fn) then
            let ft ← forallBoundedTelescope pi.type (some (ind.numParams + 1)) fun _ t =>
              ppExprClean t
            mls := mls.push s!"  {fn} : {ft}"
      else
        for cn in ind.ctors do
          if let some ci := env.find? cn then
            let ct ← forallBoundedTelescope ci.type (some ind.numParams) fun _ t => ppExprClean t
            mls := mls.push s!"  | {(match cn with | .str _ s => s | _ => cn.toString)} : {ct}"
      return (pStr, mls)
    let kw := if isStruct then "structure" else "inductive"
    let engHdr :=
      if isStruct then #[s!"distill structure {localStr}{pPart}", "where"]
      else #[s!"distill inductive {localStr}{pPart} where"]
    let eng := String.intercalate "\n" (engHdr ++ memberLines).toList ++ engAttr
    let leanBase :=
      s!"{attrLine}{kw} {localStr}{pPart} where\n" ++ String.intercalate "\n" memberLines.toList
    let (uiLead, uiBody, leanFallback) :=
      if isStruct then
        let fs := String.intercalate "; " (memberLines.toList.map (·.trimAscii.toString))
        (s!"Structure {shortTitle} with fields: ", fs, appendLeanNots leanBase)
      else
        let cs := memberLines.toList.map fun l =>
          let t := l.trimAscii.toString
          if t.startsWith "| " then (t.drop 2).toString else t
        (s!"Inductive type {shortTitle}: ", String.intercalate " | " cs, leanBase)
    return (#[.text uiLead, .math uiBody] ++ notUi, eng, leanText?.getD leanFallback)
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

/-- Enrich the words of an English-authored proof sentence with hoverable `AtomInfo` nodes for referenced
definitions (`definition of ...`), theorems (`by ...`), local claims (`this lemma`), and
extensionality tactics. -/
private def renderEnglishStepRichText (text : RichText) (used : Array Name) : MetaM RichText := do
  let env ← getEnv
  -- Of several things with the same name, the one that the step used.
  let meaningOf (phrase : String) : Option NameEntry :=
    let entries := findByPhrase env phrase
    entries.find? (used.contains ·.declName) <|> entries[0]?
  let lctx ← getLCtx
  let stops : List Char := [',', '.', ';', ')', ']', ':']
  let enrichPlain (seg : String) : MetaM RichText := do
    if seg.isEmpty then return #[]
    -- "extensionality" is the name of a lemma, and is not always after "by".
    for e in used.filterMap (findByDecl? env) do
      if isExtLemma env e.declName then
        for word in [e.phrase, "extensionality"] do
          if let some rt := splitReplaceAtom seg word (← theoremPhrase e.declName word).text then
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
        if let some e := meaningOf phrase then
          acc := acc ++ (← theoremPhrase e.declName phrase).text
          if rawSeg.endsWith " " then acc := acc.push (.text " ")
        else
          acc := acc.push (.text rawSeg)
        if !rest.isEmpty then acc := acc.push (.text rest)
      return acc
    | _ => return #[.text seg]
  let marker := "definition of "
  RichText.mapWords text fun raw => do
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
          match meaningOf phrase with
          | some e => (·.text) <$> definitionPhrase e.declName (marker ++ phrase)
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
  let fallback := raws.mapIdx fun i g => enrichOne g i g.text
  let built ← match st? with
    | some st =>
      let lctxB :=
        (st.goalsBefore.head?.bind fun g => st.mctxBefore.findDecl? g).map (·.lctx) |>.getD {}
      try ({ st.ctx with mctx := st.mctxBefore }).runMetaM lctxB do
        raws.mapIdxM fun i (g : InteractiveStep) =>
          return enrichOne g i (← renderEnglishStepRichText g.text st.usedConstants)
      catch _ => pure fallback
    | none => pure fallback
  let mut roots : Array InteractiveStep := #[]
  for step in built do
    if step.nestingDepth > 0 && !roots.isEmpty then
      let p := roots.back!
      let updated := { p with children := p.children.push step, hasExpansion := true }
      roots := roots.set! (roots.size - 1) updated
    else
      roots := roots.push step
  return roots

/-- The source of a step, which Distill writes itself if it has none. -/
def StepSource.print : StepSource → MetaM String
  | .written text => return text
  | .intro names => return " ".intercalate ("intro" :: names.toList.map toString)
  | .have name claim proof => return s!"have {name} : {← claim.print} := {← proof.print}"
  | .exact proof => return s!"exact {← proof.print}"
  | .term proof => proof.print
  | .both first second => return s!"{← first.print}\n{← second.print}"

/-- Say honestly that a step has no explanation, and what it does to the goal. -/
private def sayUnexplained (tactic : String) (goal? : Option Formula) (branches : Array Branch) :
    MetaM Phrase := do
  let lean := say "This step is proved in Lean (by {tactic}); no English explanation is available."
    [("tactic", { text := #[.code tactic], source := tactic })]
  let goal : Phrase ← goal?.elim (pure {}) (·.asClaim)
  if goal.source.isEmpty then return lean
  let slots := [("lean", lean), ("goal", goal), ("left", ← listFormulas (branches.map (·.goal)))]
  return say (match branches.size with
    | 0 => "{lean} Goal before: {goal} (closed)."
    | 1 => "{lean} Goal before: {goal}. Goal after: {left}."
    | _ =>
      if branches.any (!·.gives.facts.isEmpty) then "{lean} Goal before: {goal}."
      else "{lean} Goal before: {goal}. Goals after: {left}.") slots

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
      | .branch _ | .move (.case ..) => true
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
  -- Formulas are printed where the step was elaborated.
  let ctx := (pstep.primaryStep?.map (·.ctx)).getD ctx
  let source ← ctx.runMetaM {} pstep.source.print
  let traced ← pstep.trace.mapIdxM fun i m => do
    let phrase ← ctx.runMetaM {} m.say
    return {
      id := makeDocumentId (toString declName) (path ++ [98, i]), kind := .detail, text := phrase.text
      anchorHash := computeAnchorHash StepKind.detail.toWire phrase.source goalFp
      leanSpans := pstep.spans, nestingDepth := path.length, origin := .generated, folded := true
      englishSource? := some phrase.source : InteractiveStep }
  let mkStep (kind : StepKind) (phrase : Phrase) (leanSource? : Option String := some source)
      (englishSource? : Option String := some phrase.source)
      (sourceMode : StepSourceMode := .lean)
      (children : Array InteractiveStep := allChildren)
      (originRelation : String := "direct")
      (nodeIds : Array Nat := #[]) (tactic : String := source) : InteractiveStep := {
    id := stepId, anchorHash := computeAnchorHash kind.toWire phrase.source goalFp
    kind, text := phrase.text
    leanSpans := pstep.spans, originRelation, nodeIds, nestingDepth := pathPrefix.length
    tactic? := some tactic
    sourceMode, origin := pstep.origin, folded := pstep.folded, englishSource?, leanSource?
    children := children ++ traced, hasExpansion := !(children ++ traced).isEmpty, verifiedGivenAdmitted := pstep.admittedDeps
    admitted := pstep.isAdmitted || children.any (·.admitted)
  }
  match pstep.action with
  | .english raw =>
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
          try ciB.runMetaM lctxB (renderEnglishStepRichText step.written step.usedConstants)
          catch _ => pure step.written
        let k : StepKind :=
          if !renderedChildren.isEmpty then .goal
          else if step.goalsAfter.isEmpty then .close
          else if !introOnly.isEmpty && haveDecls.isEmpty then .intro
          else if !haveDecls.isEmpty then .«have»
          else .step
        pure (ui, leanEq?, k)
      | none => pure (#[.text raw], none, .step)
    let step := mkStep kind { text := uiText, source := raw } leanEq? (sourceMode := .english)
      (originRelation := "1:1") (nodeIds := #[pstep.idx]) (tactic := raw)
    return { step with leanFrame? := pstep.primaryStep?.bind (·.leanFrame?) }
  | .branch goal? =>
    let goal : Phrase ← ctx.runMetaM {} do goal?.elim (pure {}) (·.asClaim)
    if goal.source.isEmpty then
      return mkStep .branch "Subgoal:" (englishSource? := none)
        (originRelation := "1:N") (nodeIds := #[pstep.idx])
    let first := isFirstBranch || pstep.idx == 0
    let phrase := say (if first then "First, we show that {goal}." else "Next, we show that {goal}.")
      [("goal", goal)]
    return mkStep .branch phrase (originRelation := "1:N") (nodeIds := #[pstep.idx])
  | .move m =>
    -- The steps inside a claim explain it, so it does not also need a reason.
    let m := match m with
      | .claim claims facts _ manner false =>
        if allChildren.isEmpty then m else .claim claims facts {} manner false
      | m => m
    let phrase ← ctx.runMetaM {} m.say
    match m with
    | .omit => return mkStep .gap phrase (some "sorry") (sourceMode := pstep.sourceMode) (children := #[])
    | .suppose .. | .supposeFor .. | .wlog .. => return mkStep .intro phrase
    | .induct .. => return mkStep .split phrase
    | .inductionCase _ closes =>
      return mkStep (if closes then .close else .branch) phrase
    | .contradiction .. => return mkStep .close phrase
    | .contrapose .. => return mkStep .unfold phrase
    | .introduce items =>
      let phrase := if items.isEmpty then { phrase with source } else phrase
      return mkStep .intro phrase (nodeIds := #[pstep.idx])
        (originRelation := if renderedGrouped.isEmpty then "1:1" else "N:1")
    | .prove .. => return mkStep .goal phrase
    | .split .. | .cases .. => return mkStep .split phrase
    | .case .. => return mkStep .branch phrase (originRelation := "1:N") (nodeIds := #[pstep.idx])
    | .reduce .. => return mkStep .unfold phrase (children := #[])
    | .calculate .. | .addUp .. | .shortened => return mkStep .close phrase
    | .apply .. | .obtain .. => return mkStep .«have» phrase
    | .witness _ _ works => return mkStep (if works then .close else .unfold) phrase
    | .done => return mkStep .close phrase (children := #[])
    | .claim claims _ _ _ closes =>
      if closes then
        let written := source.trimAscii.toString
        let isTactic := written.isEmpty || written.startsWith "exact " || written.startsWith "apply "
        let leanSource := if pstep.primaryStep?.isNone && !isTactic then s!"exact {written}" else source
        return mkStep .close phrase leanSource (children := #[])
      let inlinable := !allChildren.isEmpty && allChildren.all fun c =>
        c.kind.isInlinableChild && c.children.all (·.origin == .generated) && c.englishSource?.isSome
      if !inlinable then return mkStep .«have» phrase
      let steps := allChildren.toList.filterMap fun c => c.englishSource?.map fun s =>
        (s.trimAscii.dropSuffix ".").toString
      let claims ← ctx.runMetaM {} (listFormulas claims)
      return mkStep .«have» { phrase with
        source := s!"Observe that {claims.source} : {"; ".intercalate steps}." }
  | .opaque isTerm goal? =>
    let written := source.trimAscii.toString
    let tactic := (written.takeWhile fun c => c.isAlphanum || c == '_' || c == '\'').toString
    let tactic := if isTerm then "term" else if tactic.isEmpty then "tactic" else tactic
    let input := { tactic, source, goal?, branches := pstep.branches }
    let renderers := distillStepRenderAttr.getValues ctx.env (Name.mkSimple tactic) ++
      distillStepRenderAttr.getValues ctx.env `any
    for render in renderers do
      if let some out ← ctx.runMetaM {} (render input) then return mkStep out.kind out.phrase
    return mkStep .opaque (← ctx.runMetaM {} (sayUnexplained tactic goal? pstep.branches))

private def renderEnglishVarGroup
    (names : Array String) (ty : Expr) (tyStr : String) : MetaM RichText := do
  let env ← getEnv
  let ty ← instantiateMVars ty
  let s := names.size == 1
  let varsMath := (listPhrases (names.toList.map mathPhrase)).text
  let builtIn? : Option (String × String) :=
    if ty.isProp then some (" is a proposition", " are propositions")
    else if ty.isConstOf ``Nat then some (" is a natural number", " are natural numbers")
    else if ty.isConstOf ``Int then some (" is an integer", " are integers")
    else none
  if let some (sg, pl) := builtIn? then
    return varsMath ++ #[.text (if s then sg else pl)]
  if ty.isArrow then
    return varsMath ++ #[.text (if s then " is a function " else " are functions "), .math tyStr]
  if let some c := ty.getAppFn.constName? then
    if let some e := findByDecl? env c then
      let phrase := if s then e.phrase else s!"{e.phrase}s"
      return varsMath ++ #[.text (if s then " is a " else " are ")] ++ (← definitionPhrase c phrase).text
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
      let addItem (arr : Array EnglishContextItem) (pfx : String) (text : RichText)
          (isProp : Bool) (leanNames : Array String) :=
        arr.push { id := s!"{pfx}-{arr.size}", text, isProp, leanNames }
      for tyStr in groupOrder do
        let names := groupNames.getD tyStr #[]
        if let some ty := groupTypes[tyStr]? then
          engItems := addItem engItems "obj" (← renderEnglishVarGroup names ty tyStr) false names
      for (nm, vStr) in valuedObjs do
        engItems := addItem engItems "let" #[.math s!"{nm} = {vStr}"] false #[nm]
      for (hNm, pStr, _) in propDecls do
        let linked : Array String := memMerged.toList.foldl (init := #[hNm]) fun acc (v, owner) =>
          if owner == hNm then acc.push v else acc
        engItems := addItem engItems "hyp" #[.math pStr] true linked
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
