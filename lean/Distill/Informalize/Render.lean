import Lean
import Distill.Core.StepRender
import Distill.Core.Superseded
import Distill.Core.LeanForms
import Distill.Core.Operations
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
  { text := #[.atom info (mathPhrase name).text], source := name }

/-- Format a sequence of telescope `FVar`s into merged Lean binder groups (e.g. `{A B C : Set α}`).
When `omitAutoTypes := true`, implicit universe/type variables that Lean auto-binds are omitted
if they appear in a later binder or the body. -/
def formatFVarBinders (fvars : Array Expr) (respectImplicit : Bool := true)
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
    let tyStr ← if ty.isAppOfArity ``optParam 2 then pure s!"{← ppExprClean ty.appFn!.appArg!} := {← ppExprClean ty.appArg!}"
      else ppExprClean ty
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
    | .strictImplicit => s!"⦃{nmStr} : {tyStr}⦄"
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

/-- `e` without the arguments that Lean finds by itself, which no text shows -/
private partial def withoutFound (env : Environment) (e : Expr) : Expr :=
  e.replace fun e => do
    let .const f _ := e.getAppFn | none
    let type := (← env.find? f).type
    let rec isFound (i : Nat) : Expr → Array Bool
      | .forallE _ t b _ => #[t.isAppOf ``autoParam] ++ isFound (i + 1) b
      | _ => #[]
    let found := isFound 0 type
    let args := e.getAppArgs
    guard <| args.size > 0 && found.any id
    return mkAppN e.getAppFn <| (args.zipIdx.map fun (a, i) => if found[i]?.getD false then mkConst ``True else withoutFound env a)

/-- How the variables and assumptions of a declaration are introduced: "Let x and y be integers.",
"Suppose that x < y." The variables are in context with names that can be shown. `body` is what they
are for. -/
partial def sayIntroductions (fvars : Array Expr) (inaccessible : Array FVarId) (body : Expr)
    (inOrder : Bool := false) (all : Array Expr := fvars) (areMembers : Bool := true) : MetaM (Array Phrase) := do
  -- An object that comes after an assumption is introduced after it.
  let isAssumption (x : Expr) : MetaM Bool := do
    let d ← x.fvarId!.getDecl
    return !d.binderInfo.isInstImplicit && (← isProp d.type)
  if let some first ← fvars.findIdxM? isAssumption then
    if let some later ← (fvars.extract first).findIdxM? fun x => do
        return !(← x.fvarId!.getBinderInfo).isInstImplicit && !(← isAssumption x) then
      return (← sayIntroductions (fvars.extract 0 (first + later)) inaccessible body inOrder all areMembers) ++
        (← sayIntroductions (fvars.extract (first + later)) inaccessible body inOrder all areMembers)
  let env ← getEnv
  let part := fvars
  let decls ← all.mapM (·.fvarId!.getDecl)
  let typeVars := decls.filter fun d => d.type.isSort && !d.type.isProp
  let namedConst? (ty : Expr) := ty.getAppFn.constName?.bind (findByDecl? env)
  let objects ← decls.filterM fun d => return !d.type.isSort && !(← isProp d.type)
  let quantifiesOver (v : Expr) (e : Expr) : Bool :=
    (e.find? fun e => e.isForall && e.bindingDomain! == v).isSome
  let isShown (v : Expr) : Bool :=
    objects.any (fun d => (namedConst? d.type).isNone && d.type.containsFVar v.fvarId!) ||
    decls.any (quantifiesOver v ·.type) || quantifiesOver v body
  -- "Let A be a set" is about elements that nothing else is said about. If `α` is a group, or a function goes from it, this is "a set of elements of α",
  -- as whoever reads the sentence decides it, too (`ambientType?`).
  let rec isOfElements (v : Expr) : Expr → Bool
    | .app (.const (.str _ "Set") _) part => isOfElements v part
    | type => type == v
  let isForSets (v : Expr) : Bool := objects.all fun d => !d.type.containsFVar v.fvarId! || isOfElements v d.type
  -- "Let A be a set" says `A : Set α`, so say it only of a type that means the same.
  let saysSameType (ty : Expr) : Bool :=
    -- "a homomorphism" does not say between what.
    if (ty.getAppArgs.filter fun arg => typeVars.any (arg == .fvar ·.fvarId)).size > 1 then false else
    match ty.getAppArgs[0]? with
    | none => true
    | some arg => match typeVars.find? (arg == .fvar ·.fvarId) with
      | none => false
      -- With α and β, "a set" could be about either.
      | some v => typeVars.size == 1 && isForSets arg && (v.userName.eraseMacroScopes == `α || !isShown arg)
  -- "Let G be a group" is about a type and its instance.
  let structures ← decls.filterMapM fun d => do
    let some said ← conceptOf? d.type [.ofType] | return none
    let #[.fvar g] := said.subjects | return none
    return some (g, d.fvarId, said)
  -- "Let V be a vector space" says that V is a group.
  let inOthers := decls.filter fun d => d.binderInfo.isInstImplicit && decls.any fun other =>
    other.binderInfo.isInstImplicit && other.type.containsFVar d.fvarId
  let structures := structures.filter fun (g, x, _) =>
    !(inOthers.any (·.fvarId == x) && structures.any fun (g', x', _) => g == g' && x != x')
  -- What a type is called, for one object and for several.
  let nounFor? (d : LocalDecl) : MetaM (Option (Phrase × Phrase)) := do
    if let some (_, _, said) := structures.find? (·.1 == d.fvarId) then return some (said.one, said.many)
    if ← isProp d.type then return none
    -- "a set" is enough for a set of things that are nothing in particular.
    if !d.type.getAppArgs.isEmpty && saysSameType d.type then
      if let some e := namedConst? d.type then
        return some (← definitionPhrase e.declName e.phrase, ← definitionPhrase e.declName (pluralize e.phrase))
    if let some said ← typeNoun? d.type then return some (said.one, said.many)
    if saysSameType d.type then
      if let some e := namedConst? d.type then
        return some (← definitionPhrase e.declName e.phrase, ← definitionPhrase e.declName (pluralize e.phrase))
    return (← objectNoun? d.type).map fun said => (said.one, said.many)
  -- "Let A be a set. Let x ∈ A." Nobody has said what `α` is, so "an element of α" would say nothing.
  let partDecls ← part.mapM (·.fvarId!.getDecl)
  let memberOf ← partDecls.zipIdx.filterMapM fun (d, i) => do
    unless areMembers && !inOrder && typeVars.any (d.type == .fvar ·.fvarId) && !structures.any (fun (g, _, _) => d.type == .fvar g) do return none
    -- `∅` does not say what its elements are, and `A` does.
    let isKnown (set : Expr) := !(partDecls.extract i).any (set.containsFVar ·.fvarId) &&
      decls.any fun o => o.fvarId != d.fvarId && set.containsFVar o.fvarId && d.type.fvarId?.any o.type.containsFVar
    let found? := partDecls.findSome? fun h => match h.type.getAppFnArgs with
      | (``Membership.mem, #[_, _, _, set, x]) => if x == .fvar d.fvarId && isKnown set && !body.containsFVar h.fvarId then some (h.fvarId, h.type) else none
      | _ => none
    return found?.map fun (h, fact) => (d.fvarId, h, fact)
  -- Objects of the same kind are introduced together, where the first of them is.
  let mut groups : Array (Phrase × (Array Phrase → Phrase) × String × Array String) := #[]
  let mut hyps : Array Formula := #[]
  for d in partDecls do
    if memberOf.any (·.2.1 == d.fvarId) then continue
    if let some (g, _, said) := structures.find? (·.2.1 == d.fvarId) then
      -- "Let G be a group" has the first one. Each of the others needs a sentence, or an assumption would be missing.
      unless structures.find? (·.1 == g) |>.any (·.2.1 == d.fvarId) do
        let x ← formulaPhrase (.fvar g)
        let sentence := say "Suppose that {x} is {noun}." [("x", x), ("noun", withArticle said.one)]
        groups := groups.push (sentence, fun _ => sentence, "", #[])
      continue
    let isWithin := inOthers.any (·.fvarId == d.fvarId) && structures.any fun (g, x, _) => x != d.fvarId && d.type.containsFVar g
    -- What only Lean needs to know is in the source, and the reader does not see it.
    let isForLean := isWithin || d.binderInfo.isInstImplicit && d.type.getAppFn.constName?.any (isObvious env)
    -- "Let R be a ring" has said that there is a multiplication.
    if d.binderInfo.isInstImplicit then if let .app (.const operation _) (.fvar g) := d.type then
      if structures.any fun (g', x, said) => g == g' && x != d.fvarId && said.concept.decl?.any fun c => (operationsBefore env c).contains operation then
        continue
    let isType := d.type.isSort && !d.type.isProp
    -- Lean works out a type from the objects of that type. If there are none, say it.
    if isType && !structures.any (·.1 == d.fvarId) then
      if ← objects.anyM fun o =>
        return o.type.containsFVar d.fvarId && (← isClass? o.type).isNone then continue
      -- "for all sets A and B of elements of α" says so too.
      if (body.find? fun | .forallE _ t _ _ => !t.isSort && t.containsFVar d.fvarId | _ => false).isSome then continue
    -- What is only in the claim since some words need it, as "congruent modulo b" needs that `b` is positive, is an assumption like any other.
    if (← isProp d.type) && !(withoutFound env body).containsFVar d.fvarId then hyps := hyps.push (← Formula.of d.type); continue
    let shown ← formulaPhrase d.type
    let isUnnamed := d.binderInfo.isInstImplicit && inaccessible.contains d.fvarId
    let (key, sentence) ← match ← nounFor? d, memberOf.find? (·.1 == d.fvarId) with
      | _, some (_, _, fact) =>
        let fact ← formulaPhrase fact
        pure (fact, fun (_ : Array Phrase) => say "Let {fact}." [("fact", fact)])
      | some (one, many), _ => pure (one, fun (xs : Array Phrase) => say "Let {xs} be {noun}."
          [("xs", listPhrases xs.toList), ("noun", if xs.size == 1 then withArticle one else many)])
      | none, _ => pure (shown, fun (xs : Array Phrase) =>
          let sentence := say "Let {xs} : {type}." [("xs", listPhrases xs.toList), ("type", shown)]
          -- An assumption that Lean finds by itself has a name only for Lean.
          if isUnnamed then sentence.shownAs (say "Suppose that {type}." [("type", shown)])
          else sentence)
    let sentence := fun xs => if isForLean then { sentence xs with text := #[] } else sentence xs
    let name := toString d.userName.eraseMacroScopes
    let known? := (groups.findIdx? fun g => g.1.source == key.source && !isUnnamed).filter fun i =>
      !inOrder || i + 1 == groups.size
    groups := match known? with
      | some i => groups.modify i fun (key, sentence, type, names) => (key, sentence, type, names.push name)
      | none => groups.push (key, sentence, shown.source, #[name])
  let mut sentences := groups.map fun (_, sentence, type, names) => sentence (names.map (variablePhrase · type))
  -- A fact that needs words gets a sentence of its own, so that it is clear where it ends.
  let suppose (facts : List Phrase) : Phrase := say "Suppose that {facts}." [("facts", listPhrases facts)]
  let mut listed := []
  let mut parts : Array Expr := #[]
  -- "Suppose that x ∈ A, x ∈ B, and y ∈ C", or "that f and g are injective".
  let supposeAll (facts : List Phrase) (parts : Array Expr) : MetaM Phrase := do
    let parts ← parts.toList.mapM fun p => return (← (← Formula.of p).asFact, ← saidOfOne? p)
    let joined := joinSaid parts
    -- What the words cannot join is written as it is.
    return if joined.length < parts.length && parts.length == facts.length then suppose joined
      else (suppose facts).shownAs (suppose joined)
  for h in hyps do
    let said ← h.asClaim
    if h.isLong then
      unless listed.isEmpty do sentences := sentences.push (← supposeAll listed parts)
      (listed, parts) := ([], #[])
      sentences := sentences.push (suppose [said])
    else (listed, parts) := (listed ++ [← h.asFact], parts ++ h.conjuncts)
  unless listed.isEmpty do sentences := sentences.push (← supposeAll listed parts)
  return sentences

/-- Go under the binders of a declaration, with names that can be shown. -/
def withShownNames (fvars : Array Expr) (k : Array FVarId → MetaM α) : MetaM α := do
  let inaccessible := (← fvars.filterM fun x => return hasMadeUpName (← x.fvarId!.getDecl)).map (·.fvarId!)
  withLCtx (← withReadableNames (← getLCtx)) (← getLocalInstances) (k inaccessible)

/-- What a declaration is called: the words that it was given, or its name. -/
private def titleOf (env : Environment) (declName currNs : Name) : String :=
  -- "union comm" would lose which one it is, `Set.union_comm` or `Finset.union_comm`.
  -- A macro gives its names a mark that nobody wrote.
  let name := (privateToUserName declName).eraseMacroScopes.replacePrefix currNs .anonymous
  let name := if name.isAtomic then name.toString.replace "_" " " else name.toString
  (findByDecl? env declName).map (·.phrase) |>.getD name

/-- With `areMembers`, "Let x ∈ A" says that `x` is there and what it is. That can be less than the theorem says, so who shows it has to read it back.

Render a theorem's statement into UI `RichText` and canonical `Distill.English` header lines. -/
def renderStatement (declName : Name) (declType : Expr) (role : String := "theorem")
    (currNs : Name := .anonymous) (arity? : Option Nat := none) (areMembers : Bool := true) : MetaM (Phrase × String) := do
  let declType := withoutDefaults declType
  forallBoundedTelescope declType (some (← arity?.getDM (countExplicitBindersM declType))) fun fvars body => do
  withShownNames fvars fun inaccessible => do
    let introductions ← sayIntroductions fvars inaccessible body (areMembers := areMembers)
    -- "Then" follows on from something. A claim by itself is stated by itself.
    let said ← sayProp body
    let said ← if said.hasWords then pure said else formulaPhrase body (← ppClaim body)
    -- After "Let n be an integer.", that is "If n is even, …" and not "Then if n is even, …".
    let isAlone := introductions.isEmpty || (said.source.startsWith "if " && introductions.back?.all (·.source.startsWith "Let "))
    let claim := say "{claim}." [("claim", if isAlone then said.capitalize else said)]
    let sentences := introductions.push (if isAlone then claim else "Then " ++ claim)
    let title := titleOf (← getEnv) declName currNs
    let hdr :=
      if role == "example" then "distill example"
      else s!"distill {if role == "lemma" then "lemma" else "theorem"} {title}"
    return (joinSentences sentences.toList,
      hdr ++ String.join (sentences.toList.map ("\n  " ++ ·.source)))

/-- The Lean statement of a theorem, up to its proof: `theorem and_swap (P Q : Prop) … := by`. The first `arity` of
its variables and assumptions come before the colon, because its proof begins with them. It gets as many types as Lean
needs to read it as the same theorem, and if that is never enough, there is no such text. -/
def renderLeanHeader (declName : Name) (declType : Expr) (title? : Option String := none)
    (role : String := "theorem") (currNs : Name := .anonymous) (arity? : Option Nat := none)
    (modifiers : WrittenModifiers := {}) : MetaM (Option Faithful) := do
  let localName := declName.replacePrefix currNs .anonymous
  let arity ← match arity? with
    | some arity => pure arity
    | none => countExplicitBindersM declType
  let write (binders claim : String) : String :=
    if role == "example" then s!"{modifiers.show}example{binders} : {claim} := by" else
      s!"{modifiers.show (title?.map (s!"distill_name {·}")).toArray}theorem {localName}{binders} : {claim} := by"
  for options in id :: moreTypes ++ [allArguments] do
    let (short, long, claim) ← withOptions options <| forallBoundedTelescope declType (some arity) fun fvars body => do
      return (← formatFVarBinders fvars true (some body) (omitAutoTypes := true), ← formatFVarBinders fvars, ← ppClaim body)
    -- `{α : Type _}` need not be written.
    for binders in if short == long then [short] else [short, long] do
      if let some found ← Faithful.statement? declName declType (write binders claim) modifiers (role == "example") then return found
  return none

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
    (raws : Array InteractiveStep) (st? : Option ExtractedStep) (justification? : Option Phrase := none) :
    IO (Array InteractiveStep) := do
  if raws.isEmpty then return #[]
  -- If only one detail says why the claim holds, it is about the whole claim.
  let isWhy (g : InteractiveStep) := (g.kind == .justification || g.kind == .explanationUnavailable) && g.nestingDepth == 0 && g.leanSpans.isEmpty
  -- "Since P, we have that P" is not a reason, and `Move.say` has no words for it.
  let raws := if justification?.any (·.text.isEmpty) && (raws.filter isWhy).size == 1 then raws.filter (!isWhy ·) else raws
  let justification? := justification?.filter fun why => !why.text.isEmpty && (raws.filter isWhy).size == 1
  let enrichOne (g : InteractiveStep) (i : Nat) (rt : RichText) : InteractiveStep :=
    let hash := computeAnchorHash g.kind.toWire (g.englishSource?.getD "") (g.leanSource?.getD "")
    { g with id := s!"{parentId}:gen:{i}", leanSpans := if g.leanSpans.isEmpty then #[span] else g.leanSpans, text := rt, anchorHash := hash }
  let fallback := raws.mapIdx fun i g => enrichOne g i g.text
  let built ← match st? with
    | some st =>
      let lctxB :=
        (st.goalsBefore.head?.bind fun g => st.mctxBefore.findDecl? g).map (·.lctx) |>.getD {}
      try ({ st.ctx with mctx := st.mctxBefore }).runMetaM lctxB do
        raws.mapIdxM fun i (g : InteractiveStep) =>
          match justification? with
          | some why => if !isWhy g then return enrichOne g i (← renderEnglishStepRichText g.text st.usedConstants) else
            -- What was recorded as the reason is known to be one that the step can give. The explanation can say more, and only stands in where nothing was.
            let g : InteractiveStep := if g.kind matches StepKind.justification then g
              else { g with kind := StepKind.justification, englishSource? := some why.source, sourceText? := why.sourceText? }
            return enrichOne g i why.text
          | none => return enrichOne g i (← renderEnglishStepRichText g.text st.usedConstants)
      catch _ => pure fallback
    | none => pure fallback
  return built.foldl (fun roots step => within step.nestingDepth step roots) #[]
where
  /-- What explains a detail comes after it, and is deeper by 1. -/
  within (depth : Nat) (step : InteractiveStep) (roots : Array InteractiveStep) : Array InteractiveStep :=
    match depth, roots.back? with
    | depth + 1, some last => roots.pop.push { last with children := within depth step last.children, hasExpansion := true }
    | _, _ => roots.push step

/-- The source of a step, which Distill writes itself if it has none. -/
def StepSource.print : StepSource → MetaM String
  | .written text => return text
  | .intro names => return " ".intercalate ("intro" :: names.toList.map toString)
  | .have name claim proof => return s!"have {name} : {← claim.print} := {← proof.print}"
  | .exact proof => return s!"exact {← proof.print}"
  | .term proof => proof.print
  | .both first second => return s!"{← first.print}\n{← second.print}"

/-- Whether a step tells the reader something after the steps `before`. A tactic such as `rwa` proves the
same thing twice, for Lean, by two ways to write it that look the same. -/
def _root_.Distill.Core.InteractiveStep.isNews (step : InteractiveStep) (before : Array InteractiveStep) : Bool :=
  let repeats := before.back?.any fun last => joinedLatex last.text == joinedLatex step.text
  !step.text.isEmpty && !(step.children.isEmpty && repeats)

/-- What a step without words of its own rests on, and what is left: "Since P and Q, R by T", or "Since P, it suffices to show that Q by T". This is true of every
proof, whatever it is about, and a reader learns more from it than from its Lean. Nothing, if the step uses nothing that could be said, or splits the goal into cases
with assumptions of their own. -/
private def sayWhatItUses? (goal? : Option Formula) (facts : Array Formula) (reason : Reason) (branches : Array Branch) : MetaM (Option Phrase) := do
  let some goal := goal? | return none
  if facts.isEmpty && reason.isNone then return none
  if branches.isEmpty then return some (← (Move.claim #[goal] facts reason .plain (closes := true)).say)
  if branches.any fun b => !b.gives.facts.isEmpty || !b.gives.objects.isEmpty then return none
  -- An object that is still to be given is nothing to show.
  unless ← branches.allM fun b => return !b.goal.expr.hasExprMVar && (← b.goal.printing (isProp b.goal.expr)) do return none
  if let #[one] := branches then return some (← (Move.reduce one.goal reason facts).say)
  return some (← (Move.split (branches.map (·.goal)) .enough reason).say)

/-- Say honestly that a step has no explanation, and what it does to the goal. -/
private def sayUnexplained (tactic : String) (goal? : Option Formula) (branches : Array Branch) :
    MetaM Phrase := do
  let lean := say "This step is proved in Lean (by {tactic}); no English explanation is available."
    [("tactic", { text := #[.code tactic], source := tactic })]
  let goal : Phrase ← goal?.elim (pure {}) (·.asClaim)
  if goal.source.isEmpty then return lean
  let slots := [("lean", lean), ("goal", goal), ("left", ← listFormulas (branches.map (·.goal)) Formula.asClaim)]
  return say (match branches.size with
    | 0 => "{lean} Goal before: {goal} (closed)."
    | 1 => "{lean} Goal before: {goal}. Goal after: {left}."
    | _ =>
      if branches.any (!·.gives.facts.isEmpty) then "{lean} Goal before: {goal}."
      else "{lean} Goal before: {goal}. Goals after: {left}.") slots

/-- `h.choose` or `S.carrier`: a dot between two letters, and not after a sentence -/
private def hasDottedName (env : Environment) (sentence : String) : Bool :=
  -- `Int.le_antisymm` is a theorem, and where there are no words for it, its name is what there is. `A.mem` and `h.choose` are names of nothing.
  let isKnown (c : Name) := env.contains c && !(`Distill).isPrefixOf c
  let isInName (c : Char) := c.isAlphanum || c == '_' || c == '\'' || c == '.'
  (sentence.split (!isInName ·)).toList.any fun word =>
    let word := (word.dropSuffix ".").toString
    let parts := word.splitOn "."
    parts.length > 1 && parts.all (fun part => !part.isEmpty && part.front.isAlpha) && !isKnown word.toName

/-- Whether something inside is about `h.choose`, an object that nobody has named -/
private partial def isAboutNameless (step : InteractiveStep) : Bool :=
  (String.join (step.text.toList.map (·.plain)) |>.splitOn ".choose").length > 1 || step.children.any isAboutNameless

/-- Whether something inside is said with a formula of logic or with a name from Lean, since there are no words for it. -/
private partial def isHalfInWords (env : Environment) (step : InteractiveStep) : Bool :=
  let said := String.join (step.text.toList.map (·.plain))
  said.any (['∧', '∨', '∃', '∀', '¬'].contains ·) || hasDottedName env said || step.children.any (isHalfInWords env)

/-- What a theorem says, for a reader who asks for more than its name: in the words of its library, or else its statement -/
private def theoremAsDetail (stepId : String) (c : Name) : MetaM InteractiveStep := do
  let phrase ← match citedFact? (← getEnv) c with
    | some fact => pure <| say "We use that {fact}." [("fact", { source := fact, text := factText fact })]
    | none =>
      let isProved := !(← collectAxioms c).contains ``sorryAx
      let statement := (← renderStatement c (← getConstInfo c).type).1
      return ← ofPhrase <| if isProved then say "We use this theorem. {theorem}" [("theorem", statement)]
        else say "We use this theorem, which is not proved yet. {theorem}" [("theorem", statement)]
  ofPhrase phrase
where
  ofPhrase (phrase : Phrase) : MetaM InteractiveStep := return {
    id := s!"{stepId}:{c}", kind := .lemma, text := phrase.text, leanSpans := #[], nestingDepth := 0, origin := .generated, folded := true
    sourceMode := .english, englishSource? := some phrase.source, sourceText? := phrase.sourceText?, leanSource? := some s!"#check {c}" }

/-- A theorem about integers and the same about natural numbers have the same words. -/
private def withoutSame (facts : Array InteractiveStep) : Array InteractiveStep :=
  facts.foldl (fun out f => if out.any (·.englishSource? == f.englishSource?) then out else out.push f) #[]

/-- These theorems, below a step that uses them. The Lean of that step is what comes after them, since it says how they are used. -/
private def withLeanOf (step : InteractiveStep) (more : Array InteractiveStep) : Array InteractiveStep :=
  more.map fun m => if m.kind == .lemma then { m with leanSource? := step.leanSource? <|> m.leanSource? } else m

/-- The details with `more` below the one that says `sentence`, if nothing is below it yet -/
private partial def explainedBy (sentence : String) (more : Array InteractiveStep) (step : InteractiveStep) : InteractiveStep :=
  if step.englishSource? == some sentence && step.children.isEmpty then { step with children := withLeanOf step more, hasExpansion := !more.isEmpty }
  else { step with children := step.children.map (explainedBy sentence more) }

private def isBranch : PlannedAction → Bool
  | .branch _ | .move (.case ..) => true
  | _ => false

/-- Render a `PlannedStep` (and recursively all its children) into an `InteractiveStep` with
persistent IDs, `anchorHash`, UI `RichText`, canonical `englishSource?`, and `leanSource?`. -/
partial def renderPlannedStep (declName : Name) (ctx : ContextInfo) (pstep : PlannedStep)
    (pathPrefix : List Nat := []) (isFirstBranch : Bool := false) : IO InteractiveStep := do
  let path := pathPrefix ++ [pstep.idx]
  let stepId := makeDocumentId (toString declName) path
  let mut renderedChildren : Array InteractiveStep := #[]
  let mut seenBr := false
  for c in pstep.children do
    let isBr := isBranch c.action
    let rc ← renderPlannedStep declName ctx c path (isFirstBranch := isBr && !seenBr)
    if !rc.isNews renderedChildren then continue
    renderedChildren := renderedChildren.push rc
    if isBr then seenBr := true
  let renderedGrouped ← pstep.groupedChildren.mapM fun c =>
    renderPlannedStep declName ctx c (path ++ [99])
  let sp0 := pstep.spans[0]?.getD { startLine := 0, startChar := 0, endLine := 0, endChar := 0 }
  let why? ← match pstep.justification?, pstep.primaryStep? with
    | some move, some step => some <$> step.ctx.runMetaM {} move.say
    | _, _ => pure none
  let mut genChildren ← enrichGeneratedChildren stepId sp0 pstep.generatedChildren pstep.primaryStep? why?
  for (sentence, steps, theorems) in pstep.why do
    let steps ← steps.mapM fun d => renderPlannedStep declName ctx d (path ++ [96])
    let steps := if steps.any (isHalfInWords ctx.env) then #[] else steps
    let facts ← withoutSame <$> theorems.mapM fun c => ctx.runMetaM {} (theoremAsDetail stepId c)
    genChildren := genChildren.map (explainedBy sentence (steps ++ facts))
  let baseChildren := if !renderedChildren.isEmpty then renderedChildren else renderedGrouped
  let firstBranch? := pstep.details.findIdx? (isBranch ·.action)
  let details ← pstep.details.mapIdxM fun i d => renderPlannedStep declName ctx d (path ++ [97]) (isFirstBranch := firstBranch? == some i)
  -- `have k := h.2` gives a name to what the reader has seen already.
  let details := details.filter fun d => !d.text.isEmpty || !d.children.isEmpty
  -- A sentence with formulas of logic in it has no words for something, and then the author's own sentence says more.
  -- Why something can be supposed without loss of generality stands nowhere else, so that stays in whatever words.
  let details := if details.any (isHalfInWords ctx.env) && !(pstep.action matches .move (.wlog _)) then #[] else details
  -- A detail that only says the sentence again gives way to them. One that names the facts has them inside.
  let words (text : String) := (onlyWordsOf text).mergeSort
  let facts ← withoutSame <$> pstep.theorems.mapM fun c => ctx.runMetaM {} (theoremAsDetail stepId c)
  let explained := match genChildren, details with
    | #[one], details => if details.isEmpty then #[if facts.isEmpty then one else { one with children := one.children ++ withLeanOf one facts, hasExpansion := true }] else
      if words (one.englishSource?.getD "") == words (pstep.primaryStep?.elim "" (·.rawSource)) then details
      else #[{ one with children := one.children ++ details, hasExpansion := true }]
    | others, details => others ++ details
  let allChildren := baseChildren ++ explained.map ({ · with isCovering := pstep.isCovered })
  -- What is there already is shown. The tactic in it has its own details on demand.
  let hasDetailsOnDemand := details.isEmpty && pstep.primaryStep?.any (·.detailsOnDemand?.isSome)
  let goalFp :=
    match pstep.primaryStep? with
    | some st => s!"{st.goalsBefore.length}->{st.goalsAfter.length}"
    | none => "term"
  -- Formulas are printed where the step was elaborated.
  let ctx := (pstep.primaryStep?.map (·.ctx)).getD ctx
  let source ← ctx.runMetaM {} pstep.source.print
  -- A Lean block can have English in it.
  let lean := match pstep.primaryStep? with
    | some step => if step.sourceMode == .lean && !step.recordedLeanTactics.isEmpty then
        "\n".intercalate step.recordedLeanTactics.toList else source
    | none => source
  let traced ← pstep.trace.mapIdxM fun i m => do
    let phrase ← ctx.runMetaM {} m.say
    return {
      id := makeDocumentId (toString declName) (path ++ [98, i]), kind := .detail, text := phrase.text
      anchorHash := computeAnchorHash StepKind.detail.toWire phrase.source goalFp
      leanSpans := pstep.spans, nestingDepth := path.length, origin := .generated, folded := true
      englishSource? := some phrase.source, sourceText? := phrase.sourceText? : InteractiveStep }
  -- Nothing that a reader would see has changed.
  let traced := traced.filter (!·.text.isEmpty)
  -- `h.choose` is an object that nobody has named. Without the bounds on it the others do not follow.
  let traced := if traced.any isAboutNameless then #[] else traced
  -- "Therefore, P by arithmetic" does not explain the same words. What explains them is inside. "Because P, we have that Q" is how the proof goes on, and "Since P, Q" how
  -- it ends, and both say the same.
  let inOneForm (text : RichText) := ((joinedLatex text).replace "Because " "Since ").replace ", we have that " ", "
  let telling (children : Array InteractiveStep) (phrase : Phrase) := children.flatMap fun c =>
    if c.origin == .generated && !c.admitted && c.hasExpansion == !c.children.isEmpty && inOneForm c.text == inOneForm phrase.text then c.children else #[c]
  let mkStep (kind : StepKind) (phrase : Phrase) (leanSource? : Option String := some lean)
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
    sourceText? := phrase.sourceText?
    -- Who opens it asks for all that is under it.
    children := if hasDetailsOnDemand then #[] else telling children phrase ++ traced
    hasExpansion := hasDetailsOnDemand || !(telling children phrase ++ traced).isEmpty, verifiedGivenAdmitted := pstep.admittedDeps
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
          else some ("\n".intercalate (joinIntros step.recordedLeanTactics).toList)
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
    -- The steps inside a claim explain it, so it does not also need a reason. Details are not on the page until somebody asks.
    let m := match m with
      | .claim claims facts _ manner false =>
        if allChildren.isEmpty || (baseChildren.isEmpty && !details.isEmpty) then m else .claim claims facts {} manner false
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
    | .calculate .. => return mkStep (if pstep.primaryStep?.any fun step => step.goalsAfter.length ≥ step.goalsBefore.length then .«have» else .close) phrase
    | .addUp .. | .shortened => return mkStep .close phrase
    | .apply .. | .obtain .. => return mkStep .«have» phrase
    | .define .. => return mkStep .intro phrase
    | .sameCase .. => return mkStep .close phrase
    | .witness _ _ works _ => return mkStep (if works then .close else .unfold) phrase
    | .done => return mkStep .close phrase (children := #[])
    | .claim claims _ _ _ closes =>
      if closes then
        let written := source.trimAscii.toString
        let isTactic := written.isEmpty || written.startsWith "exact " || written.startsWith "apply "
        let leanSource := if pstep.primaryStep?.isNone && !isTactic then s!"exact {written}" else source
        -- What closes a goal says it all, unless there are steps that it stands for.
        return mkStep .close phrase leanSource (children := if pstep.details.isEmpty then #[] else allChildren)
      let inlinable := !allChildren.isEmpty && pstep.details.isEmpty && allChildren.all fun c =>
        c.kind.isInlinableChild && c.children.all (·.origin == .generated) && c.englishSource?.isSome
      if !inlinable then return mkStep .«have» phrase
      let steps := allChildren.toList.filterMap fun c => c.englishSource?.map fun s =>
        let words := c.sourceText?.getD c.text
        let words := match words.back? with
          | some (.text last) => words.pop.push (.text (last.dropSuffix ".").toString)
          | _ => words
        ({ source := (s.trimAscii.dropSuffix ".").toString, text := words } : Phrase)
      let claims ← ctx.runMetaM {} (listFormulas claims)
      return mkStep .«have» <| phrase.writtenAs <|
        say "Observe that {claims} : {steps}." [("claims", claims), ("steps", joinSentences steps "; ")]
  | .sameAs original =>
    let theorem_ ← ctx.runMetaM {} (leanTheoremPhrase original)
    -- English that is read cannot say this.
    return mkStep .close <| (say "This is proved in the same way as {theorem}." [("theorem", theorem_)]).writtenAs "Proof omitted."
  | .opaque isTerm goal? facts reason =>
    let written := source.trimAscii.toString
    let tactic := (written.takeWhile fun c => c.isAlphanum || c == '_' || c == '\'').toString
    let tactic := if isTerm then "term" else if tactic.isEmpty then "tactic" else tactic
    let input := { tactic, source, goal?, branches := pstep.branches }
    let renderers := distillStepRenderAttr.getValues ctx.env (Name.mkSimple tactic) ++
      distillStepRenderAttr.getValues ctx.env `any
    for render in renderers do
      if let some out ← ctx.runMetaM {} (render input) then return mkStep out.kind out.phrase
    if let some phrase ← ctx.runMetaM {} (sayWhatItUses? goal? facts reason pstep.branches) then
      return mkStep (if pstep.branches.isEmpty then .close else .unfold) phrase
    return mkStep .opaque (← ctx.runMetaM {} (sayUnexplained tactic goal? pstep.branches))

/-- "a and b are natural numbers" -/
private def renderEnglishVarGroup (names : Array String) (type : Expr) : MetaM RichText := do
  let type ← instantiateMVars type
  let isOne := names.size == 1
  let noun? : Option (Phrase × Phrase) ← if type.isProp then pure (some ("proposition", "propositions"))
    else if type.isSort then pure (some ("type", "types")) else match ← typeNoun? type with
    | some noun => pure (some (noun.one, noun.many))
    | none => (type.getAppFn.constName?.bind (findByDecl? (← getEnv))).mapM fun e => do
      return (← definitionPhrase e.declName e.phrase, ← definitionPhrase e.declName (pluralize e.phrase))
  let said : Phrase ← match noun? with
    | some (one, many) => pure (if isOne then " is " ++ withArticle one else " are " ++ many)
    | none => return (listPhrases (names.toList.map mathPhrase) ++ " : " ++ (← formulaPhrase type)).text
  return (listPhrases (names.toList.map mathPhrase) ++ said).text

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
      let mut objDecls : Array (FVarId × String × String × Expr × Option Expr) := #[]
      for ld in decls do
        let nm := toString ld.userName.eraseMacroScopes
        let ty ← instantiateMVars ld.type
        let tyStr ← ppExprClean ty
        let isP ← isProp ty
        let valStr? ← ld.value?.mapM ppExprClean
        let english : RichText ← if isP then pure (← sayProp ty).text else renderEnglishVarGroup #[nm] ty
        hyps := hyps.push {
          name := nm
          leanType := tyStr
          english
          isProp := isP
          value? := valStr?
        }
        if ty.isSort && !ty.isProp then
          sortFVars := sortFVars.insert ld.fvarId
        else if isP then
          propDecls := propDecls.push (nm, tyStr, ty)
        else if (← try isClass? ty catch _ => pure none).isNone then
          objDecls := objDecls.push (ld.fvarId, nm, tyStr, ty, ld.value?)
      -- Fold bare carrier elements `x : α` into their membership hypothesis `x ∈ S` when present.
      -- Once "a = 2k" is said of a `k`, "there is an integer k with a = 2k" says nothing more. Where the Lean stands beside it, it is there all the same.
      let isOld ← superseded (propDecls.map fun (d : String × String × Expr) => d.2.2)
      let mut memMerged : Std.HashMap String String := {}
      for (fvObj, nm, _, ty, value?) in objDecls do
        if value?.isNone then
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
      let mut valuedObjs : Array (String × Expr) := #[]
      for (_, nm, tyStr, ty, value?) in objDecls do
        if memMerged.contains nm then continue
        match value? with
        | some value => valuedObjs := valuedObjs.push (nm, value)
        | none =>
          if !groupNames.contains tyStr then
            groupOrder := groupOrder.push tyStr
            groupTypes := groupTypes.insert tyStr ty
          groupNames := groupNames.insert tyStr ((groupNames.getD tyStr #[]).push nm)
      let mut engItems : Array EnglishContextItem := #[]
      let addItem (arr : Array EnglishContextItem) (pfx : String) (text : RichText)
          (isProp : Bool) (leanNames : Array String) (isSuperseded := false) :=
        arr.push { id := s!"{pfx}-{arr.size}", text, isProp, leanNames, isSuperseded }
      for tyStr in groupOrder do
        let names := groupNames.getD tyStr #[]
        if let some ty := groupTypes[tyStr]? then
          engItems := addItem engItems "obj" (← renderEnglishVarGroup names ty) false names
      for (nm, value) in valuedObjs do
        engItems := addItem engItems "let" (mathPhrase nm ++ " = " ++ (← formulaPhrase value)).text false #[nm]
      for (hNm, _, prop) in propDecls, isOld in isOld do
        let linked : Array String := memMerged.toList.foldl (init := #[hNm]) fun acc (v, owner) =>
          if owner == hNm then acc.push v else acc
        engItems := addItem engItems "hyp" (← sayProp prop).text true linked isOld
      let targetStr ← ppExprClean md.type
      let target ← if md.type.isConstOf ``False then pure ("a contradiction" : Phrase) else sayProp md.type
      return {
        tag := if md.userName.isAnonymous then "" else toString md.userName
        hypotheses := hyps
        englishItems := engItems
        targetLean := targetStr
        targetEnglish := target.text
        englishSummary := #[TextPart.text "Goal: "] ++ target.text
      }
    return some gc
  catch _ => return none

end Distill.Informalize
