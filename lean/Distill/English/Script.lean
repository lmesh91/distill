import Distill.Core.Connectives
import Distill.Core.Context
import Distill.Core.Methods
import Distill.Core.Phrase

/-!
# Lean that a person would write

A search finds a proof in many small parts, and takes apart facts that turn out not to matter. Here a proof
is kept as those parts, so that what it did not need can be left out, and the rest can be put together:

    obtain ⟨h, k⟩ := h1; obtain ⟨x, h2⟩ := h; refine ⟨x, ?_⟩; refine ⟨?_, ?_⟩; (assumption); omega

is written as

    obtain ⟨⟨x, h2⟩, _⟩ := h1
    exact ⟨x, h2, by omega⟩
-/

namespace Distill.English

open Lean Meta Distill.Core

/-- What the parts of a fact are called. -/
inductive Pattern where
  | name (n : Name)
  | parts (ps : Array Pattern)
  deriving Inhabited, Repr

mutual

/-- A proof, as it is written in a term. -/
inductive Given where
  /-- `text`, which mentions `uses`. -/
  | term (text : String) (uses : Array Name := #[])
  /-- `⟨a, b⟩` -/
  | tuple (parts : Array Given)
  /-- `f a`, or `tactic` and then the proof of `a` -/
  | apply (f tactic : String) (uses : Array Name) (arg : Given)
  /-- `by ...` -/
  | shown (lines : Array Line)
  deriving Inhabited

/-- A tactic. -/
inductive Line where
  /-- `text`, which uses the facts `uses`, whether it mentions them or not. -/
  | tactic (text : String) (uses : Array Name := #[])
  | intro (name : Name)
  /-- `text at facts ⊢`. It changes them, and does not close the goal. -/
  | rewrite (text : String) (facts : Array Name) (goal : Bool)
  | obtain (pattern : Pattern) (source : Name) (keep : Bool := false)
  /-- `have name := text` -/
  | note (name : Name) (text : String) (uses : Array Name)
  | give (proof : Given)
  /-- A script for each of the goals that the tactic before leaves. -/
  | goals (parts : Array (Array Line))
  /-- `rcases source with source | source` -/
  | cases (source : Name) (first second : Array Line)
  deriving Inhabited

end

abbrev Script := Array Line

partial def Pattern.names : Pattern → Array Name
  | .name n => #[n]
  | .parts ps => ps.flatMap (·.names)

private partial def writePattern : Pattern → String
  | .name n => toString n
  | .parts ps =>
    -- `⟨x, ⟨h, k⟩⟩` is `⟨x, h, k⟩`
    let rec inner (ps : Array Pattern) : Array String := match ps.back? with
      | some (.parts last) => (ps.pop.map writePattern) ++ inner last
      | _ => ps.map writePattern
    s!"⟨{", ".intercalate (inner ps).toList}⟩"

/-- The names that a script introduces. -/
def Script.introduced (s : Script) : Array Name := s.flatMap fun
  | .intro n | .note n .. => #[n]
  | .obtain p .. => p.names
  | _ => #[]

/-! ## Leaving out what is not needed -/

private def Pattern.onlyNeeded (needed : NameSet) : Pattern → Pattern
  | .name n => .name (if needed.contains n then n else `_)
  | .parts ps => .parts (ps.attach.map fun ⟨p, _⟩ => onlyNeeded needed p)

mutual

private partial def Given.prune : Given → Given × NameSet
  | .term t uses => (.term t uses, .ofArray uses)
  | .tuple parts =>
    let parts := parts.map (·.prune)
    (.tuple (parts.map (·.1)), parts.foldl (init := {}) fun all p => all ∪ p.2)
  | .apply f t uses arg =>
    let (arg, needed) := arg.prune
    (.apply f t uses arg, needed ∪ .ofArray uses)
  | .shown lines =>
    let (lines, needed) := pruneLines lines
    (.shown lines, needed)

/-- The lines that the last one needs, and the facts that all of them need. -/
private partial def pruneLines (lines : Script) : Script × NameSet := Id.run do
  let mut kept : List Line := []
  let mut needed : NameSet := {}
  for line in lines.reverse do
    match line with
    | .tactic _ uses =>
      kept := line :: kept
      needed := needed ∪ .ofArray uses
    | .intro n =>
      kept := .intro n :: kept
      needed := needed.erase n
    | .rewrite t facts goal =>
      let facts := facts.filter needed.contains
      if goal || !facts.isEmpty then kept := .rewrite t facts goal :: kept
    | .obtain p source keep =>
      if p.names.any needed.contains then
        kept := .obtain (p.onlyNeeded needed) source keep :: kept
        needed := (p.names.foldl (init := needed) fun all n => all.erase n).insert source
    | .note n _ uses =>
      if needed.contains n then
        kept := line :: kept
        needed := needed.erase n ∪ .ofArray uses
    | .give proof =>
      let (proof, more) := proof.prune
      kept := .give proof :: kept
      needed := needed ∪ more
    | .goals parts =>
      let parts := parts.map pruneLines
      kept := .goals (parts.map (·.1)) :: kept
      needed := parts.foldl (init := needed) fun all p => all ∪ p.2
    | .cases source first second =>
      let (first, a) := pruneLines first
      let (second, b) := pruneLines second
      kept := .cases source first second :: kept
      needed := (needed ∪ a ∪ b).insert source
  return (kept.toArray, needed)

end

/-! ## Putting it together -/

mutual

private partial def Given.mentions (n : Name) : Given → Nat
  | .term _ uses => uses.toList.count n
  | .tuple parts => (parts.map (·.mentions n)).foldl (· + ·) 0
  | .apply _ _ uses arg => uses.toList.count n + arg.mentions n
  | .shown lines => (lines.map (·.mentions n)).foldl (· + ·) 0

private partial def Line.mentions (n : Name) : Line → Nat
  | .tactic _ uses | .note _ _ uses => uses.toList.count n
  | .intro _ => 0
  | .rewrite _ facts _ => facts.toList.count n
  | .obtain _ source _ => if source == n then 1 else 0
  | .give proof => proof.mentions n
  | .goals parts => (parts.map fun p => (p.map (·.mentions n)).foldl (· + ·) 0).foldl (· + ·) 0
  | .cases source a b =>
    (if source == n then 1 else 0) + ((a ++ b).map (·.mentions n)).foldl (· + ·) 0

end

private partial def Pattern.replace (n : Name) (new : Pattern) (p : Pattern) : Pattern :=
  match p with
  | .name m => if m == n then new else .name m
  | .parts ps => .parts (ps.map (Pattern.replace n new ·))

/-- `obtain ⟨x, h⟩ := h1; obtain ⟨a, b⟩ := h` is `obtain ⟨x, a, b⟩ := h1`, if `h` is used for nothing else. -/
private def mergeObtains (lines : Script) : Script := Id.run do
  let mut out : Script := #[]
  for line in lines do
    if let .obtain p source false := line then
      let once := (lines.map (·.mentions source)).foldl (· + ·) 0 == 1
      if let some i := out.findIdx? fun | .obtain q .. => q.names.contains source | _ => false then
        if once then
          if let .obtain q s k := out[i]! then
            out := out.set! i (.obtain (Pattern.replace source p q) s k)
            continue
    out := out.push line
  return out

/-- Whether `proof` puts together again what the pattern took apart. -/
private partial def Pattern.isAll (p : Pattern) (proof : Given) : Bool := match p, proof with
  | .name n, .term t _ => toString n == t
  | .parts ps, .tuple gs =>
    -- `⟨a, ⟨b, c⟩⟩` can be written as `⟨a, b, c⟩`
    if gs.size > ps.size && ps.size > 0 then
      let k := ps.size - 1
      Pattern.isAll (.parts ps.pop) (.tuple (gs.extract 0 k)) && Pattern.isAll ps.back! (.tuple (gs.extract k gs.size))
    else ps.size == gs.size && (ps.zip gs).all fun (p, g) => Pattern.isAll p g
  | _, _ => false

/-- Take apart what a term says without giving it a name first, and leave out what is only put together again. -/
private def shortcuts (lines : Script) : Script := Id.run do
  let mut lines := lines
  let isOnce (lines : Script) (n : Name) := (lines.map (·.mentions n)).foldl (· + ·) 0 == 1
  if let some (.give proof) := lines.back? then
    if let some (.obtain p source _) := lines.pop.back? then
      if p.isAll proof then lines := lines.pop.pop.push (.give (.term (toString source) #[source]))
  let mut out : Script := #[]
  for line in lines do
    if let some (.note n t uses) := out.back? then
      if isOnce lines n then
        match line with
        | .obtain p source false =>
          if source == n then
            out := out.pop.push (.tactic s!"obtain {writePattern p} := {t}" uses)
            continue
        | .give (.term s _) =>
          if s == toString n then
            out := out.pop.push (.give (.term t uses))
            continue
        | _ => pure ()
    out := out.push line
  return out

mutual

private partial def Given.join : Given → Given
  | .tuple parts => Id.run do
    let parts : Array Given := parts.map (·.join)
    -- `⟨a, ⟨b, c⟩⟩` is `⟨a, b, c⟩`
    if let some (.tuple last) := parts.back? then return .tuple (parts.pop ++ last)
    return .tuple parts
  | .apply f t uses arg => .apply f t uses arg.join
  | .shown lines =>
    match joinLines lines with
    | #[.give proof] => proof
    | lines => .shown lines
  | proof => proof

private partial def joinLines (lines : Script) : Script :=
  shortcuts <| mergeObtains <| lines.map fun
    | .give proof => .give proof.join
    | .goals parts => .goals (parts.map joinLines)
    | .cases source a b => .cases source (joinLines a) (joinLines b)
    | line => line

end

/-- The facts that a script needs. -/
def Script.uses (s : Script) : Array Name := (pruneLines s).2.toArray

/-- The script without what it does not need. -/
def Script.tidy (s : Script) : Script := joinLines (pruneLines s).1

mutual

private partial def Given.withoutUnfolding : Given → Given
  | .tuple parts => .tuple (parts.map (·.withoutUnfolding))
  | .apply f t uses arg => .apply f t uses arg.withoutUnfolding
  | .shown lines => .shown (Script.withoutUnfolding lines)
  | proof => proof

/-- The script without unfolding definitions first: Lean often sees through them by itself. -/
partial def Script.withoutUnfolding (s : Script) : Script := s.filterMap fun
  | .rewrite t facts goal => if t.startsWith "dsimp only" then none else some (.rewrite t facts goal)
  | .give proof => some (.give proof.withoutUnfolding)
  | .goals parts => some (.goals (parts.map Script.withoutUnfolding))
  | .cases source a b => some (.cases source (Script.withoutUnfolding a) (Script.withoutUnfolding b))
  | line => some line

end

/-- `tidy`, but what a tactic changes everywhere stays. -/
def Script.tidyParts (s : Script) : Script := joinLines s

/-! ## Writing it down -/

private def bullet (lines : Array String) : Array String :=
  lines.mapIdx fun i line => (if i == 0 then "· " else "  ") ++ line

private def maxWidth := 90

mutual

/-- On one line, if it can be. -/
private partial def Given.inline? : Given → Option String
  | .term t _ => t
  | .tuple parts => do return s!"⟨{", ".intercalate (← parts.mapM (·.inline?)).toList}⟩"
  | .apply f _ _ arg => do
    let a ← arg.inline?
    let isAtom := match arg with | .tuple _ => true | .term t _ => !t.contains ' ' | _ => false
    return s!"{f} {if isAtom then a else s!"({a})"}"
  | .shown #[.give proof] => proof.inline?
  | .shown lines => do
    let #[line] := writeLines lines | none
    return s!"by {line}"

private partial def Given.write (proof : Given) : Array String := Id.run do
  if let .shown lines := proof then return writeLines lines
  if let some text := proof.inline? then
    if text.length ≤ maxWidth then return #[s!"exact {text}"]
  match proof with
  | .tuple parts =>
    let open_ := parts.map fun p => match p with
      | .term t _ => (t, none)
      | p => ("?_", some p)
    let first := s!"refine ⟨{", ".intercalate (open_.map (·.1)).toList}⟩"
    match open_.filterMap (·.2) with
    | #[one] => return #[first] ++ one.write
    | several => return #[first] ++ several.flatMap (bullet ·.write)
  | .apply _ t _ arg => return #[t] ++ arg.write
  | .term t _ => return #[s!"exact {t}"]
  | .shown lines => return writeLines lines

/-- One line for each tactic, with a bullet for each of several goals. -/
private partial def writeLines (script : Script) : Array String := Id.run do
  let mut out := #[]
  for line in script do
    match line with
    | .tactic t _ => out := out ++ (t.splitOn "\n").toArray
    | .intro n =>
      if let some last := out.back? then
        if last.startsWith "intro " then
          out := out.pop.push s!"{last} {n}"
          continue
      out := out.push s!"intro {n}"
    | .rewrite t facts goal =>
      let places := facts.map toString ++ (if goal then #["⊢"] else #[])
      out := out.push <| if facts.isEmpty then t else s!"{t} at {" ".intercalate places.toList}"
    | .obtain p source keep =>
      out := out.push s!"{if keep then "have" else "obtain"} {writePattern p} := {source}"
    | .note n t _ => out := out.push s!"have {n} := {t}"
    | .give proof => out := out ++ proof.write
    | .goals parts => out := out ++ parts.flatMap (bullet <| writeLines ·)
    | .cases source a b =>
      out := out.push s!"rcases {source} with {source} | {source}"
      out := out ++ bullet (writeLines a) ++ bullet (writeLines b)
  return out

end

def Script.write (s : Script) : String := "\n".intercalate (writeLines s).toList

/-- `by tactics`, where every line but the first is moved in by `indent`, and `t` for `by exact t`. -/
def byBlock (tactics : String) (indent : Nat := 2) : String :=
  match tactics.splitOn "\n" with
  | [one] => if one.startsWith "exact " && !one.contains ';' then (one.drop 6).toString else s!"by {if one.contains ';' && !one.startsWith "(" then s!"({one})" else one}"
  | lines =>
    let space := String.ofList (List.replicate indent ' ')
    "by\n" ++ "\n".intercalate (lines.map (space ++ ·))

/-- Lines as one tactic, for the parser. -/
def asOneTactic (tactics : String) : String := s!"({"\n ".intercalate (tactics.splitOn "\n")})"

/-! ## Proof terms -/

partial def stripDistillCites (e : Expr) : Expr :=
  if e.isAppOfArity ``id 2 then stripDistillCites e.appArg!
  else match e with
    | .letE n t v b _ =>
      let v' := stripDistillCites v
      if (toString n.eraseMacroScopes).startsWith "_distill_cite" then
        stripDistillCites (b.instantiate1 v')
      else .letE n (stripDistillCites t) v' (stripDistillCites b) false
    | .app f a =>
      let f' := stripDistillCites f
      let a' := stripDistillCites a
      -- `⟨p, q⟩.left` is `p`, and Lean cannot read it without the type.
      if f'.isAppOfArity ``And.left 2 && a'.isAppOfArity ``And.intro 4 then a'.appFn!.appArg! else
      if f'.isAppOfArity ``And.right 2 && a'.isAppOfArity ``And.intro 4 then a'.appArg! else
      match f' with
      | .lam n _ b _ =>
        if (toString n.eraseMacroScopes).startsWith "_distill_cite" then
          stripDistillCites (b.instantiate1 a')
        else .app f' a'
      | _ => .app f' a'
    | .mdata _ inner => stripDistillCites inner
    | .lam n t b bi =>
      let b' := stripDistillCites b
      match b' with
      | .app f (.bvar 0) =>
        if !f.hasLooseBVar 0 then f.lowerLooseBVars 1 1
        else .lam n (stripDistillCites t) b' bi
      | _ => .lam n (stripDistillCites t) b' bi
    | _ => e

/-- Whether there is a numeral in `e` that Lean would take for a natural number if nothing else says what it is. -/
private def hasOtherNumbers (e : Expr) : Bool :=
  (e.find? fun e => e.isAppOfArity ``OfNat.ofNat 3 && !e.appFn!.appFn!.appArg!.isConstOf ``Nat).isSome

/-- Pretty-print an expression on a single collapsed line with Distill's user-facing PP options. A claim about numbers says which numbers they
are, if Lean would take them for others: `(0 : R) + 0 = 0`. -/
def ppExprOneLine (e : Expr) : MetaM String := do
  let e ← instantiateMVars e
  let print (options : Options → Options) : MetaM String := do
    let fmt ← withLCtx (relevantLCtx (← getLCtx) e) #[] do
      withOptions (fun o => options (o.setBool `pp.unicode.fun true)) (ppExpr e)
    let parts := (fmt.pretty 1000).replace "\n" " " |>.splitOn " " |>.filter (!·.isEmpty)
    return String.intercalate " " parts
  let plain ← print id
  if !hasOtherNumbers e || !(← try isProp e catch _ => pure false) then return plain
  if ← readsAs plain e then return plain
  for options in moreTypes do
    let source ← print options
    if ← readsAs source e then return source
  return plain

/-- Whether Lean reads `text` as a proof of `claim` where it is. -/
def provesHere (text : String) (claim : Expr) : MetaM Bool := withoutModifyingState do
  let .ok stx := Parser.runParserCategory (← getEnv) `term text | return false
  try
    (Elab.Term.withoutErrToSorry do
      let e ← Elab.Term.elabTermEnsuringType stx claim
      Elab.Term.synthesizeSyntheticMVarsNoPostponing
      return !(← instantiateMVars e).hasExprMVar).run' {}
  catch _ => return false

/-- `proof`, as Lean reads it again. -/
def textOfProof? (proof claim : Expr) : MetaM (Option String) := do
  for options in [(id : Options → Options), (·.setBool `pp.explicit true)] do
    let text := (← withOptions (fun o => (options o).setBool `pp.proofs true |>.setBool `pp.fieldNotation.generalized false) (ppExpr proof)).pretty 1000
    if ← provesHere text claim then return some text
  return none

partial def formatCleanProofTerm (e : Expr) : MetaM String := do
  let e := readableProof (← getEnv) (stripDistillCites (← instantiateMVars e))
  if (tacticOfProof? e).isSome then return s!"({← ppExprOneLine e})"
  if e.isAppOfArity ``And.intro 4 then
    let args := e.getAppArgs
    return s!"⟨{← formatCleanProofTerm args[2]!}, {← formatCleanProofTerm args[3]!}⟩"
  if e.getAppFn.constName?.any (← getEnv).isConstructor then if let some (make, fields) ← partsOfClaim? (← inferType e) then
    if e.getAppFn == make.getAppFn then
      let proofs := e.getAppArgs.extract make.getAppNumArgs e.getAppNumArgs
      return s!"⟨{", ".intercalate (← (fields.zip proofs).mapM fun (field, h) => do writtenForField field (← formatCleanProofTerm h)).toList}⟩"
  -- `⟨2 * k, h⟩` says that a number is even as well as that something exists.
  if let (``Exists.intro, #[_, _, w, h]) := e.getAppFnArgs then
    return s!"⟨{← ppExprOneLine w}, {← formatCleanProofTerm h}⟩"
  -- That `0 < 2` is for Lean to see, not something to write a term for.
  let env ← getEnv
  let isComputed (p type : Expr) : MetaM Bool := do
    if p.hasFVar || p.hasLooseBVars || !(p.getAppFn.constName?.any env.isConstructor) then return false
    if !(← isProof p) then return false
    try discard <| synthInstance (← mkAppM ``Decidable #[type]); return true catch _ => return false
  let mut type ← inferType e.getAppFn
  let mut args := #[]
  let mut computed? := none
  for a in e.getAppArgs do
    let .forallE _ asked body _ ← whnf type | return ← ppExprOneLine e
    if ← isComputed a asked then computed? := some asked
    args := args.push (a, ← isComputed a asked)
    type := body.instantiate1 a
  let some asked := computed? | return ← ppExprOneLine e
  withLocalDeclD `byDecide asked fun x => do
    let e := mkAppN e.getAppFn (args.map fun (a, isComputed) => if isComputed then x else a)
    return (← ppExprOneLine e).replace "byDecide" "(by decide)"

private def isGrindOrClassicalConst (c : Name) : Bool :=
  c.getRoot == `Classical || (c.getRoot == `Lean && c.components.contains `Grind)

private def isCastOrElimConst (c : Name) : Bool :=
  c == ``Eq.mpr || c == ``Eq.mp || c == ``Eq.ndrec || c == ``Eq.rec || c == ``cast

private def isInternalProofAux (c : Name) : Bool :=
  match c with | .str _ tail => tail.startsWith "_proof_" | _ => false

/-- The arguments that are printed. Lean fills in the others. -/
private def shownArgs (env : Environment) (e : Expr) : Array Expr := Id.run do
  let .const c _ := e.getAppFn | return e.getAppArgs
  let some info := saidBy? env c | return e.getAppArgs
  let mut type := info.type
  let mut out := #[]
  for a in e.getAppArgs do
    let .forallE _ _ body bi := type | return e.getAppArgs
    if bi.isExplicit then out := out.push a
    type := body
  return out

/-- Structural `Expr` check: true if `e` has no metavariables, `sorry`, hygienic/internal fvars,
matchers, or internal `_proof_` constants. -/
partial def isCleanProofExpr (e : Expr) : MetaM Bool := do
  let e := stripDistillCites (← instantiateMVars e)
  if e.hasExprMVar || e.hasSorry then return false
  let env ← getEnv
  let lctx ← getLCtx
  let rec walk (e : Expr) : Bool := match e with
    | .fvar fv =>
      match lctx.find? fv with
      | some ld =>
        -- Lean finds a structure by itself, and it needs no name. So does the type `α` of "Let A and B be sets". If that has to be written after
        -- all, `provesHere` says no.
        !ld.isImplementationDetail && (!ld.userName.hasMacroScopes || ld.binderInfo.isInstImplicit || ld.type.isSort) &&
        !(toString ld.userName).startsWith "_distill_cite"
      | none => false
    | .const c _ =>
      !Lean.Meta.isMatcherCore env c && !c.isInternalDetail && !isInternalProofAux c
    | .app .. => walk e.getAppFn && (shownArgs env e).all walk
    | .lam _ d b _ => walk d && walk b
    | .forallE _ d b _ => walk d && walk b
    | .letE _ t v b _ => walk t && walk v && walk b
    | .mdata _ inner => walk inner
    | .proj _ _ s => walk s
    | .mvar _ => false
    | _ => true
  return walk e

/-- Structural `Expr` check: true if `e` is clean, small, lambda/let-free, and free of
matchers, recursors, casts, `Lean.Grind`, and `Classical` terms. -/
partial def isSimpleProofExpr (e : Expr) : MetaM Bool := do
  let e := stripDistillCites (← instantiateMVars e)
  if !(← isCleanProofExpr e) then return false
  let env ← getEnv
  -- What an object is, such as the number that "there exists" asks for, can take as many signs as it does in the sentence.
  let isObject (a : Expr) : MetaM Bool := return !a.isLambda && !(← isProof a) && !(← isProp a)
  let rec check (node : Expr) (budget : Nat) : MetaM (Option Nat) := do
    if budget == 0 then return none
    else match node with
      | .lam .. | .letE .. | .mvar _ => return none
      | .const c _ =>
        if Lean.Meta.isMatcherCore env c || Lean.isRecCore env c || Lean.isAuxRecursor env c ||
           isCastOrElimConst c || isGrindOrClassicalConst c then return none
        else return some (budget - 1)
      | .app .. =>
        -- What Lean fills in is not shown.
        let shown := shownArgs env node
        let mut left? ← check node.getAppFn (budget - 1)
        for a in shown do
          let some left := left? | return none
          left? ← if ← isObject a then pure (some (left - 1)) else check a left
        return left?
      | .mdata _ inner => check inner budget
      | .proj _ _ s => check s (budget - 1)
      | _ => return some (budget - 1)
  return (← check e 16).isSome

end Distill.English
