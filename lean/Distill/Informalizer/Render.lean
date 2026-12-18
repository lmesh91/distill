import Distill.Informalizer.Render.Basic
import Distill.Informalizer.Render.Expr

/-!
# Rendering: Presentation IR ⟶ English

`render` writes a `PresentedDecl` as English: one sentence or two for the statement, and one
piece of text per proof step. The text is a `Text`, which keeps formulas and Lean code apart from
the words, so that the web app, or anything else that shows it, can lay them out its own way.

Rendering decides wording only. What is said, and in which order, is the Presentation IR's
business: the statement introduces the object groups in order, each with its properties, then
states the hypotheses and the conclusion. How an expression is written is up to the translators
of `Distill.Informalizer.Render.Expr`.

Whatever has no English yet is shown as the Lean it came from, so no part of a proof is ever
left out.
-/

namespace Distill.Informalizer

open Lean Meta
open Distill.Informalizer.IR

/-- The English of one proof step. -/
structure RenderedStep where
  /-- The step's id. -/
  step : Nat
  /-- The Proof IR nodes the step came from (`StepOrigin.nodes`), which locate it in the
  source. -/
  nodes : Array Nat
  text : Text
  deriving Inhabited, Repr

/-- The English of one declaration. -/
structure Rendered where
  /-- `none` if there is no theorem to state: the proof is a `by` block inside a declaration, or
  what it builds is not a proof of a proposition (`def n : Nat := by exact 1`). -/
  statement? : Option Text
  /-- In presentation order. Read one after the other they are the proof as continuous prose. -/
  steps : Array RenderedStep
  deriving Inhabited, Repr

/-- The proof as one paragraph: its steps in presentation order. -/
def Rendered.proofText (r : Rendered) : Text :=
  Text.intercalate " " (r.steps.toList.map (·.text))

def roleLabel : DeclRole → String
  | .theorem => "Theorem"
  | .lemma => "Lemma"
  | .example => "Example"

/-- Splits a trailing parenthetical explanation from a citation label, e.g.
`"extensionality for sets (two sets are equal ...)"` → `("extensionality for sets", some "two sets are equal ...")`. -/
private def splitParenthetical (s : String) : String × Option String :=
  match s.splitOn " (" with
  | [head, tail] =>
    if tail.endsWith ")" then
      (head.trimAscii.toString, some (tail.dropEnd 1 |>.trimAscii.toString))
    else (s, none)
  | _ => (s, none)

/-- Short display name for a Lean constant, keeping up to the last two components if deeply nested. -/
def shortConstName (decl : Name) : String :=
  let s := toString decl
  let parts := s.splitOn "."
  if parts.length ≤ 2 then s
  else
    let tail := parts.drop (parts.length - 2)
    ".".intercalate tail

/-! ## Statements -/

/-- How the properties of one object are said where it is introduced. -/
private structure Described where
  adjectives : Array Adjective := #[]
  accessories : Array Accessory := #[]
  /-- The properties that are neither, after "such that". -/
  clauses : Array Text := #[]
  deriving Inhabited

/-- Sorts the properties of `o` into adjectives, accessories and clauses; all into clauses if
not `words`. -/
private def describe (o : MathObject) (words : Bool) : RenderM Described :=
  withReader ({ · with subject? := some o.fvar }) do
    let mut d : Described := {}
    for p in o.properties do
      let prop ← instantiateMVars p.prop.expr
      -- A property that does not mention the object is not a word for it, whatever a translator
      -- says.
      if words && prop.containsFVar o.fvar then
        if let some a ← Render.renderer.phrase? Adjective prop then
          unless d.adjectives.contains a do
            d := { d with adjectives := d.adjectives.push a }
          continue
        if let some a ← Render.renderer.phrase? Accessory prop then
          unless d.accessories.contains a do
            d := { d with accessories := d.accessories.push a }
          continue
      d := { d with clauses := d.clauses.push (← Render.prose prop).text }
    return d

/-- The clause that introduces the objects of a group: "let $A$ and $B$ be sets", "let
$x \in A$", and in general "let `names` be `article` `adjectives` `noun` with `accessories` such
that `clauses`". `none` if the text introduces none of them. -/
private def groupClause (g : ObjectGroup) : RenderM (Option Text) := do
  let omitted := (← read).omitted
  let objects := g.objects.filter (!omitted.contains ·.fvar)
  let some first := objects[0]? | return none
  let type ← instantiateMVars first.type.expr
  if first.binderInfo.isInstImplicit then
    mention type
    return some ("fix an instance of " ++ (← exprCode type))
  let name (o : MathObject) := nameTex o.name
  -- An element of a type the text does not introduce: there is nothing to call it.
  if let .fvar t := type.consumeMData then
    if (← read).plainElements && omitted.contains t && first.properties.isEmpty &&
        first.value?.isNone then
      let names := objects.toList.map fun o => Text.math (name o)
      return some ("let " ++ Text.joinAnd names ++ " be arbitrary")
  if let some value := first.value? then
    let value ← instantiateMVars value.expr
    match ← Render.math value with
    | some m => return some ("let " ++ Text.math s!"{name first} = {m.tex}")
    | none =>
      mention value
      return some ("let " ++ Text.math (name first) ++ " be " ++ (← exprCode value))
  -- "let $x, y \in A$": the set says what the objects are, so their type is left out.
  if let #[property] := first.properties then
    if let some (set, .fvar x) := membership? (← instantiateMVars property.prop.expr) then
      if x == first.fvar && !set.containsFVar x then
        let lhsTex := ", ".intercalate (objects.toList.map name)
        if (← read).interactive then
          if let some (ts, ps) ← Render.interactiveMath set then
            let opInfo ← Render.operatorAtom ``Distill.Set.mem "set membership"
            return some <|
              "let " ++ Text.math lhsTex ++ Text.atom opInfo (Text.math "\\in") ++
                Render.wrapMathPrec ts ps 51
        else if let some m ← Render.math set then
          return some <|
            "let " ++ Text.math s!"{lhsTex} \\in {m.at 51}"
  let noun ← Render.noun type
  let names := objects.toList.map fun o => Text.math (name o)
  -- One noun phrase describes the whole group, so its words have to fit every object in it.
  let mut described ← objects.mapM (describe · (words := true))
  let shared := described[0]!
  unless described.all fun d =>
      d.adjectives == shared.adjectives && d.accessories == shared.accessories do
    described ← objects.mapM (describe · (words := false))
  let { adjectives, accessories, .. } := described[0]!
  let article := (adjectives[0]?.map (·.article)).getD noun.article
  let adjectives := String.join (adjectives.toList.map (s!"{·.text} "))
  let mut clause := match names with
    | [n] => "let " ++ n ++ s!" be {article} {adjectives}{noun.singular}" ++ noun.qualifier
    | _ => "let " ++ Text.joinAnd names ++ s!" be {adjectives}{noun.plural}" ++ noun.qualifier
  unless accessories.isEmpty do
    clause := clause ++ " with " ++ Text.joinAnd (accessories.toList.map (·.text))
  let clauses := described.flatMap (·.clauses)
  unless clauses.isEmpty do
    clause := clause ++ " such that " ++ Text.joinAnd clauses.toList
  return some clause

/-- "a", "a and b", "a, b, and c", for clauses that may contain "and" themselves. -/
private def joinClauses : List Text → Text
  | [a] => a
  | [a, b] => a ++ " and " ++ b
  | clauses => match clauses.getLast? with
    | some last => Text.intercalate ", " (clauses.dropLast ++ ["and " ++ last])
    | none => .empty

/-- The statement with its label, given which objects not to introduce. -/
private def statementText (d : PresentedDecl) : RenderM Text := do
  let clauses ← d.objects.toList.filterMapM groupClause
  let hypotheses ← d.hypotheses.toList.mapM fun h => do
    Render.prose (← instantiateMVars h.prop.expr)
  let conclusion ← Render.prose (← instantiateMVars d.conclusion.prop.expr)
  -- "Then if …" would stack two connectives.
  let conditional := conclusion.text.startsWith "if "
  let sentence (t : Text) : Text := t.capitalize ++ "."
  let mut sentences : List Text := [s!"{roleLabel d.role}."]
  unless clauses.isEmpty do
    sentences := sentences ++ [sentence (joinClauses clauses)]
  if hypotheses.isEmpty then
    let then_ := if clauses.isEmpty || conditional then "" else "then "
    sentences := sentences ++ [sentence (then_ ++ conclusion.text)]
  else if conclusion.simple && Prose.joinable hypotheses then
    sentences := sentences ++ [sentence <|
      "if " ++ Text.joinAnd (hypotheses.map (·.text)) ++ ", then " ++ conclusion.text]
  else
    sentences := sentences ++ [
      sentence ("suppose " ++ Text.joinAnd (hypotheses.map ("that " ++ ·.text))),
      sentence ((if conditional then "" else "then ") ++ conclusion.text)]
  return Text.intercalate " " sentences

/--
The statement: "Theorem. Let $A$, $B$ and $C$ be sets. If $C \subseteq A$ and $C \subseteq B$,
then $C \subseteq A \cap B$."

An implicit object (`{α : Type}`) is introduced only if the rest of the text names it, or if it
has properties, which are stated where it is introduced. Which
objects that leaves out is not known before the text is written, so the text is written again
until none of the objects it leaves out is named.
-/
def renderStatement (d : PresentedDecl) (interactive : Bool := false) : MetaM Text := do
  let implicit := d.objects.flatMap fun g => g.objects.filterMap fun o =>
    if (o.binderInfo == .implicit || o.binderInfo == .strictImplicit) && o.properties.isEmpty
    then some o.fvar else none
  let mut omitted : FVarIdSet := implicit.foldl (·.insert ·) {}
  -- Every round but the last introduces an object more.
  for _ in [0:implicit.size] do
    let (text, state) ← (statementText d).run { omitted, interactive } |>.run {}
    let named := omitted.toList.filter state.mentioned.contains
    if named.isEmpty then return text
    omitted := named.foldl (·.erase ·) omitted
  (statementText d).run { omitted, interactive } |>.run' {}

/-! ## Goal states -/

/-- One hypothesis or variable in a structured proof context (both Lean and English). -/
structure HypContext where
  name : String
  leanType : String
  english : Text
  isProp : Bool
  value? : Option String := none
  deriving Inhabited, Repr, FromJson, ToJson

/-- A merged English context item (statement-style binder merging) linked many-to-many to the
Lean hypothesis names it represents. -/
structure EnglishContextItem where
  id : String
  text : Text
  isProp : Bool
  leanNames : Array String
  deriving Inhabited, Repr, FromJson, ToJson

/-- A structured proof goal in both Lean and English (for the dual-language InfoView). -/
structure GoalContext where
  tag : String
  hypotheses : Array HypContext
  englishItems : Array EnglishContextItem := #[]
  targetLean : String
  targetEnglish : Text
  englishSummary : Text
  deriving Inhabited, Repr, FromJson, ToJson

/-- The objects and hypotheses of a local context, grouped the way a statement's are: objects
of the same type with nothing said about them share a group, and a hypothesis right after an
object saying which set it is in (`x : α`, `hx : x ∈ A`) is a property of that object. -/
private def contextObjects (hyps : Array LocalDecl) :
    MetaM (Array ObjectGroup × Array Claim) := do
  let mut groups : Array ObjectGroup := #[]
  let mut hypotheses : Array Claim := #[]
  let mut lastObject? : Option FVarId := none
  for (d, i) in hyps.zipIdx do
    if ← isProp d.type then
      let claim : Claim := { id := i, prop := { expr := d.type }, hyp? := some d.fvarId }
      -- "let $x \in A$": a membership right after the object it is about.
      if let some x := lastObject? then
        if (membership? d.type).any fun (set, e) => e == .fvar x && !set.containsFVar x then
          lastObject? := none
          groups := groups.modify (groups.size - 1) fun g =>
            { g with objects := g.objects.modify (g.objects.size - 1) fun o =>
                { o with properties := o.properties.push claim } }
          continue
      hypotheses := hypotheses.push claim
      lastObject? := none
    else
      let o : MathObject := {
        fvar := d.fvarId, name := d.userName, type := { expr := d.type }
        value? := d.value?.map ({ expr := · }), binderInfo := d.binderInfo }
      lastObject? := some d.fvarId
      -- "Let $A$ and $B$ be sets": the previous object had the same type and nothing said.
      if let some g := groups.back? then
        if let some prev := g.objects.back? then
          if prev.type.expr == d.type && prev.properties.isEmpty && prev.value?.isNone &&
              d.value?.isNone && prev.binderInfo == d.binderInfo then
            groups := groups.modify (groups.size - 1) fun g => { g with objects := g.objects.push o }
            continue
      groups := groups.push { objects := #[o] }
  return (groups, hypotheses)

/-- The goal state as text, given which objects not to introduce. -/
private def goalStateText (groups : Array ObjectGroup) (hypotheses : Array Claim)
    (target : Expr) : RenderM Text := do
  let clauses ← groups.toList.filterMapM groupClause
  let hypotheses ← hypotheses.toList.mapM fun h => do Render.prose (← instantiateMVars h.prop.expr)
  let target ← Render.prose (← instantiateMVars target)
  let sentence (t : Text) : Text := t.capitalize ++ "."
  let mut sentences : List Text := []
  unless clauses.isEmpty do sentences := sentences ++ [sentence (joinClauses clauses)]
  unless hypotheses.isEmpty do
    sentences := sentences ++
      [sentence ("suppose " ++ Text.joinAnd (hypotheses.map ("that " ++ ·.text)))]
  sentences := sentences ++ [sentence ("we need to show that " ++ target.text)]
  return Text.intercalate " " sentences

/-- Renders a structured `GoalContext` (Lean + English) from the current `MetaM` local context
and a goal target expression. Works both for `ProofIR` goals and raw `InfoTree` metavariables. -/
def renderGoalContextInLCtx (decls : Array LocalDecl) (target : Expr) (tag : Name) :
    MetaM GoalContext := do
  let target ← instantiateMVars target
  let visible := decls.filter fun d => !d.isAuxDecl && !d.binderInfo.isInstImplicit
  let (groups, hypotheses) ← contextObjects visible
  let implicit := groups.flatMap fun g => g.objects.filterMap fun o =>
    if (o.binderInfo == .implicit || o.binderInfo == .strictImplicit) && o.properties.isEmpty
    then some o.fvar else none
  let text := goalStateText groups hypotheses target
  let mut omitted : FVarIdSet := implicit.foldl (·.insert ·) {}
  let mut summary : Text := .empty
  let mut done := false
  for _ in [0:implicit.size] do
    let (out, state) ← text.run { omitted, plainElements := true, interactive := true } |>.run {}
    let named := omitted.toList.filter state.mentioned.contains
    if named.isEmpty then
      summary := out
      done := true
      break
    omitted := named.foldl (·.erase ·) omitted
  if !done then
    summary ← text.run { omitted, plainElements := true, interactive := true } |>.run' {}
  let targetLean ← exprLeanString target
  let targetEnglish ←
    (do return (← Render.prose target).text).run
      { omitted, plainElements := true, interactive := true } |>.run' {}
  let mut hypContexts : Array HypContext := #[]
  for d in visible do
    let ty ← instantiateMVars d.type
    let isP ← try isProp ty catch _ => pure false
    let leanType ← exprLeanString ty
    let val? ← match d.value? with
      | some v => some <$> exprLeanString (← instantiateMVars v)
      | none => pure none
    let english : Text ←
      if isP then
        (do return (← Render.prose ty).text).run
          { omitted, plainElements := true, interactive := true } |>.run' {}
      else
        (do
          let n ← Render.noun ty
          return Text.math (nameTex d.userName) ++ s!" is {n.article} {n.singular}" ++ n.qualifier
        ).run { omitted, plainElements := true, interactive := true } |>.run' {}
    hypContexts := hypContexts.push {
      name := toString d.userName.eraseMacroScopes
      leanType
      english
      isProp := isP
      value? := val?
    }
  -- Build statement-style merged English context items with many-to-many Lean name links.
  let findDeclName (fvar : FVarId) : Option String :=
    (visible.find? (·.fvarId == fvar)).map fun d => toString d.userName.eraseMacroScopes
  let renderGroupContext (g : ObjectGroup) : RenderM (Option Text) := do
    let om := (← read).omitted
    let objects := g.objects.filter (!om.contains ·.fvar)
    let some first := objects[0]? | return none
    let type ← instantiateMVars first.type.expr
    if first.binderInfo.isInstImplicit then
      mention type
      return some ("instance of " ++ (← exprCode type))
    let name (o : MathObject) := nameTex o.name
    if let .fvar t := type.consumeMData then
      if (← read).plainElements && om.contains t && first.properties.isEmpty &&
          first.value?.isNone then
        let names := objects.toList.map fun o => Text.math (name o)
        return some (match names with
          | [n] => n ++ " is arbitrary"
          | _ => Text.joinAnd names ++ " are arbitrary")
    if let some value := first.value? then
      let value ← instantiateMVars value.expr
      match ← Render.mathText? value with
      | some mt => return some (Text.math s!"{name first} =" ++ mt)
      | none =>
        mention value
        return some (Text.math (name first) ++ " = " ++ (← exprCode value))
    -- "$x, y \in A$": the set says what the objects are, so their type is omitted.
    if let #[property] := first.properties then
      if let some (set, .fvar x) := membership? (← instantiateMVars property.prop.expr) then
        if x == first.fvar && !set.containsFVar x then
          let lhsTex := ", ".intercalate (objects.toList.map name)
          if let some (ts, ps) ← Render.interactiveMath set then
            let opInfo ← Render.operatorAtom ``Distill.Set.mem "set membership"
            return some (Text.math lhsTex ++ Text.atom opInfo (Text.math "\\in") ++
              Render.wrapMathPrec ts ps 51)
    let noun ← Render.noun type
    let names := objects.toList.map fun o => Text.math (name o)
    let mut described ← objects.mapM (describe · (words := true))
    let shared := described[0]!
    unless described.all fun d =>
        d.adjectives == shared.adjectives && d.accessories == shared.accessories do
      described ← objects.mapM (describe · (words := false))
    let { adjectives, accessories, .. } := described[0]!
    let article := (adjectives[0]?.map (·.article)).getD noun.article
    let adjectives := String.join (adjectives.toList.map (s!"{·.text} "))
    let mut clause := match names with
      | [n] => n ++ s!" is {article} {adjectives}{noun.singular}" ++ noun.qualifier
      | _ => Text.joinAnd names ++ s!" are {adjectives}{noun.plural}" ++ noun.qualifier
    unless accessories.isEmpty do
      clause := clause ++ " with " ++ Text.joinAnd (accessories.toList.map (·.text))
    let clauses := described.flatMap (·.clauses)
    unless clauses.isEmpty do
      clause := clause ++ " such that " ++ Text.joinAnd clauses.toList
    return some clause
  let mut englishItems : Array EnglishContextItem := #[]
  for (g, gi) in groups.zipIdx do
    let text? ← (renderGroupContext g).run
      { omitted, plainElements := true, interactive := true } |>.run' {}
    if let some text := text? then
      let mut leanNames : Array String := #[]
      for o in g.objects do
        if !omitted.contains o.fvar then
          let nm := toString o.name.eraseMacroScopes
          unless leanNames.contains nm do leanNames := leanNames.push nm
          for prop in o.properties do
            if let some hFvar := prop.hyp? then
              if let some hNm := findDeclName hFvar then
                unless leanNames.contains hNm do leanNames := leanNames.push hNm
      englishItems := englishItems.push {
        id := s!"obj-{gi}"
        text
        isProp := false
        leanNames
      }
  for (h, hi) in hypotheses.zipIdx do
    let text ← (do return (← Render.prose (← instantiateMVars h.prop.expr)).text).run
      { omitted, plainElements := true, interactive := true } |>.run' {}
    let leanNames := match h.hyp?.bind findDeclName with
      | some nm => #[nm]
      | none => #[]
    englishItems := englishItems.push {
      id := s!"hyp-{hi}"
      text
      isProp := true
      leanNames
    }
  let tagStr := if tag.isAnonymous || tag.hasMacroScopes then "" else toString tag
  return {
    tag := tagStr
    hypotheses := hypContexts
    englishItems
    targetLean
    targetEnglish
    englishSummary := summary
  }

/--
A goal state in English (#91): its objects, its hypotheses and its target. "Let $A$ and $B$ be
sets and let $x \in A \cap B$. We need to show that $x \in A$." Objects of an implicit type
(`α`) are introduced only if something names them, as in statements. Runs inside
`ir.withContext`.
-/
def renderGoalState (ir : ProofIR) (g : MVarId) : MetaM Text := ir.withGoalContext g do
  let some gi := ir.goal? g | return "A goal of the Lean proof."
  let lctx ← getLCtx
  let decls := gi.context.filterMap fun h =>
    (lctx.find? h).filter fun d => !d.isAuxDecl && !d.binderInfo.isInstImplicit
  let (groups, hypotheses) ← contextObjects decls
  let implicit := groups.flatMap fun g => g.objects.filterMap fun o =>
    if (o.binderInfo == .implicit || o.binderInfo == .strictImplicit) && o.properties.isEmpty
    then some o.fvar else none
  let text := goalStateText groups hypotheses gi.target
  let mut omitted : FVarIdSet := implicit.foldl (·.insert ·) {}
  for _ in [0:implicit.size] do
    let (out, state) ← text.run { omitted, plainElements := true } |>.run {}
    let named := omitted.toList.filter state.mentioned.contains
    if named.isEmpty then return out
    omitted := named.foldl (·.erase ·) omitted
  text.run { omitted, plainElements := true } |>.run' {}

/-- Renders a structured `GoalContext` (Lean + English) for a `ProofIR` goal. -/
def renderGoalContext (ir : ProofIR) (g : MVarId) : MetaM (Option GoalContext) := ir.withGoalContext g do
  let some gi := ir.goal? g | return none
  let lctx ← getLCtx
  let decls := gi.context.filterMap (lctx.find? ·)
  some <$> renderGoalContextInLCtx decls gi.target gi.tag

/-! ## Proof steps -/

private def firstLine (ir : ProofIR) (n : Nat) : Option Text :=
  (ir.node? n).map (Text.code <| syntaxFirstLine ·.stx)

/-- The Lean a step came from, for a presentation that does not verify. -/
def renderUntranslated (ir : ProofIR) (nodes : Array Nat) : Text :=
  let sources := nodes.toList.filterMap (firstLine ir)
  if sources.isEmpty then "A step of the Lean proof that is not translated into English yet."
  else "The Lean proof continues with " ++ Text.joinAnd sources ++ "."

/-- What steps are written with, besides the step. -/
private structure ProofContext where
  ir : ProofIR
  /-- Every fact of the presentation, by id. -/
  claims : Std.HashMap Nat Claim

private partial def blockClaims (b : Block) (m : Std.HashMap Nat Claim) : Std.HashMap Nat Claim :=
  let add (m : Std.HashMap Nat Claim) (c : Claim) := m.insert c.id c
  let m := b.goal?.elim m (add m)
  b.steps.foldl (init := m) fun m s =>
    match s.kind with
    | .fix os => os.foldl (fun m o => o.properties.foldl add m) m
    | .assume cs _ | .derive cs => cs.foldl add m
    | .obtain os cs => cs.foldl add (os.foldl (fun m o => o.properties.foldl add m) m)
    | .claim c proof => blockClaims proof (add m c)
    | .suffices c | .conclude c | .gap c _ | .witness _ c => add m c
    | .split _ bs => bs.foldl (init := m) fun m b => blockClaims b.body (b.assumptions.foldl add m)
    | _ => m

private def declClaims (d : PresentedDecl) : Std.HashMap Nat Claim :=
  let m : Std.HashMap Nat Claim := d.hypotheses.foldl (fun m c => m.insert c.id c) {}
  let m := d.objects.foldl (init := m) fun m g => g.objects.foldl (init := m) fun m o =>
    o.properties.foldl (fun m c => m.insert c.id c) m
  blockClaims d.proof (m.insert d.conclusion.id d.conclusion)

/-- The facts a step establishes, which the next step can refer to with "hence". -/
private def established : StepKind → Array Nat
  | .fix os => os.flatMap (·.properties.map (·.id))
  | .assume cs _ | .derive cs => cs.map (·.id)
  | .obtain os cs => os.flatMap (·.properties.map (·.id)) ++ cs.map (·.id)
  | .claim c _ => #[c.id]
  | _ => #[]

/-- "P and Q", or "that P and that Q" when a clause is a sentence of its own. -/
private def statements (ps : List Prose) : Text :=
  if ps.all (·.simple) then Text.joinAnd (ps.map (·.text))
  else Text.joinAnd (ps.map ("that " ++ ·.text))

/-- The proposition `e` as something to list with others after "since": a clause if it is a
simple one, and otherwise a formula if it has one ("since $x \in C \to x \in A$ and
$x \in C$"). -/
private def listed (e : Expr) : RenderM Prose := do
  let p ← Render.prose e
  if p.simple then return p
  match ← Render.math e with
  | some m => return { text := m.text }
  | none => return p

/-- Full English statement of a cited theorem/axiom `decl` (used both in plain rendering and
on-demand hover resolution in `Distill.resolveAtom`). -/
def renderTheoremStatement (decl : Name) (args : Array Expr := #[]) : RenderM (Option Text) := do
  let some info := (← getEnv).find? decl | return none
  forallTelescope info.type fun xs conclusion => do
    let mut objects : Array Expr := #[]
    let mut hypotheses : Array Expr := #[]
    let mut omitted := (← read).omitted
    for x in xs do
      let decl ← x.fvarId!.getDecl
      if ← isProp decl.type then hypotheses := hypotheses.push decl.type
      else if (← isClass? decl.type).isSome then pure ()
      else
        objects := objects.push x
        -- `{α : Type}` is not something a written statement quantifies over.
        if decl.type.isSort && !decl.type.isProp && !decl.binderInfo.isExplicit then
          omitted := omitted.insert x.fvarId!
    withReader ({ · with omitted }) do
      let shown := objects.filter (!omitted.contains ·.fvarId!)
      -- "for all sets $A$ and $B$ and every element $x$ of …"
      let mut groups : Array (Expr × Array Expr) := #[]
      for x in shown do
        let type ← inferType x
        match groups.back? with
        | some (t, ys) =>
          if t == type then groups := groups.pop.push (t, ys.push x)
          else groups := groups.push (type, #[x])
        | none => groups := groups.push (type, #[x])
      let name (x : Expr) : RenderM Text := return Text.math (nameTex (← x.fvarId!.getUserName))
      let quantifiers ← groups.toList.mapM fun (type, ys) => do
        let n ← Render.noun type
        let names ← ys.toList.mapM name
        return match names with
          | [one] => s!"every {n.singular} " ++ one ++ n.qualifier
          | _ => s!"all {n.plural} " ++ Text.joinAnd names ++ n.qualifier
      let hypotheses ← hypotheses.toList.mapM (Render.prose ·)
      let conclusion ← Render.prose conclusion
      -- A cited theorem is one proved before this proof, which the reader must be told: a
      -- bare "the theorem that …" reads as a fact the proof never introduced.
      let mut text : Text := match info with
        | .thmInfo _ => "the previously proved theorem that "
        | .axiomInfo _ => "the axiom that "
        | _ => "the fact that "
      unless quantifiers.isEmpty do
        text := text ++ "for " ++ Text.joinAnd quantifiers ++ ", "
      if hypotheses.isEmpty then text := text ++ conclusion.text
      else text := text ++ "if " ++ Text.joinAnd (hypotheses.map (·.text)) ++ ", then " ++ conclusion.text
      -- What the theorem is applied to, where that is not said by its own variable names.
      let mut names := #[]
      let mut values := #[]
      for x in objects, a in args do
        unless shown.contains x do continue
        let some value ← Render.math a | continue
        let own := nameTex (← x.fvarId!.getUserName)
        names := names.push (Text.math own)
        values := values.push (value.tex, own)
      if values.any fun (value, own) => value != own then
        text := text ++ ", applied with " ++ Text.joinAnd (values.toList.map (Text.math ·.1)) ++
          " in place of " ++ Text.joinAnd names.toList
      return some text

/-- The theorem `decl` as a proof cites it: what its `Citation` says, or else its statement,
"the previously proved theorem that for all sets $A$ and $B$, $A \cap B \subseteq A$", followed by what it is
applied to (`args`: its arguments that are not proofs) when those are not its own variables.
`none` for a rule that is not named.

In interactive mode, emits an `.atom` carrying the theorem's canonical Lean name so full
statement, Lean signature, source file/module, and level links are displayed on hover rather than
inlined in the prose. -/
def citation (decl : Name) (args : Array Expr) : RenderM (Option Text) := do
  let interactive := (← read).interactive
  if let some c ← Render.renderer.phrase? Citation (mkConst decl) then
    if c.text.isEmpty then return none
    if interactive then
      let raw := c.text.toMarkup
      let (label, parenSummary?) := splitParenthetical raw
      let info : AtomInfo := {
        kind := .theorem
        title := label
        leanName? := some (toString decl)
        summary? := parenSummary?
      }
      return some (Text.atom info (if parenSummary?.isSome then Text.plain label else c.text))
    return some c.text
  if interactive then
    let shortName := shortConstName decl
    let info : AtomInfo := {
      kind := .theorem
      title := shortName
      leanName? := some (toString decl)
    }
    return some (Text.atom info ("the theorem " ++ Text.code shortName))
  renderTheoremStatement decl args

/-- "the definition of subset", "the definitions of subset and intersection"; just "definition"
(as in "by definition") if none of the definitions has a name.

In interactive mode, wraps each concept name in a `.definition` atom so its meaning appears on
hover instead of in parentheses inline. -/
def definitionsText (decls : Array Name) : RenderM (Option Text) := do
  if decls.isEmpty then return none
  let interactive := (← read).interactive
  let concepts ← decls.filterMapM fun d => do
    return (← Render.renderer.phrase? Concept (mkConst d)).map (d, ·)
  let named := if concepts.any (!·.2.background) then concepts.filter (!·.2.background) else concepts
  let named := named.foldl (init := #[]) fun acc (d, c) =>
    if acc.any (·.2.name == c.name) then acc else acc.push (d, c)
  -- The first time a definition is used, the text says what it is (or attaches it to hover in
  -- interactive mode).
  let mut parts : List Text := []
  for (d, c) in named do
    if interactive then
      let info : AtomInfo := {
        kind := .definition
        title := c.name
        leanName? := some (toString d)
        summary? := some c.definition.toMarkup
      }
      parts := parts ++ [Text.atom info (Text.plain c.name)]
    else if (← get).defined.contains c.name then
      parts := parts ++ [Text.plain c.name]
    else
      modify fun s => { s with defined := s.defined.insert c.name }
      parts := parts ++ [c.name ++ " (" ++ c.definition ++ ")"]
  return some <| match parts with
    | [] => "definition"
    | [one] => "the definition of " ++ one
    | several => "the definitions of " ++ Text.joinAnd several

/-- The reasons of a step, sorted: the facts it follows from, what it holds by, and whether it
only says what an untranslated Lean step did. -/
private structure Because where
  /-- Ids of the facts. -/
  facts : Array Nat := #[]
  premises : List Prose := []
  /-- "the definition of subset and the theorem that …", without "by". -/
  cited? : Option Text := none
  definitionsOnly : Bool := false
  automation : Bool := false

/-- Whether `decl` is the only constructor of its type and all its fields are proofs, like
`And.intro`: then its arguments are exactly what proving the goal needs. `Exists.intro` is not
(choosing a witness is one-way), nor is `Or.inl`. -/
private def isSoleConstructor (decl : Name) : RenderM Bool := do
  let some (.ctorInfo c) := (← getEnv).find? decl | return false
  let some (.inductInfo i) := (← getEnv).find? c.induct | return false
  unless i.ctors.length == 1 do return false
  forallTelescopeReducing c.type fun xs _ =>
    (xs.extract c.numParams xs.size).allM fun x => do isProp (← inferType x)

private def because (pc : ProofContext) (reasons : Array Reason) (conclusion : Array Claim)
    (previous : Array Nat := #[]) : RenderM Because := do
  let interactive := (← read).interactive
  -- An implication the step before just stated, applied to other facts here, is not listed
  -- again: "… we have that if $x \in C$, then $x \in A$. Since $x \in C$, we have $x \in A$."
  let otherFacts := reasons.filter fun | .fact id _ => !previous.contains id | _ => false
  let isJustStatedImplication (id : Nat) : Bool :=
    previous.contains id && !otherFacts.isEmpty &&
      (pc.claims[id]?).any fun c => c.prop.expr.consumeMData.isArrow
  let mut facts := #[]
  let mut premises : Array Prose := #[]
  let mut cited : Array Text := #[]
  let mut definitions := #[]
  let mut automation := false
  -- Whether a lemma is used that makes a `suffices` one-way, written or not. The constructor
  -- of a type with one constructor (`And.intro`) is not: its arguments are exactly what is
  -- needed. Any other (`Or.inl`) is.
  let mut lemma := false
  for r in reasons do
    match r with
    | .fact id _ =>
      let some c := pc.claims[id]? | continue
      -- A premise that is the conclusion says nothing.
      if facts.contains id || conclusion.any (·.prop.expr == c.prop.expr) then continue
      facts := facts.push id
      unless isJustStatedImplication id do
        let p ← listed (← instantiateMVars c.prop.expr)
        if interactive then
          let hypName? := c.hyp?.bind fun fv =>
            (pc.ir.hyp? fv).map (fun h => toString h.userName.eraseMacroScopes)
          let leanSig? ← try
            some <$> exprLeanString (← instantiateMVars c.prop.expr)
          catch _ => pure none
          let title := hypName?.getD "hypothesis"
          let info : AtomInfo := {
            kind := .hypothesis
            title
            leanName? := hypName?
            leanSignature? := leanSig?
          }
          premises := premises.push { p with text := Text.atom info p.text }
        else
          premises := premises.push p
    | .lemma decl args =>
      unless ← isSoleConstructor decl do lemma := true
      if let some t ← citation decl (args.map (·.expr)) then cited := cited.push t
    | .definition decl => definitions := definitions.push decl
    | .term proof => cited := cited.push (← exprCode proof.expr)
    | .automation _ => automation := true
  let definitions? ← definitionsText definitions
  let all := definitions?.toList ++ cited.toList
  return {
    facts, premises := premises.toList, automation
    cited? := if all.isEmpty then none else some (Text.joinAnd all)
    definitionsOnly := !lemma && cited.isEmpty && premises.isEmpty && definitions?.isSome }

/-- Checks whether a tactic syntax node is already written in native `Distill.English` syntax. -/
private def isNativeEnglishTactic (stx : Syntax) (rawSource : String) : Bool :=
  let kindStr := toString stx.getKind
  if kindStr.startsWith "Distill.English." then true
  else
    let prefixes := #[
      "Let ", "Fix ", "Assume ", "Suppose ", "We claim ", "We have ", "Since ",
      "Therefore ", "We conclude ", "Hence ", "By ", "We prove ", "We show ",
      "We split ", "Case ", "Obtain ", "Choose ", "Witness ", "Unfolding ",
      "Contradiction", "This contradicts "
    ]
    prefixes.any (rawSource.startsWith ·)

/-- An untranslated Lean step: what it is, and what it proves or leaves to prove. -/
private def untranslatedText (ir : ProofIR) (n : Nat) : RenderM Text := do
  let some node := ir.node? n | return renderUntranslated ir #[]
  let rawSource := syntaxFirstLine node.stx
  if isNativeEnglishTactic node.stx rawSource then
    let clean := rawSource.trimAscii.toString
    let withDot := if clean.endsWith "." || clean.endsWith "=>" then clean else clean ++ "."
    return Text.plain withDot
  let source : Text := Text.code rawSource
  let target (g : MVarId) : RenderM (Option Text) := do
    let some gi := ir.goal? g | return none
    let t ← instantiateMVars gi.target
    let isProposition : Bool ← try isProp t catch _ => pure false
    if isProposition then return some (← Render.prose t).text else return none
  let some before := node.goalsBefore[0]?
    | return "The Lean proof goes on with " ++ source ++
        ", but nothing is left to prove at that point, so this step proves nothing."
  let after := node.goalsAfter.filter (!node.goalsBefore.contains ·)
  let untranslated : Text := ", which is not translated into English yet"
  if after.isEmpty then
    match ← target before with
    | some t => return "Lean proves " ++ t ++ " here with the step " ++ source ++ untranslated ++ "."
    | none => return "Lean finishes this part with the step " ++ source ++ untranslated ++ "."
  let remaining ← after.toList.filterMapM target
  let text := "The Lean proof continues with the step " ++ source ++ untranslated ++ "."
  match remaining with
  | [] => return text
  | t :: ts =>
    if !ts.isEmpty && ts.all (· == t) then
      return text ++ s!" It splits the proof into {remaining.length} cases, in each of which it remains to show that " ++ t ++ "."
    return text ++ " After it, it remains to show " ++
      Text.joinAnd (remaining.map ("that " ++ ·)) ++ "."

/-- The parts of a conjunction `P ∧ Q ∧ …`. -/
private partial def conjuncts (e : Expr) : List Expr :=
  if e.isAppOfArity ``And 2 then conjuncts e.appFn!.appArg! ++ conjuncts e.appArg! else [e]

/-- Where a step stands in the text, which decides how it starts. -/
structure StepPlace where
  /-- The facts the step before it established. -/
  previous : Array Nat := #[]
  /-- Whether the step before it introduced objects or assumptions ("Let $x \in A$."). -/
  afterIntro : Bool := false
  /-- The goal the sentence before it announced ("First, we show that …", "We claim that …"),
  if this is the first step proving it. -/
  announced? : Option Expr := none
  /-- The last goal of the block that a definition restated ("by the definition of
  intersection, we need to show that …"), as the restatement and the goal it restated. -/
  restated? : Option (Expr × Expr) := none

/-- The sentence for one step. `none` for a step that is only structure (`split`: its branches
are introduced one by one). -/
private def stepTextCore (pc : ProofContext) (place : StepPlace) (s : ProofStep) (b : Because) :
    RenderM (Option Text) := do
  let previous := place.previous
  let prose (c : Claim) : RenderM Prose := do Render.prose (← instantiateMVars c.prop.expr)
  let sentence (t : Text) : Option Text := some (t.capitalize ++ ".")
  let by_ : Text := match b.cited? with
    | some t => " by " ++ t
    | none => .empty
  -- "Hence" when the step follows from what was just said, "since …" when it has to be recalled.
  let hence := !b.facts.isEmpty && b.facts.all previous.contains
  let then_ : Text := if place.afterIntro then "then " else "hence "
  let since := statements b.premises
  -- Its goal is the one just announced: say how it holds, not what it is again.
  let announced := match s.kind, place.announced? with
    | .conclude c, some g | .gap c _, some g => c.prop.expr == g
    | _, _ => false
  -- The goal is part of a conjunction the step before it established.
  let particular := match s.kind, b.facts, b.cited? with
    | .conclude goal, #[id], none =>
      previous.contains id && (pc.claims[id]?).any fun c =>
        let parts := conjuncts c.prop.expr
        (parts.length > 1 && parts.contains goal.prop.expr) ||
          (c.prop.expr == goal.prop.expr && previous.size > 1)
    | _, _, _ => false
  match s.kind with
  | .fix objects =>
    let clauses ← objects.toList.filterMapM fun o => groupClause { objects := #[o] }
    return sentence (joinClauses clauses)
  | .assume facts _ =>
    return sentence ("suppose " ++ Text.joinAnd (← facts.toList.mapM fun c => return "that " ++ (← prose c).text))
  | .derive facts =>
    let what := statements (← facts.toList.mapM prose)
    if b.automation then return sentence ("here we also know " ++
      Text.joinAnd (← facts.toList.mapM fun c => return "that " ++ (← prose c).text))
    -- "we have that if P, then Q by T" would leave unclear what "by T" belongs to.
    let proses ← facts.toList.mapM prose
    if !proses.all (·.simple) then
      if let some t := b.cited? then
        let lead : Text := if b.premises.isEmpty then .empty else "since " ++ since ++ ", "
        return sentence (lead ++ "by " ++ t ++ ", " ++ Text.joinAnd (proses.map (·.text)))
    if hence then return sentence (then_ ++ what ++ by_)
    if b.premises.isEmpty then return sentence ("we have " ++ what ++ by_)
    return sentence ("since " ++ since ++ ", we have " ++ what ++ by_)
  | .obtain objects facts =>
    let names := Text.joinAnd (objects.toList.map fun o => Text.math (nameTex o.name))
    let what := names ++ " such that " ++ statements (← facts.toList.mapM prose) ++ by_
    if hence then return sentence (then_ ++ "we obtain " ++ what)
    if b.premises.isEmpty then return sentence ("we obtain " ++ what)
    return sentence ("since " ++ since ++ ", we obtain " ++ what)
  | .claim fact _ => return sentence ("we claim that " ++ (← prose fact).text)
  | .conclude goal =>
    -- The goal a definition restated: conclude what it restated, not the restatement again
    -- ("since $x \in A$ and $x \in B$, we conclude that $x \in A \cap B$").
    let shown := match place.restated? with
      | some (r, g) => if r == goal.prop.expr then g else goal.prop.expr
      | none => goal.prop.expr
    let what := (← Render.prose (← instantiateMVars shown)).text
    if particular && !announced then return sentence ("in particular, " ++ what)
    if announced then
      if let #[.fact id _] := s.reasons then
        if (pc.claims[id]?).any (·.prop.expr == goal.prop.expr) then
          return sentence "we already know this"
      if s.reasons.isEmpty || (hence && b.cited?.isNone) then
        return sentence "this follows from what we have shown"
      if b.premises.isEmpty || hence then return sentence ("this holds" ++ by_)
      return sentence ("this follows from " ++ since ++ by_)
    -- `exact h`: the goal is a fact already.
    if let #[.fact id _] := s.reasons then
      if (pc.claims[id]?).any (·.prop.expr == goal.prop.expr) then
        return sentence ("we already know that " ++ what ++ ", which is what we needed to show")
    if s.reasons.isEmpty then return sentence ("therefore, " ++ what)
    if hence then return sentence (then_ ++ what ++ by_)
    if b.premises.isEmpty then return sentence ("we conclude that " ++ what ++ by_)
    return sentence ("since " ++ since ++ ", we conclude that " ++ what ++ by_)
  | .suffices goal =>
    let what := (← prose goal).text
    if b.definitionsOnly then return sentence ("by " ++ b.cited?.getD .empty ++ ", we need to show that " ++ what)
    let lead : Text := match b.premises.isEmpty, b.cited? with
      | true, none => .empty
      | true, some t => "by " ++ t ++ ", "
      | false, none => "since " ++ since ++ ", "
      | false, some t => "since " ++ since ++ ", by " ++ t ++ " "
    return sentence (lead ++ "it suffices to show that " ++ what)
  | .gap goal cause =>
    if announced then
      return some <| match cause with
        | .unfinished => "The Lean proof does not prove this yet."
        | .sorry => "The Lean proof leaves this out with " ++ Text.code "sorry" ++ "."
        | .error => "Lean reports an error here, so this is not proved yet."
    let what := "it remains to show that " ++ (← prose goal).text
    return some <| match cause with
      | .unfinished => what.capitalize ++ ", which the Lean proof does not do yet."
      | .sorry => what.capitalize ++ ": the Lean proof leaves this out with " ++ Text.code "sorry" ++ "."
      | .error => what.capitalize ++ ": Lean reports an error at this point, so this is not proved yet."
  | .untranslated n => return some (← untranslatedText pc.ir n)
  | .split .. => return none
  | _ => return some (renderUntranslated pc.ir s.origin.nodes)

/-- The sentence for one step (see `stepTextCore`). A definition counts as given (its
explanation is not repeated) only if the sentence cites it. -/
private def stepText (pc : ProofContext) (place : StepPlace) (s : ProofStep) :
    RenderM (Option Text) := do
  let conclusion := match s.kind with
    | .derive cs | .obtain _ cs => cs
    | .conclude c | .suffices c => #[c]
    | _ => #[]
  let defined := (← get).defined
  let b ← because pc s.reasons conclusion place.previous
  let text? ← stepTextCore pc place s b
  let cited := (b.cited?.map (·.toMarkup)).getD ""
  unless !cited.isEmpty && text?.any fun t => (t.toMarkup.splitOn cited).length > 1 do
    modify fun st => { st with defined }
  return text?

/-- The nodes of the first step of `steps` that has any. -/
private partial def firstNodes (steps : Array ProofStep) : Array Nat :=
  steps.foldl (init := #[]) fun acc s =>
    if !acc.isEmpty then acc
    else if !s.origin.nodes.isEmpty then s.origin.nodes
    else match s.kind with
      | .claim _ b => firstNodes b.steps
      | .split _ bs => bs.foldl (init := #[]) fun acc b =>
          if !acc.isEmpty then acc else firstNodes b.body.steps
      | _ => #[]

/-- The sentence that opens the `i`-th branch of a split: what is shown, or assumed, in it. -/
private def branchText (kind : IR.SplitKind) (i : Nat) (b : Branch) (sameGoals : Bool) :
    RenderM (Option Text) := do
  let prose (c : Claim) : RenderM Text := return (← Render.prose (← instantiateMVars c.prop.expr)).text
  let assumptions ← b.assumptions.toList.mapM fun c => return "that " ++ (← prose c)
  match kind with
  | .cases _ | .induction _ =>
    if assumptions.isEmpty then return none
    let lead : Text := if i == 0 then "First, suppose " else "Now suppose instead "
    return some (lead ++ Text.joinAnd assumptions ++ ".")
  | _ =>
    let some goal := b.body.goal? | return none
    -- Cases of one goal, which an untranslated step made: they differ in what they know.
    if sameGoals then
      return some (if i == 0 then "Consider the first case." else "Now consider the next case.")
    let lead : Text := if i == 0 then "First, we show that " else "Next, we show that "
    return some (lead ++ (← prose goal) ++ ".")

/-- The sentences of a block, in order. Nested proofs keep their own steps and source
locations. -/
private partial def renderBlock (pc : ProofContext) (b : Block) (announced? : Option Expr := none) :
    RenderM (Array RenderedStep × Bool) := do
  let mut out := #[]
  let mut place : StepPlace := { announced? }
  -- Whether something in the block is not proved: then nothing after it is concluded for free.
  let mut gapped := false
  for s in b.steps, i in [0:b.steps.size] do
    let free := s.reasons.isEmpty && match s.kind with | .conclude _ => true | _ => false
    unless gapped && free do
      if let some text ← stepText pc place s then
        out := out.push { step := s.id, nodes := s.origin.nodes, text }
    let restated? := match s.kind, s.goal? with
      | .suffices c, some g => if c.prop.expr != g && !s.reasons.isEmpty &&
          s.reasons.all (fun | .definition _ => true | _ => false)
          then some (c.prop.expr, g) else place.restated?
      | _, _ => place.restated?
    place := { previous := established s.kind, restated?
               afterIntro := match s.kind with | .fix _ | .assume .. => true | _ => false }
    match s.kind with
    | .gap .. => gapped := true
    | .claim fact proof =>
      let (steps, g) ← renderBlock pc proof (some fact.prop.expr)
      out := out ++ steps
      -- What follows uses the claim: say that it rests on something not proved.
      if g && i + 1 < b.steps.size then
        out := out.push { step := s.id, nodes := s.origin.nodes
                          text := "We go on as if this were proved." }
      gapped := gapped || g
    | .split kind branches =>
      for branch in branches, i in [0:branches.size] do
        let nodes := match firstNodes branch.body.steps with
          | #[] => s.origin.nodes
          | nodes => nodes
        let goals := branches.filterMap (·.body.goal?.map (·.prop.expr))
        let sameGoals := goals.size > 1 && goals.all (· == goals[0]!)
        let header? ← branchText kind i branch sameGoals
        if let some text := header? then
          out := out.push { step := s.id, nodes, text }
        let announced? := if header?.isSome && branch.assumptions.isEmpty && !sameGoals
          then branch.body.goal?.map (·.prop.expr) else none
        let (steps, g) ← renderBlock pc branch.body announced?
        out := out ++ steps
        gapped := gapped || g
      place := {}
    | _ => pure ()
  return (out, gapped)

/-- Every step as the Lean it came from. -/
private partial def quotedBlock (ir : ProofIR) (b : Block) : Array RenderedStep :=
  b.steps.flatMap fun s =>
    let own : Array RenderedStep :=
      if s.origin.nodes.isEmpty || s.origin.relation == .synthesized then #[]
      else #[{ step := s.id, nodes := s.origin.nodes, text := renderUntranslated ir s.origin.nodes }]
    own ++ match s.kind with
      | .claim _ proof => quotedBlock ir proof
      | .split _ branches => branches.flatMap (quotedBlock ir ·.body)
      | _ => #[]

/-- `ir` as the Lean it is, for a proof whose presentation `d` does not verify: the statement of
the declaration as Lean code, and each step as its source. Nothing here was translated, so
nothing can say something else than the Lean does. Runs inside `ir.withContext`. -/
def renderQuoted (ir : ProofIR) (d : PresentedDecl) : MetaM Rendered := do
  let env ← getEnv
  let statement? ← match if ir.isDeclBody then env.find? ir.decl else none with
    | some info => pure (some ((s!"{roleLabel d.role}. " : Text) ++ (← exprCode info.type) ++ "."))
    | none => pure none
  -- One sentence for a tactic, however many steps it was presented as.
  let steps := (quotedBlock ir d.proof).foldl (init := (#[], ({} : Std.HashSet (Array Nat))))
    (fun (acc, seen) s => if seen.contains s.nodes then (acc, seen) else (acc.push s, seen.insert s.nodes))
    |>.1
  let steps := if steps.isEmpty then
      #[{ step := 0, nodes := #[], text := renderUntranslated ir #[] }]
    else steps
  return { statement?, steps }

/-- The English of `d`, the presentation of `ir`, when only its statement verifies: the
statement in English, and the steps as their source. Runs inside `ir.withContext`. -/
def renderStatementOnly (ir : ProofIR) (d : PresentedDecl) (interactive : Bool := false) :
    MetaM Rendered := do
  let statement? ← ir.withGoalContext ir.rootGoal do
    if ir.isDeclBody && (← isProp d.conclusion.prop.expr) then some <$> renderStatement d interactive
    else pure none
  return { (← renderQuoted ir d) with statement? }

/-- The objects of the statement that its text does not introduce unless something names them:
the implicit ones without properties (`{α : Type}`). -/
private def implicitObjects (d : PresentedDecl) : FVarIdSet :=
  d.objects.foldl (init := {}) fun acc g => g.objects.foldl (init := acc) fun acc o =>
    if (o.binderInfo == .implicit || o.binderInfo == .strictImplicit) && o.properties.isEmpty
    then acc.insert o.fvar else acc

/-- The English of the steps of `d`. Runs inside `ir.withContext`. -/
def renderProof (ir : ProofIR) (d : PresentedDecl) (interactive : Bool := false) :
    MetaM (Array RenderedStep) :=
  d.withLocals do
    let pc : ProofContext := { ir, claims := declClaims d }
    (Prod.fst <$> renderBlock pc d.proof).run
      { omitted := implicitObjects d, plainElements := true, interactive } |>.run' {}

/-- The English of `d`, the presentation of `ir`. Runs inside `ir.withContext`. -/
def render (ir : ProofIR) (d : PresentedDecl) (interactive : Bool := false) : MetaM Rendered := do
  let statement? ← ir.withGoalContext ir.rootGoal do
    if ir.isDeclBody && (← isProp d.conclusion.prop.expr) then some <$> renderStatement d interactive
    else pure none
  return { statement?, steps := ← renderProof ir d interactive }

/-! ## Hierarchical interactive proof tree rendering -/

/-- A 0-based source span for the web editor and semantic scroll alignment. -/
structure RpcSpan where
  startLine : Nat
  startChar : Nat
  endLine : Nat
  endChar : Nat
  deriving Inhabited, Repr, BEq, FromJson, ToJson

/-- Converts a 1-based Lean `SourceSpan` into a 0-based `RpcSpan`. -/
def sourceSpanToRpc (s : SourceSpan) : RpcSpan where
  startLine := s.start.line - 1
  startChar := s.start.column
  endLine := s.stop.line - 1
  endChar := s.stop.column

/-- Extracts deduplicated 0-based `RpcSpan`s for a list of `ProofIR` node IDs. -/
def nodeRpcSpans (ir : ProofIR) (nodes : Array Nat) : Array RpcSpan := Id.run do
  let mut out : Array RpcSpan := #[]
  for n in nodes do
    match (ir.node? n).map (·.origin) with
    | some (IR.SyntaxOrigin.original span) | some (IR.SyntaxOrigin.synthetic span) =>
      let r := sourceSpanToRpc span
      unless out.contains r do out := out.push r
    | _ => pure ()
  return out

/-- Structured hover/semantic annotation anchored to a verified Lean constant, hypothesis,
variable, or operator occurring in the step's Lean proof span. -/
structure SpanAtom where
  /-- Canonical display/matching tokens (LaTeX command, Unicode operator, identifier, or concept phrase). -/
  triggers : Array String
  atom : AtomInfo
  deriving Inhabited, Repr, BEq, FromJson, ToJson

/-- User-authored English overlay reconciled onto a Lean span range during `Distill.inspect`
and `Distill.expandStep`. -/
structure AuthoredOverlay where
  nodeId : String
  leanStartLine : Nat
  leanEndLine : Nat
  authoredText : String
  correspondence : String := "verified"
  deriving Inhabited, Repr, BEq, ToJson

instance : FromJson AuthoredOverlay where
  fromJson? j := do
    let nodeId ← j.getObjValAs? String "nodeId"
    let leanStartLine ← j.getObjValAs? Nat "leanStartLine"
    let leanEndLine ← j.getObjValAs? Nat "leanEndLine"
    let authoredText ← j.getObjValAs? String "authoredText"
    let correspondence := (j.getObjValAs? String "correspondence").toOption.getD "verified"
    pure { nodeId, leanStartLine, leanEndLine, authoredText, correspondence }

/-- A step in the hierarchical interactive proof tree (unified schemaVersion 2). -/
structure InteractiveStep where
  /-- Persistent structural document ID (independent of transient Lean `MVarId`/`FVarId`s). -/
  id : String
  /-- Mathematical step kind (`"fix"`, `"assume"`, `"derive"`, `"claim"`, `"split"`, `"branch"`,
  `"calc"`, `"conclude"`, `"suffices"`, `"gap"`, `"untranslated"`, ...). -/
  kind : String
  /-- Rich interactive English text with IR-originating `.atom` references. -/
  text : Text
  /-- Many-to-many 0-based Lean source spans corresponding to this step. -/
  leanSpans : Array RpcSpan
  /-- Provenance relation (`"direct"`, `"partOf"`, `"consolidated"`, `"inferred"`, `"synthesized"`). -/
  originRelation : String
  /-- Ephemeral `ProofIR` node IDs for the current elaboration snapshot. -/
  nodeIds : Array Nat
  /-- First-line Lean tactic snippet if originating from tactic nodes. -/
  tactic? : Option String := none
  /-- Nested child steps (`claim` subproof, `split` branches, `calc` links). -/
  children : Array InteractiveStep := #[]
  /-- Whether on-demand detail expansion (`Distill.expandStep`) is available for this step. -/
  hasExpansion : Bool := false
  /-- Provenance of displayed prose: `"generated"` (Lean informalizer) or `"authored"` (user-written English). -/
  origin : String := "generated"
  /-- Stable authored node ID when `origin == "authored"`. -/
  authoredNodeId? : Option String := none
  /-- Live correspondence status when `origin == "authored"` (e.g. `"verified"`, `"unverified_reword"`, `"disputed"`, `"stale"`). -/
  correspondenceStatus? : Option String := none
  /-- Live InfoTree & IR semantic atoms covering `leanSpans`. -/
  spanAtoms : Array SpanAtom := #[]
  deriving Inhabited, Repr

private partial def interactiveStepToJson (s : InteractiveStep) : Json :=
  let children := s.children.map interactiveStepToJson
  json% {
    id: $(s.id),
    kind: $(s.kind),
    text: $(s.text),
    leanSpans: $(s.leanSpans),
    originRelation: $(s.originRelation),
    nodeIds: $(s.nodeIds),
    tactic?: $(s.tactic?),
    children: $children,
    hasExpansion: $(s.hasExpansion),
    origin: $(s.origin),
    authoredNodeId: $(s.authoredNodeId?),
    correspondenceStatus: $(s.correspondenceStatus?),
    spanAtoms: $(s.spanAtoms)
  }

instance : ToJson InteractiveStep where
  toJson := interactiveStepToJson

private partial def interactiveStepFromJson? (j : Json) : Except String InteractiveStep := do
  let id ← j.getObjValAs? String "id"
  let kind ← j.getObjValAs? String "kind"
  let text ← j.getObjValAs? Text "text"
  let leanSpans ← j.getObjValAs? (Array RpcSpan) "leanSpans"
  let originRelation ← j.getObjValAs? String "originRelation"
  let nodeIds ← j.getObjValAs? (Array Nat) "nodeIds"
  let tactic? := (j.getObjValAs? (Option String) "tactic?").toOption.join
  let children ← (← (← j.getObjVal? "children").getArr?).mapM interactiveStepFromJson?
  let hasExpansion ← j.getObjValAs? Bool "hasExpansion"
  let origin := (j.getObjValAs? String "origin").toOption.getD "generated"
  let authoredNodeId? := (j.getObjValAs? (Option String) "authoredNodeId").toOption.join
  let correspondenceStatus? := (j.getObjValAs? (Option String) "correspondenceStatus").toOption.join
  let spanAtoms := (j.getObjValAs? (Array SpanAtom) "spanAtoms").toOption.getD #[]
  pure {
    id, kind, text, leanSpans, originRelation, nodeIds, tactic?, children, hasExpansion,
    origin, authoredNodeId?, correspondenceStatus?, spanAtoms
  }

instance : FromJson InteractiveStep where
  fromJson? := interactiveStepFromJson?

/-- Path segment for building deterministic structural paths (`StructuralPath`). -/
inductive StepPathSeg where
  | step (idx : Nat)
  | branch (idx : Nat)
  | expand (idx : Nat)
  deriving Inhabited, Repr, BEq, DecidableEq

/-- Canonical string encoding of a single `StepPathSeg` (never contains `'/'`). -/
def StepPathSeg.encode : StepPathSeg → String
  | .step i => s!"s:{i}"
  | .branch i => s!"b:{i}"
  | .expand i => s!"e:{i}"

/-- Deterministic, injective encoding of a structural document path from a declaration name and
tree path (formally verified injective in `Distill.Informalizer.Invariants.makeDocumentId_injective`). -/
def makeDocumentId (decl : String) (path : List StepPathSeg) : String :=
  match path with
  | [] => s!"decl:{decl}"
  | segs => s!"decl:{decl}/{"/".intercalate (segs.map StepPathSeg.encode)}"

private def originRelationStr : OriginRelation → String
  | .direct => "direct"
  | .partOf => "partOf"
  | .consolidated => "consolidated"
  | .inferred => "inferred"
  | .synthesized => "synthesized"

private def stepKindStr : StepKind → String
  | .fix _ => "fix"
  | .assume .. => "assume"
  | .derive _ => "derive"
  | .obtain .. => "obtain"
  | .claim .. => "claim"
  | .suffices _ => "suffices"
  | .witness .. => "witness"
  | .calc .. => "calc"
  | .split .. => "split"
  | .contradiction => "contradiction"
  | .conclude _ => "conclude"
  | .untranslated _ => "untranslated"
  | .gap .. => "gap"

private def tacticSnippet? (ir : ProofIR) (nodes : Array Nat) : Option String :=
  let parts := nodes.toList.filterMap fun n => (ir.node? n).map (syntaxFirstLine ·.stx)
  if parts.isEmpty then none else some ("; ".intercalate parts)

private def hasExpandableDetail (s : ProofStep) : Bool :=
  s.expansion?.isSome

/-- Renders a `Block` into a hierarchical `Array InteractiveStep` tree, preserving nested
`claim` subproofs and `split` branches while marking expandable steps (`hasExpansion := true`)
for on-demand loading via `Distill.expandStep`. -/
private partial def renderInteractiveBlock (declName : String) (pc : ProofContext) (b : Block)
    (pathPrefix : List StepPathSeg) (announced? : Option Expr := none) :
    RenderM (Array InteractiveStep × Bool) := do
  let mut out : Array InteractiveStep := #[]
  let mut place : StepPlace := { announced? }
  let mut gapped := false
  for s in b.steps, i in [0:b.steps.size] do
    let segPath := pathPrefix ++ [.step i]
    let stepId := makeDocumentId declName segPath
    let free := s.reasons.isEmpty && match s.kind with | .conclude _ => true | _ => false
    let spans := nodeRpcSpans pc.ir s.origin.nodes
    let tactic? := tacticSnippet? pc.ir s.origin.nodes
    let rel := originRelationStr s.origin.relation
    let exp := hasExpandableDetail s
    match s.kind with
    | .claim fact proof =>
      let headerText := (← stepText pc place s).getD ("We claim that " ++ (← Render.prose (← instantiateMVars fact.prop.expr)).text ++ ".")
      let (children, g) ← renderInteractiveBlock declName pc proof segPath (some fact.prop.expr)
      let children :=
        if g && i + 1 < b.steps.size then
          children.push {
            id := makeDocumentId declName (segPath ++ [.step children.size])
            kind := "note"
            text := "We go on as if this were proved."
            leanSpans := spans
            originRelation := "synthesized"
            nodeIds := s.origin.nodes
          }
        else children
      out := out.push {
        id := stepId
        kind := "claim"
        text := headerText
        leanSpans := spans
        originRelation := rel
        nodeIds := s.origin.nodes
        tactic?
        children
        hasExpansion := exp
      }
      gapped := gapped || g
    | .split kind branches =>
      let goals := branches.filterMap (·.body.goal?.map (·.prop.expr))
      let sameGoals := goals.size > 1 && goals.all (· == goals[0]!)
      -- Collect parent goal hypotheses so untranslated `cases` branches can name their new assumptions.
      let parentHyps : FVarIdSet := Id.run do
        let mut set : FVarIdSet := {}
        if let some n0 := s.origin.nodes[0]? then
          if let some node := pc.ir.node? n0 then
            if let some g0 := node.goalsBefore[0]? then
              if let some gi := pc.ir.goal? g0 then
                for h in gi.context do set := set.insert h
        return set
      -- Flatten split branches directly into the parent list (like Rudin's expandable proofs) so
      -- collapsed proofs always read as self-contained statements without dangling wrappers.
      for branch in branches, bi in [0:branches.size] do
        let bPath := segPath ++ [.branch bi]
        let bNodes := match firstNodes branch.body.steps with
          | #[] => s.origin.nodes
          | nodes => nodes
        let mut header? ← branchText kind bi branch sameGoals
        let mut inferredAssumptions := false
        let mut bodyToRender := branch.body
        if sameGoals && branch.assumptions.isEmpty then
          -- First check if the branch starts with a leading `.assume` step (e.g. `cases h with | inl ha => ...`)
          if let some s0 := branch.body.steps[0]? then
            let leadingClaims? : Option (Array Claim) := match s0.kind with
              | .assume claims _ => some claims
              | .derive claims => some claims
              | _ => none
            if let some claims := leadingClaims? then
              let cs ← claims.toList.mapM fun c => do
                return "that " ++ (← Render.prose (← instantiateMVars c.prop.expr)).text
              unless cs.isEmpty do
                inferredAssumptions := true
                let lead : Text := if bi == 0 then "First, suppose " else "Now suppose instead "
                header? := some (lead ++ Text.joinAnd cs ++ ".")
                bodyToRender := { branch.body with steps := branch.body.steps.extract 1 branch.body.steps.size }
          if !inferredAssumptions then
            -- Fallback: inspect new Prop hypotheses introduced in this branch's initial goal.
            let mut newProps : Array Text := #[]
            if let some bn0 := bNodes[0]? then
              if let some bNode := pc.ir.node? bn0 then
                if let some bg0 := bNode.goalsBefore[0]? then
                  if let some bgi := pc.ir.goal? bg0 then
                    let lctx ← getLCtx
                    for h in bgi.context do
                      if !parentHyps.contains h then
                        if let some d := lctx.find? h then
                          if !d.isAuxDecl && (← try isProp d.type catch _ => pure false) then
                            let pt := (← Render.prose (← instantiateMVars d.type)).text
                            newProps := newProps.push ("that " ++ pt)
            if !newProps.isEmpty then
              inferredAssumptions := true
              let lead : Text := if bi == 0 then "First, suppose " else "Now suppose instead "
              header? := some (lead ++ Text.joinAnd newProps.toList ++ ".")
            else if let some goal := branch.body.goal? then
              let goalText := (← Render.prose (← instantiateMVars goal.prop.expr)).text
              header? := some (s!"Case {bi + 1}: we show that " ++ goalText ++ ".")
        let headerText := header?.getD (s!"Case {bi + 1}.")
        let bAnnounced? := if header?.isSome && branch.assumptions.isEmpty && !sameGoals && !inferredAssumptions
          then bodyToRender.goal?.map (·.prop.expr) else none
        let (children, g) ← renderInteractiveBlock declName pc bodyToRender bPath bAnnounced?
        out := out.push {
          id := makeDocumentId declName bPath
          kind := "branch"
          text := headerText
          leanSpans := nodeRpcSpans pc.ir bNodes
          originRelation := rel
          nodeIds := bNodes
          tactic? := tacticSnippet? pc.ir bNodes
          children
          hasExpansion := false
        }
        gapped := gapped || g
      place := {}
      continue
    | .gap .. =>
      gapped := true
      if let some text ← stepText pc place s then
        out := out.push {
          id := stepId
          kind := "gap"
          text
          leanSpans := spans
          originRelation := rel
          nodeIds := s.origin.nodes
          tactic?
          hasExpansion := exp
        }
    | _ =>
      unless gapped && free do
        if let some text ← stepText pc place s then
          out := out.push {
            id := stepId
            kind := stepKindStr s.kind
            text
            leanSpans := spans
            originRelation := rel
            nodeIds := s.origin.nodes
            tactic?
            hasExpansion := exp
          }
    let restated? := match s.kind, s.goal? with
      | .suffices c, some g => if c.prop.expr != g && !s.reasons.isEmpty &&
          s.reasons.all (fun | .definition _ => true | _ => false)
          then some (c.prop.expr, g) else place.restated?
      | _, _ => place.restated?
    place := { previous := established s.kind, restated?
               afterIntro := match s.kind with | .fix _ | .assume .. => true | _ => false }
  return (out, gapped)

/-! ## Unified Presentation IR: SpanAtom Collection, Authored Annotation & Overlay Reconciliation -/

/-- Canonical operator triggers (LaTeX commands, Unicode symbols, and concept words) for common
mathematical constants and operator symbols. -/
def operatorTriggersFor (leanName? : Option String) (raw : String := "") : Array String := Id.run do
  let ln := leanName?.getD ""
  let r := raw.trimAscii.toString
  if ln == "Distill.Set.mem" || ln == "Membership.mem" || r == "\\in" || r == "∈" || r == "\\notin" || r == "∉" then
    return #["\\in", "∈", "\\notin", "∉", "set membership"]
  if ln == "Distill.Set.Subset" || ln == "HasSubset.Subset" || r == "\\subseteq" || r == "\\subset" || r == "⊆" then
    return #["\\subseteq", "\\subset", "⊆", "subset"]
  if ln == "Distill.Set.Intersection" || ln == "Inter.inter" || r == "\\cap" || r == "∩" then
    return #["\\cap", "∩", "intersection"]
  if ln == "Distill.Set.Union" || ln == "Union.union" || r == "\\cup" || r == "∪" then
    return #["\\cup", "∪", "union"]
  if ln == "Not" || r == "\\neg" || r == "\\lnot" || r == "¬" then
    return #["\\neg", "\\lnot", "¬", "negation"]
  if ln == "And" || r == "\\land" || r == "\\wedge" || r == "∧" then
    return #["\\land", "\\wedge", "∧", "conjunction"]
  if ln == "Or" || r == "\\lor" || r == "\\vee" || r == "∨" then
    return #["\\lor", "\\vee", "∨", "disjunction"]
  if r == "\\to" || r == "\\rightarrow" || r == "→" then
    return #["\\to", "\\rightarrow", "→", "implication"]
  if ln == "Iff" || r == "\\leftrightarrow" || r == "\\iff" || r == "↔" then
    return #["\\leftrightarrow", "\\iff", "↔", "iff"]
  return #[]

private def dedupStrings (xs : Array String) : Array String := Id.run do
  let mut out : Array String := #[]
  for x in xs do
    let t := x.trimAscii.toString
    if !t.isEmpty && !out.contains t then
      out := out.push t
  return out

private def spanAtomKey (a : AtomInfo) : String :=
  s!"{reprStr a.kind}|{a.leanName?.getD ""}|{a.title}"

private def preferAtomInfo (a b : AtomInfo) : AtomInfo :=
  { a with
    summary? := a.summary? <|> b.summary?
    leanSignature? := a.leanSignature? <|> b.leanSignature?
    module? := a.module? <|> b.module?
    sourceLine? := a.sourceLine? <|> b.sourceLine?
    doc? := a.doc? <|> b.doc?
  }

/-- Merges two arrays of `SpanAtom`, deduplicating by `(kind, leanName?, title)` and combining
their trigger lists and metadata. -/
def mergeSpanAtoms (a b : Array SpanAtom) : Array SpanAtom := Id.run do
  let mut out : Array SpanAtom := #[]
  let mut idxByKey : Std.HashMap String Nat := {}
  for sa in a ++ b do
    let k := spanAtomKey sa.atom
    match idxByKey.get? k with
    | some idx =>
      let prev := out[idx]!
      let merged : SpanAtom := {
        triggers := dedupStrings (prev.triggers ++ sa.triggers)
        atom := preferAtomInfo prev.atom sa.atom
      }
      out := out.set! idx merged
    | none =>
      let cleanTriggers := dedupStrings sa.triggers
      if !cleanTriggers.isEmpty then
        idxByKey := idxByKey.insert k out.size
        out := out.push { sa with triggers := cleanTriggers }
  return out

private def leafTextPlain (t : Text) : String :=
  String.join <| t.leaves.toList.map fun
    | .plain s => s
    | .math tex => tex
    | .code lean => lean
    | _ => ""

/-- Extracts all `SpanAtom`s from existing `Text.atom` nodes in `t`. -/
partial def collectTextSpanAtoms (t : Text) : Array SpanAtom :=
  go t #[]
where
  go (t : Text) (acc : Array SpanAtom) : Array SpanAtom :=
    match t with
    | .seq parts => parts.foldl (fun acc p => go p acc) acc
    | .atom info body =>
      let sa : SpanAtom := Id.run do
        let raw := (leafTextPlain body).trimAscii.toString
        let mut triggers : Array String := #[]
        if !raw.isEmpty then triggers := triggers.push raw
        if !info.title.trimAscii.toString.isEmpty then triggers := triggers.push info.title.trimAscii.toString
        if let some ln := info.leanName? then
          triggers := triggers.push ln
          let parts := ln.splitOn "."
          if parts.length > 1 then
            if let some last := parts.getLast? then
              triggers := triggers.push last
            if parts.length > 2 then
              triggers := triggers.push (".".intercalate (parts.drop (parts.length - 2)))
        triggers := triggers ++ operatorTriggersFor info.leanName? raw
        return { triggers := dedupStrings triggers, atom := info }
      let acc' := mergeSpanAtoms acc #[sa]
      go body acc'
    | _ => acc

/-- Collects all `SpanAtom`s present on `step` (`step.spanAtoms`, `step.text`, and recursively
`step.children`). -/
partial def collectStepSpanAtoms (step : InteractiveStep) : Array SpanAtom :=
  let fromText := collectTextSpanAtoms step.text
  let fromChildren := step.children.foldl (fun acc c => mergeSpanAtoms acc (collectStepSpanAtoms c)) #[]
  mergeSpanAtoms step.spanAtoms (mergeSpanAtoms fromText fromChildren)

/-- Populates `spanAtoms` recursively across an `InteractiveStep` tree from its `Text.atom` nodes
and children. -/
partial def populateStepSpanAtoms (step : InteractiveStep) : InteractiveStep :=
  let children' := step.children.map populateStepSpanAtoms
  let childAtoms := children'.foldl (fun acc c => mergeSpanAtoms acc c.spanAtoms) #[]
  let merged := mergeSpanAtoms step.spanAtoms (mergeSpanAtoms (collectTextSpanAtoms step.text) childAtoms)
  { step with children := children', spanAtoms := merged }

private inductive AuthoredSegment where
  | plain (s : String)
  | math (tex : String)
  | code (lean : String)

private def parseAuthoredSegments (s : String) : Array AuthoredSegment := Id.run do
  let chars := s.toList.toArray
  let n := chars.size
  let mut out : Array AuthoredSegment := #[]
  let mut buf : Array Char := #[]
  let flushPlain (out : Array AuthoredSegment) (buf : Array Char) : Array AuthoredSegment × Array Char :=
    if buf.isEmpty then (out, #[])
    else (out.push (.plain (String.ofList buf.toList)), #[])
  let mut i : Nat := 0
  while i < n do
    let c := chars[i]!
    if c == '\\' && i + 1 < n && chars[i + 1]! == '$' then
      buf := buf.push '$'
      i := i + 2
    else if c == '$' then
      let isDouble := i + 1 < n && chars[i + 1]! == '$'
      let startIdx := if isDouble then i + 2 else i + 1
      let mut j := startIdx
      let mut found := false
      while j < n && !found do
        if chars[j]! == '\\' && j + 1 < n && chars[j + 1]! == '$' then
          j := j + 2
        else if isDouble && chars[j]! == '$' && j + 1 < n && chars[j + 1]! == '$' then
          found := true
        else if !isDouble && chars[j]! == '$' then
          found := true
        else
          j := j + 1
      if found && j > startIdx then
        let (out', buf') := flushPlain out buf
        out := out'; buf := buf'
        let inner := String.ofList (chars.extract startIdx j).toList
        out := out.push (.math inner)
        i := if isDouble then j + 2 else j + 1
      else
        buf := buf.push c
        i := i + 1
    else if c == '`' then
      let startIdx := i + 1
      let mut j := startIdx
      let mut found := false
      while j < n && !found do
        if chars[j]! == '`' then found := true
        else j := j + 1
      if found && j > startIdx then
        let (out', buf') := flushPlain out buf
        out := out'; buf := buf'
        let inner := String.ofList (chars.extract startIdx j).toList
        out := out.push (.code inner)
        i := j + 1
      else
        buf := buf.push c
        i := i + 1
    else
      buf := buf.push c
      i := i + 1
  let (out', _) := flushPlain out buf
  return out'

private def isWordChar (c : Char) : Bool :=
  c.isAlphanum || c == '_'

private def isUnicodeMathOp (c : Char) : Bool :=
  c == '∈' || c == '∉' || c == '⊆' || c == '∩' || c == '∪' ||
  c == '¬' || c == '∧' || c == '∨' || c == '→' || c == '↔'

private def charsMatchAt (haystack needle : Array Char) (pos : Nat) (caseSensitive : Bool) : Bool := Id.run do
  if pos + needle.size > haystack.size then return false
  for k in [0:needle.size] do
    let a := haystack[pos + k]!
    let b := needle[k]!
    if caseSensitive then
      if a != b then return false
    else
      if a.toLower != b.toLower then return false
  return true

private def annotateMathSegment (tex : String)
    (mathTriggers : Array (Array Char × String × AtomInfo)) : Text := Id.run do
  if mathTriggers.isEmpty then return .math tex
  let mc := tex.toList.toArray
  let n := mc.size
  let mut parts : Array Text := #[]
  let mut buf : Array Char := #[]
  let flushBuf (parts : Array Text) (buf : Array Char) : Array Text × Array Char :=
    if buf.isEmpty then (parts, #[])
    else (parts.push (.math (String.ofList buf.toList)), #[])
  let mut i : Nat := 0
  while i < n do
    let mut matched : Option (Nat × AtomInfo) := none
    for (tChars, tStr, info) in mathTriggers do
      if matched.isNone && charsMatchAt mc tChars i true then
        let endIdx := i + tChars.size
        let ok :=
          if tStr.startsWith "\\" then
            if let some lastC := tChars.back? then
              if lastC.isAlpha then
                endIdx >= n || !mc[endIdx]!.isAlpha
              else true
            else true
          else if tChars.size == 1 && isUnicodeMathOp tChars[0]! then
            true
          else
            let leftOk := i == 0 || (!isWordChar mc[i - 1]! && mc[i - 1]! != '\\')
            let rightOk := endIdx >= n || !isWordChar mc[endIdx]!
            leftOk && rightOk
        if ok then
          matched := some (tChars.size, info)
    match matched with
    | some (len, info) =>
      let (parts', buf') := flushBuf parts buf
      parts := parts'; buf := buf'
      let seg := String.ofList (mc.extract i (i + len)).toList
      parts := parts.push (.atom info (.math seg))
      i := i + len
    | none =>
      buf := buf.push mc[i]!
      i := i + 1
  let (parts', _) := flushBuf parts buf
  if parts'.size == 1 then return parts'[0]!
  return .seq parts'

private def annotatePlainSegment (s : String)
    (proseTriggers : Array (Array Char × Bool × AtomInfo)) : Text := Id.run do
  if proseTriggers.isEmpty then return .plain s
  let pc := s.toList.toArray
  let n := pc.size
  let mut parts : Array Text := #[]
  let mut buf : Array Char := #[]
  let flushBuf (parts : Array Text) (buf : Array Char) : Array Text × Array Char :=
    if buf.isEmpty then (parts, #[])
    else (parts.push (.plain (String.ofList buf.toList)), #[])
  let mut i : Nat := 0
  while i < n do
    let mut matched : Option (Nat × AtomInfo) := none
    for (tChars, caseSens, info) in proseTriggers do
      if matched.isNone && charsMatchAt pc tChars i caseSens then
        let endIdx := i + tChars.size
        let isSingleOp := tChars.size == 1 && isUnicodeMathOp tChars[0]!
        let ok :=
          if isSingleOp then true
          else
            let leftOk := i == 0 || !isWordChar pc[i - 1]!
            let rightOk := endIdx >= n || !isWordChar pc[endIdx]!
            leftOk && rightOk
        if ok then
          matched := some (tChars.size, info)
    match matched with
    | some (len, info) =>
      let (parts', buf') := flushBuf parts buf
      parts := parts'; buf := buf'
      let seg := String.ofList (pc.extract i (i + len)).toList
      parts := parts.push (.atom info (.plain seg))
      i := i + len
    | none =>
      buf := buf.push pc[i]!
      i := i + 1
  let (parts', _) := flushBuf parts buf
  if parts'.size == 1 then return parts'[0]!
  return .seq parts'

/-- Parses `authoredText` into rich `Text` (`plain`, `math`, `code`) and attaches live
`Text.atom` hover nodes from `spanAtoms` to both mathematical operators/symbols inside math
segments and recognized concept/definition/theorem/hypothesis phrases in prose and code segments. -/
def annotateAuthoredText (authoredText : String) (spanAtoms : Array SpanAtom) : Text := Id.run do
  let segs := parseAuthoredSegments authoredText
  let mut mathTriggers : Array (Array Char × String × AtomInfo) := #[]
  let mut proseTriggers : Array (Array Char × Bool × AtomInfo) := #[]
  let mut codeTriggers : Array (String × AtomInfo) := #[]
  for sa in spanAtoms do
    for rawTrig in sa.triggers do
      let t := rawTrig.trimAscii.toString
      if t.isEmpty then continue
      let tc := t.toList.toArray
      codeTriggers := codeTriggers.push (t, sa.atom)
      let isOpTex := t.startsWith "\\"
      let isSingleUnicodeOp := tc.size == 1 && isUnicodeMathOp tc[0]!
      let isIdentLike := !t.contains ' ' && tc.all (fun c => isWordChar c || c == '.')
      if isOpTex || isSingleUnicodeOp || (isIdentLike && (sa.atom.kind == .hypothesis || sa.atom.kind == .variable || sa.atom.kind == .theorem)) then
        mathTriggers := mathTriggers.push (tc, t, sa.atom)
      if isSingleUnicodeOp then
        proseTriggers := proseTriggers.push (tc, true, sa.atom)
      else if !isOpTex && tc.size >= 2 then
        let caseSens :=
          sa.atom.kind == .hypothesis || sa.atom.kind == .variable || tc.size <= 3
        proseTriggers := proseTriggers.push (tc, caseSens, sa.atom)
  let mathSorted := (mathTriggers.toList.mergeSort (fun a b => a.1.size ≥ b.1.size)).toArray
  let proseSorted := (proseTriggers.toList.mergeSort (fun a b => a.1.size ≥ b.1.size)).toArray
  let mut out : Array Text := #[]
  for seg in segs do
    match seg with
    | .plain s => out := out.push (annotatePlainSegment s proseSorted)
    | .math tex => out := out.push (annotateMathSegment tex mathSorted)
    | .code lean =>
      let trimmed := lean.trimAscii.toString
      match codeTriggers.find? (fun (t, _) => t == trimmed) with
      | some (_, info) => out := out.push (.atom info (.code lean))
      | none => out := out.push (.code lean)
  return .seq (Text.normalizeNodes (.seq out))

/-- Checks whether `step`'s `leanSpans` fall entirely within `[ov.leanStartLine, ov.leanEndLine]`.
Synthetic `kind == "branch"` wrappers are NEVER matched so case-split structure is preserved. -/
def stepMatchesOverlay (step : InteractiveStep) (ov : AuthoredOverlay) : Bool :=
  step.kind != "branch" &&
  !step.leanSpans.isEmpty &&
  step.leanSpans.all fun sp => sp.startLine >= ov.leanStartLine && sp.endLine <= ov.leanEndLine

private def findMatchingOverlay (step : InteractiveStep) (overlays : Array AuthoredOverlay) :
    Option AuthoredOverlay :=
  let matching := overlays.filter (stepMatchesOverlay step ·)
  matching.foldl (init := none) fun best? ov =>
    match best? with
    | none => some ov
    | some best =>
      let ovLen := ov.leanEndLine - ov.leanStartLine
      let bestLen := best.leanEndLine - best.leanStartLine
      if ovLen < bestLen then some ov else some best

/-- Recursively reconciles a declaration's `InteractiveStep` tree against `authoredOverlays`.
Any contiguous run of sibling steps whose `leanSpans` fall within `[ov.leanStartLine, ov.leanEndLine]`
collapses into ONE `InteractiveStep` with `origin := "authored"`, live `Text.atom` hovers,
merged `leanSpans`/`spanAtoms`, and `hasExpansion := run.size >= 2 || run.any (·.hasExpansion)`.
Synthetic `kind == "branch"` wrappers are never swallowed. -/
partial def reconcileStepsWithOverlays (steps : Array InteractiveStep)
    (overlays : Array AuthoredOverlay) : Array InteractiveStep := Id.run do
  if overlays.isEmpty then return steps
  let mut out : Array InteractiveStep := #[]
  let mut i : Nat := 0
  while i < steps.size do
    let s := steps[i]!
    if let some ov := findMatchingOverlay s overlays then
      let mut j := i + 1
      while j < steps.size && stepMatchesOverlay steps[j]! ov do
        j := j + 1
      let run := steps.extract i j
      let mut mergedSpans : Array RpcSpan := #[]
      let mut mergedNodeIds : Array Nat := #[]
      let mut mergedSpanAtoms : Array SpanAtom := #[]
      let mut tactics : Array String := #[]
      for r in run do
        for sp in r.leanSpans do
          unless mergedSpans.contains sp do mergedSpans := mergedSpans.push sp
        for nid in r.nodeIds do
          unless mergedNodeIds.contains nid do mergedNodeIds := mergedNodeIds.push nid
        mergedSpanAtoms := mergeSpanAtoms mergedSpanAtoms (collectStepSpanAtoms r)
        if let some t := r.tactic? then
          unless tactics.contains t do tactics := tactics.push t
      let hasExp := run.size >= 2 || run.any (·.hasExpansion)
      let children :=
        if run.size == 1 then
          reconcileStepsWithOverlays s.children overlays
        else
          #[]
      let mergedTactic? :=
        if tactics.isEmpty then none else some ("; ".intercalate tactics.toList)
      out := out.push {
        id := ov.nodeId
        kind := s.kind
        text := annotateAuthoredText ov.authoredText mergedSpanAtoms
        leanSpans := mergedSpans
        originRelation := if run.size == 1 then s.originRelation else "consolidated"
        nodeIds := mergedNodeIds
        tactic? := mergedTactic?
        children
        hasExpansion := hasExp
        origin := "authored"
        authoredNodeId? := some ov.nodeId
        correspondenceStatus? := some ov.correspondence
        spanAtoms := mergedSpanAtoms
      }
      i := j
    else
      let children' := reconcileStepsWithOverlays s.children overlays
      out := out.push { s with children := children' }
      i := i + 1
  return out

/-- Finds the contiguous run of Lean-generated `InteractiveStep`s collapsed by `ov` in `steps`
(recursing into children and never swallowing `kind == "branch"` wrappers). -/
partial def findOverlayRun (steps : Array InteractiveStep) (ov : AuthoredOverlay) :
    Option (Array InteractiveStep) := Id.run do
  let mut i : Nat := 0
  while i < steps.size do
    let s := steps[i]!
    if stepMatchesOverlay s ov then
      let mut j := i + 1
      while j < steps.size && stepMatchesOverlay steps[j]! ov do
        j := j + 1
      return some (steps.extract i j)
    else
      if let some found := findOverlayRun s.children ov then
        return some found
      i := i + 1
  return none

/-- Renders the hierarchical interactive proof tree for a verified `PresentedDecl`. -/
def renderInteractiveTree (ir : ProofIR) (d : PresentedDecl) : MetaM (Array InteractiveStep) :=
  d.withLocals do
    let pc : ProofContext := { ir, claims := declClaims d }
    let declName := toString ir.decl
    let steps ← (Prod.fst <$> renderInteractiveBlock declName pc d.proof []).run
      { omitted := implicitObjects d, plainElements := true, interactive := true } |>.run' {}
    return steps.map populateStepSpanAtoms

/-- Renders a fallback interactive tree from quoted steps when verification did not accept the
presentation (honest partiality). -/
def renderQuotedInteractiveTree (ir : ProofIR) (d : PresentedDecl) : Array InteractiveStep :=
  let declName := toString ir.decl
  let raw := quotedBlock ir d.proof
  let dedup := raw.foldl (init := (#[], ({} : Std.HashSet (Array Nat))))
    (fun (acc, seen) s => if seen.contains s.nodes then (acc, seen) else (acc.push s, seen.insert s.nodes))
    |>.1
  let steps := if dedup.isEmpty then
      #[{ step := 0, nodes := #[], text := renderUntranslated ir #[] }]
    else dedup
  steps.zipIdx.map fun (s, i) => {
    id := makeDocumentId declName [.step i]
    kind := "untranslated"
    text := s.text
    leanSpans := nodeRpcSpans ir s.nodes
    originRelation := "direct"
    nodeIds := s.nodes
    tactic? := tacticSnippet? ir s.nodes
  }

/-- Finds the `expansion?` block for a persistent `stepId` within `b`, if present. -/
private partial def findExpansionBlock (declName : String) (b : Block)
    (pathPrefix : List StepPathSeg) (targetId : String) : Option (Block × List StepPathSeg) := Id.run do
  for s in b.steps, i in [0:b.steps.size] do
    let segPath := pathPrefix ++ [.step i]
    if makeDocumentId declName segPath == targetId then
      if let some exp := s.expansion? then
        return some (exp, segPath ++ [.expand 0])
      return none
    match s.kind with
    | .claim _ proof =>
      if let some found := findExpansionBlock declName proof segPath targetId then
        return some found
    | .split _ branches =>
      for branch in branches, bi in [0:branches.size] do
        if let some found := findExpansionBlock declName branch.body (segPath ++ [.branch bi]) targetId then
          return some found
    | _ => pure ()
  return none

/-- On-demand rendering of a step's `expansion?` block (`Distill.expandStep`). -/
def renderStepExpansion (ir : ProofIR) (d : PresentedDecl) (targetId : String) :
    MetaM (Option (Array InteractiveStep)) :=
  d.withLocals do
    let declName := toString ir.decl
    let some (expBlock, expPath) := findExpansionBlock declName d.proof [] targetId | return none
    let pc : ProofContext := { ir, claims := declClaims d }
    let (steps, _) ← (renderInteractiveBlock declName pc expBlock expPath).run
      { omitted := implicitObjects d, plainElements := true, interactive := true } |>.run' {}
    return some steps

end Distill.Informalizer
