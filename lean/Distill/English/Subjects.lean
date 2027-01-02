import Distill.English.Construct
import Distill.English.GoalTracking

/-!
# What "it", "which" and "both sides" are

A clause can leave out what it is about: "which is even", "and is therefore odd", "both sides are 0", "the statement
says". These fill it in from the clause before, or from the goal.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

/-- In `stx`, `x` stands for `value`: there is nothing in context with that name. -/
private partial def noteValue (stx : Syntax) (x : Name) (value : Syntax) : TacticM Unit := withMainContext do
  let v ← Tactic.elabTerm value none
  let rec note (stx : Syntax) : TacticM Unit := do
    if stx.isIdent && stx.getId.eraseMacroScopes == x then Term.addTermInfo' stx v
    for part in stx.getArgs do note part
  note stx

/-- "When n = 0, both sides are 0" and "If n = 0, the statement is true", where the goal has `0` in place of `n`:
nothing here is called `n`, and the rest is about the goal, so `n` only says which goal that is. -/
private def aboutThisValue? (clause : Syntax) : TacticM (Option Syntax) := do
  if (← getGoals).isEmpty then return none
  let some claim := claimOf? (← getEnv) clause | return none
  let condition := mainReading claim
  unless condition.isOfKind dpIf && condition[1].isOfKind dpTerm do return none
  let `($x:ident = $value) := condition[1][0] | return none
  let isKnown ← withMainContext do
    let some d := (← getLCtx).findFromUserName? x.getId | return false
    -- Something that neither the goal nor any fact is about can still be called `n`.
    let facts ← (← getLCtx).decls.toArray.filterMap id |>.filterM fun d => isProp d.type
    return (← facts.anyM fun h => return (← instantiateMVars h.type).containsFVar d.fvarId) ||
      (← instantiateMVars (← getMainTarget)).containsFVar d.fvarId
  if isKnown then return none
  let isAboutGoal := (condition[3].find? (·.isOfKind ``goalWordTerm)).isSome
  if !isAboutGoal || (condition[3].find? fun s => s.isIdent && s.getId == x.getId).isSome then return none
  -- The value has to occur in the goal.
  let occurs ← withMainContext do
    let goal ← instantiateMVars (← getMainTarget)
    let some v ← observing? (Term.withoutErrToSorry <| Tactic.elabTerm value none) | return false
    return (← kabstract goal v).hasLooseBVars
  if !occurs then return none
  noteValue condition x.getId value
  some <$> clause.replaceM fun s => return if s == claim then some (mkNode dpProp #[condition[3]]) else none

/-- "If n = 0, then Q" in the base case of an induction on `n` is `Q`, where `n` is `0`. -/
def inBaseCase (clause : Syntax) : TacticM Syntax := do
  if let some clause ← aboutThisValue? clause then return clause
  let st ← getGoalTracking
  let steps := st.inductionGoals.filter (·.2.1)
  -- The step of the induction is still to be done, so this is a base case.
  unless (← getGoals).tail.any fun g => steps.any (·.1 == g) do return clause
  let some claim := claimOf? (← getEnv) clause | return clause
  let condition := mainReading claim
  unless condition.isOfKind dpIf do return clause
  let lctx ← withMainContext getLCtx
  for (x, values) in st.inductionObjects do
    if lctx.usesUserName x || (condition[1].find? fun s => s.isIdent && s.getId == x).isNone then continue
    for value in values do
      let .ok value := Parser.runParserCategory (← getEnv) `term value | continue
      let put (s : Syntax) := s.replaceM fun s => return if s.isIdent && s.getId == x then some value else none
      let holds ← withMainContext do
        let some P ← observing? (do elabDistillProp (mkNode dpProp #[← put condition[1]])) | return false
        let some (_, a, b) := P.eq? | return false
        withReducible (isDefEq a b)
      if holds then
        let conclusion := mkNode dpProp #[← put condition[3]]
        -- `n` is `0` here, for everyone who reads the sentence.
        noteValue condition x value
        return ← clause.replaceM fun s => return if s == claim then some conclusion else none
  return clause

/-- "Base case: n = 0." only says which case this is. Nothing in it is called `n`, so this compares the value with the
one that the goal is about. -/
def onlyNamesCase (clause : Syntax) : TacticM Bool := do
  if (← getGoals).isEmpty then return false
  let some claim := claimOf? (← getEnv) clause | return false
  let claim := mainReading claim
  let .formula formula := Claim.of claim | return false
  let `($x:ident = $said) := formula | return false
  withMainContext do
    if (← getLCtx).usesUserName x.getId then return false
    let some (_, values) := (← getGoalTracking).inductionObjects.reverse.find? (·.1 == x.getId) | return false
    let goal ← instantiateMVars (← getMainTarget)
    let mut names := #[]
    for value in values do
      let .ok stx := Parser.runParserCategory (← getEnv) `term value | continue
      let some value ← observing? (Term.withoutErrToSorry <| Tactic.elabTerm stx none) | continue
      -- With several base cases, only one of them is this one.
      if values.size > 1 && !(← kabstract goal value).hasLooseBVars then continue
      let some said ← observing? (Term.withoutErrToSorry <| Tactic.elabTermEnsuringType said (← inferType value)) | continue
      if ← withReducibleAndInstances (isDefEq said value) then
        Term.addTermInfo' x value
        return true
      names := names.push s!"{x.getId} = {← ppExprOneLine value}"
    if names.isEmpty then return false
    throwErrorAt claim "this is the case where {" or ".intercalate names.toList}"

/-- "Both sides are 0" says that they are equal. -/
def finishBothSides (clause : Syntax) : TacticM Unit := do
  if (← getGoals).isEmpty || (clause.find? fun s => s.isIdent && s.getId == leftSide).isNone then return ()
  withMainContext do
    let g ← getMainGoal
    let some (_, a, b) := (← instantiateMVars (← g.getType)).consumeMData.eq? | return ()
    let some d := (← getLCtx).lastDecl | return ()
    let some (p, q) := (← instantiateMVars d.type).and? | return ()
    let (some (_, a', c), some (_, b', c')) := (p.eq?, q.eq?) | return ()
    unless a == a' && b == b' && c == c' do return ()
    g.assign (← mkEqTrans (← mkAppM ``And.left #[d.toExpr]) (← mkEqSymm (← mkAppM ``And.right #[d.toExpr])))
    replaceMainGoal []
    recordGoalClosed g
    recordLeanTactic s!"exact {d.userName}.1.trans {d.userName}.2.symm"

/-- What the last claim is about: `n * n` and `4 * k` in "n * n = 4 * k, which is even". The first is the
subject of a claim that goes on with "and is". -/
private partial def lastSubjects (env : Environment) (clause : Syntax) (isWhich : Bool) : Array Syntax :=
  match readMove? env (clauseOf env clause) with
  | some (.calculate start links) =>
    if links.all (·.claim.isOfKind ``«term_=_») then #[start] ++ (links.back?.map (·.right)).toArray
    else if isWhich then (links.back?.map (·.right)).toArray else #[start]
  | _ => (claimOf? env clause).elim #[] (ofProp <| mainReading ·)
where
  isEquation (p : Syntax) : Bool := p.isOfKind dpTerm && p[0].isOfKind ``«term_=_»
  ofProp (p : Syntax) : Array Syntax := match Claim.of p with
    | .same claim _ | .forEvery _ claim | .thereIs _ _ (some claim) => ofProp claim
    -- In "Q if P, which is even", what is even is right before it, in `P`, and that is not claimed.
    | .implies _ claim => if isWhich && !(p.getArgs.back?.any (·.structEq claim)) then #[] else ofProp claim
    | .and parts =>
      -- "a = b = c" is about `a` and `c`.
      let isChain := parts.all isEquation && p.getArgs.all fun s => !s.isOfKind nullKind || s.getNumArgs == 0
      if isChain then #[parts[0]![0][0], parts.back![0][2]] else parts.back?.elim #[] ofProp
    | .formula formula => match formula with
      | .node _ kind #[a, .atom .., b] => if kind == ``«term_=_» then #[a, b] else if isWhich then #[b] else #[a]
      | _ => #[]
    | .saysOf #[subject] predicate => if (predicate.find? (·.isOfKind dcSlot)).isNone then #[withoutNoun subject] else #[]
    | _ => #[]

/-- The two objects that a clause is about: `a` and `b` in "let a and b be odd", `m` and `n` in "m = 2 * a and
n = 2 * b". -/
partial def pairOf? (env : Environment) (clause : Syntax) : Option (Syntax × Syntax) :=
  match readMove? env (clauseOf env clause) with
  | some (.introduce #[.described names phrase]) =>
    let names := if names.isEmpty then (namesOf (mainPhrase phrase)).map fun x => (mkIdent x).raw else names
    two names
  | some (.introduce #[.fact claim]) => ofProp (mainReading claim)
  | some (.obtain #[a, b] facts _ _) => (ofFacts facts).orElse fun _ => some (a, b)
  | some (.obtain _ #[fact] _ _) => ofProp (mainReading fact)
  | some (.obtain _ facts _ _) => ofFacts facts
  | some (.claim #[claim] ..) => ofProp (mainReading claim)
  | _ => (claimOf? env clause).bind (ofProp <| mainReading ·)
where
  two : Array Syntax → Option (Syntax × Syntax)
    | #[a, b] => some (a, b)
    | _ => none
  left? (p : Syntax) : Option Syntax :=
    let p := if p.isOfKind dpTerm then p[0] else p
    match p with
    | .node _ ``«term_=_» #[a, _, _] => some a
    | _ => none
  ofFacts (facts : Array Syntax) : Option (Syntax × Syntax) := do
    two (← (facts.flatMap extractFactList).mapM left?)
  ofProp (p : Syntax) : Option (Syntax × Syntax) := match Claim.of p with
    | .same claim _ | .thereIs _ _ (some claim) => ofProp claim
    -- "a = b and c = d for all k"
    | .forEvery _ claim => if p.isOfKind dpFor then ofProp claim else none
    | .and parts => do two (← parts.mapM left?)
    | .saysOf subjects _ => two (subjects.map withoutNoun)
    | .kind described => two (namesInRelation described)
    | _ => none

/-- Put the two objects that were mentioned last in "their sum" and "both are even". -/
def resolveTheir (clause : Syntax) : TacticM Syntax := do
  let isTheirs (s : Syntax) := s.isIdent && (s.getId == theirFirst || s.getId == theirSecond)
  let some it := clause.find? isTheirs | return clause
  let some (a, b) := (← getGoalTracking).pair?
    | throwErrorAt it "it is not clear which two objects this is about. Say their names"
  clause.replaceM fun s => return if isTheirs s then some (if s.getId == theirFirst then a else b) else none

/-- Put what "it" stands for in a clause: what its own facts are about, or else the clause before it. -/
def resolveIt (previous? : Option Syntax) (clause : Syntax) : TacticM Syntax := do
  let clause ← resolve
  let subject? := (lastSubjects (← getEnv) clause false)[0]?
  if subject?.isSome || previous?.isNone then modifyGoalTracking fun gt => { gt with subject? }
  return clause
where resolve : TacticM Syntax := do
  let clause ← resolveTheir clause
  if let some pair := pairOf? (← getEnv) clause then modifyGoalTracking fun gt => { gt with pair? := some pair }
  let some it := clause.find? fun s => s.isIdent && s.getId == theIt | return clause
  let env ← getEnv
  let said := match readMove? env (clauseOf env clause) with
    | some (.claim _ facts _ _ _) => facts.back?.map fun fact =>
      lastSubjects.ofProp false (mainReading fact)
    | _ => none
  let isIt (s : Syntax) := s.isIdent && s.getId == theIt
  let subjects := (said.orElse fun _ => previous?.map (lastSubjects env · false)).getD #[]
  -- "So their product is 2 * k. Hence it is even": what the last sentence was about.
  let last? := (← getGoalTracking).subject?
  let before? := if said.isNone && previous?.isNone then last? else none
  let some subject := subjects[0]? <|> before? | throwErrorAt it "it is not clear what 'it' is here. Say its name"
  if let (some x, none) := (before?, subjects[0]?) then
    withMainContext do
      let some x ← observing? (Term.withoutErrToSorry <| Tactic.elabTerm x none) | return
      recordImplicitDetail .detail (say "Here “it” is {x}." [("x", ← (← Formula.of x).phrase)]) "-- it"
  if (subject.find? isIt).isSome then throwErrorAt it "it is not clear what 'it' is here. Say its name"
  -- The word is read, although what it stands for takes its place.
  Elab.pushInfoLeaf (.ofFieldRedeclInfo { stx := it })
  clause.replaceM fun s => return if isIt s then some subject else none

/-- "…, which is even" as a claim of its own about the last subject. The two sides of an equation are the
same number, so it is about the side that the goal is about, if there is one. -/
def claimOfLastSubject (previous clause : Syntax) : TacticM Syntax := do
  let isWhich := hasWord clause[0] ["which"]
  let subjects := lastSubjects (← getEnv) previous isWhich
  let props ← subjects.mapM fun subject =>
    ((clause.find? (·.isOfKind dpProp)).getD clause).replaceM fun s =>
      return if s.isIdent && s.getId == theSubject then some subject else none
  if props.isEmpty then throwErrorAt clause "it is not clear what this is about. Say it as a sentence of its own"
  let mut best := 0
  if !(← getGoals).isEmpty then
    for p in props, i in [0:props.size] do
      let isGoal ← withMainContext do
        return (← observing? do withReducible (isDefEq (← elabDistillProp p) (← getMainTarget))).getD false
      if isGoal then best := i; break
  let args := clause.getArgs
  return mkNode ``dscBareClaim #[mkNullNode, props[best]!, args[args.size - 3]!, args[args.size - 2]!, args.back!, mkNullNode]

/-- The sides of an equation. "a = b is even" and "a = b = c" say an equation, too: `a` and `b` are the sides of the first, and `a` and `c` those of the second. -/
private partial def sidesOf? (e : Expr) : Option (Expr × Expr) := do
  if let some (_, a, b) := e.eq? then return (a, b)
  let (p, q) ← e.and?
  let (first?, second?) := (sidesOf? p.consumeMData, sidesOf? q.consumeMData)
  match first?, second? with
  | some (a, b), some (c, d) => if b == c then some (a, d) else none
  | one?, other? => one? <|> other?

/-- What "both sides" and "the statement" are for the next sentence: they are about the goal, or else about the
last equation. -/
def rememberGoal : TacticM Unit := do
  if (← getGoals).isEmpty then return ()
  let (sides?, goal, options?) ← withMainContext do
    let goal ← instantiateMVars (← getMainTarget)
    let mut equations := #[goal]
    for d in (← getLCtx).decls.toArray.reverse.filterMap id do
      if !d.isImplementationDetail && (← isProp d.type) then equations := equations.push (← instantiateMVars d.type)
    -- "A ⊆ B, and the two sets are equal"
    for g in (← getGoalTracking).generalGoals.reverse do
      if ((← getMCtx).findDecl? g).isSome then equations := equations.push (← instantiateMVars (← g.getType))
    let options? := (equations.drop 1).findSome? fun e => match_expr e.consumeMData with
      | Or p q => some (p, q)
      | _ => none
    return (equations.findSome? (sidesOf? ·.consumeMData), goal, options?)
  modifyGoalTracking fun gt => { gt with sides?, goal? := some goal, options? }

/-- What "the right-hand side" is in the sentence that is read, as a detail of it -/
def showSides (sentence : Syntax) : TacticM Unit := do
  let some (a, b) := (← getGoalTracking).sides? | return
  withMainContext do
    for (words, name, side) in [("left-hand side", leftSide, a), ("right-hand side", rightSide, b)] do
      unless (sentence.find? fun s => s.isIdent && s.getId == name).isSome do continue
      -- "Both sides are 0" is about the two of them.
      if (sentence.find? fun s => s.isIdent && s.getId == leftSide).isSome && (sentence.find? fun s => s.isIdent && s.getId == rightSide).isSome then return
      unless (collectFVars {} side).fvarIds.all (← getLCtx).contains do continue
      -- "Then 4c^n = 2^(n+1) x^n. The right-hand side is divisible by 8.", where an equation is to be shown, too
      let isSaidOf (s : Syntax) := s.isOfKind dpSays && (s[0].find? fun s => s.isIdent && s.getId == name).isSome
      if let some place := sentence.find? isSaidOf then
        let isEquation (e : Expr) := e.consumeMData.eq?.isSome
        if let some last := (← getGoalTracking).lastClaim?.bind (← getLCtx).find? then
          if isEquation (← instantiateMVars (← getMainTarget)) && (sidesOf? (← instantiateMVars last.type).consumeMData).any (· != (a, b)) then
            throwErrorAt place "it is not clear whether this is about the equation that is to be shown or about the last one. Write the formula"
      recordImplicitDetail .detail (say ("Here the " ++ words ++ " is {x}.") [("x", ← (← Formula.of side).phrase)]) "-- the side that is meant"

end Distill.English
