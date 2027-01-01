import Distill.Core.Phrase
import Distill.Core.Around
import Distill.Core.Leaner
import Distill.Core.Situation

/-!
# The Lean that is shown for an English step does that step

Each kind of step writes its Lean while it is carried out, and there are many kinds. Whether Lean reads that text as the same step is not left to
them: all of it goes through here. The text is run where the step began, and has to leave what the step left, with the same names, since the
steps after it use them. If it does not, the proof that was found is written out in full. If Lean does not read that either, there is no Lean for
the step, and Code view says so.

A text that somebody reads also has nothing in it that it can do without (`Distill.Core.Leaner`).
-/

namespace Distill.Informalize

open Lean Meta Elab Distill.Core

/-- What a step leaves in one goal, for the steps after it: they know things by their names. -/
private structure Left where
  known : Std.HashMap Name Expr := {}
  toShow : Expr
  /-- As Lean prints them. Two ways to the same instance look alike. -/
  texts : Std.HashMap Name String := {}
  text : String

private def leftIn (g : MVarId) : MetaM Left := g.withContext do
  let decls := (← getLCtx).decls.toList.filterMap id |>.filter (!·.isImplementationDetail)
  -- Which variable it was in one run of Lean means nothing in another.
  let byName (e : Expr) : MetaM Expr := return (← instantiateMVars e).replace fun
    | .fvar x => (decls.find? (·.fvarId == x)).map fun d => .const d.userName.eraseMacroScopes []
    | .mdata _ e => some e
    | _ => none
  -- `a ≠ b` and `¬a = b` are said in the same words.
  let asSaid (e : Expr) : Expr := e.replace fun e => if e.isAppOfArity ``Ne 3 then some (mkNot (mkAppN (.const ``Eq e.getAppFn.constLevels!) e.getAppArgs)) else none
  let byName (e : Expr) : MetaM Expr := asSaid <$> byName e
  let print (e : Expr) : MetaM String := return (← withOptions (·.setBool `pp.numericTypes true) (ppExpr (asSaid (← instantiateMVars e)))).pretty 100000
  let mut (known, texts) := ({}, {})
  for d in decls do
    -- A later one hides an earlier one with its name.
    unless d.userName.hasMacroScopes do
      -- "Let m = 6": what `m` is matters as well.
      let isObject := !(← isProp d.type)
      let whole := if let some v := (if isObject then d.value? else none) then .letE `v d.type v (.bvar 0) false else d.type
      known := known.insert d.userName (← byName whole)
      texts := texts.insert d.userName (← print whole)
  return { known, texts, toShow := ← byName (← g.getType), text := ← print (← g.getType) }

/-- The names that a later step does not find, or `none` if something else is left. There can be more than is needed, such as a fact that was taken
apart. -/
private def Left.missing? (now needed : Left) : Option (Array Name) := do
  guard (now.toShow.eqv needed.toShow || now.text == needed.text)
  let isSame (x : Name) (type : Expr) := (now.known[x]?.any (·.eqv type)) || (now.texts[x]?.isSome && now.texts[x]? == needed.texts[x]?)
  let other := needed.known.toList.filter fun (x, type) => !isSame x type
  -- With another meaning, the name would be found, and it would be something else.
  guard <| other.all fun (x, _) => !now.known.contains x
  return (other.map (·.1)).toArray

/-- What `text` leaves of these goals, and shorter texts that may do the same. `none` if Lean does not read it, or if it fails. -/
private def leftBy? (goals : List MVarId) (text : String) : MetaM (Option (List Left × List String)) := do
  let indented := "\n".intercalate ((text.splitOn "\n").map ("  " ++ ·))
  let whole := s!"by\n{indented}\n"
  let .ok stx := Parser.runParserCategory (← getEnv) `term whole | return none
  let some first := goals.head? | return none
  -- Lean adds definitions of its own for a proof, and nothing of this stays.
  setEnv (← getEnv).unlockAsync
  try
    -- This is Lean, and what is only said on paper means nothing in it.
    let (left, trees) ← noticingUnused <| around ({ · with isOnPaper := false }) <| Term.TermElabM.run' <| Term.withoutErrToSorry <| Tactic.run first do
      Tactic.setGoals goals
      Tactic.withoutRecover (Tactic.evalTactic stx[1])
      Tactic.pruneSolvedGoals
    if (← Core.getMessageLog).hasErrors || (← instantiateMVars (.mvar first)).hasSorry then return none
    let shorter := (← shorterThan whole stx trees).map fun other => "\n".intercalate ((other.trimAsciiEnd.toString.splitOn "\n").drop 1 |>.map fun l => (l.drop 2).toString)
    return some (← left.mapM leftIn, shorter)
  catch _ => return none

/-- The proof that the step found, with everything in it: `exact …`, or `have h : … := …` for a claim. -/
private def writtenOut? (goal : MVarId) : MetaM (Option String) := goal.withContext do
  let print (e : Expr) (explicit : Bool) : MetaM String := do
    let options (o : Options) := o.setBool `pp.explicit explicit |>.setBool `pp.proofs true |>.setBool `pp.fieldNotation.generalized false |>.setBool `pp.numericTypes true
    return " ".intercalate (((← withOptions options (ppExpr e)).pretty 1000).splitOn "\n" |>.map (·.trimAscii.toString))
  let e := (← instantiateMVars (.mvar goal)).consumeMData
  match e with
  | .app (.lam h t _ _) pf | .letE h t pf _ _ =>
    if pf.hasExprMVar || !(← isProp t) || h.hasMacroScopes then return none
    return some s!"have {h} : {← print t true} := {← print pf true}"
  | _ => if e.hasExprMVar || !(← isProp (← goal.getType)) then return none else return some s!"exact {← print e true}"

private def missingIn (now needed : List Left) : Option (Array Name) := do
  let missing ← (now.zip needed).mapM fun (a, b) => a.missing? b
  return missing.foldl (· ++ ·) #[]

/-- The Lean for a step -/
structure ShownLean where
  text : String
  /-- Facts that this text uses up, and that are still known in English. If a later step names one of them, it needs the other text. -/
  usedUp : Array Name := #[]
  keepingAll? : Option String := none
  /-- It is the proof that the step found, and nothing that the step has written. -/
  isWrittenOut : Bool := false
  deriving Inhabited

/-- `rcases h with …` uses up `h`, and `rcases id h with …` does not. -/
private def keepingAll (text : String) : String :=
  "\n".intercalate <| (text.splitOn "\n").map fun line => match line.splitOn "rcases " with
    | [start, rest] => if start.trimAscii.isEmpty && !rest.startsWith "(" then s!"{start}rcases id {rest}" else line
    | _ => line

/-- The same goals with the same facts, before a step and after it, below the same definitions. Everything that `leftBy?` and `leftIn` look at is in it. -/
private structure Asked where
  text : String
  options : String
  before : Array Situation
  after : Array Situation

private def Asked.hash (a : Asked) : UInt64 :=
  (a.before ++ a.after).foldl (init := mixHash (Hashable.hash a.text) (Hashable.hash a.options)) fun h s => mixHash h s.hash

private def Asked.same (a b : Asked) : Bool :=
  let all (xs ys : Array Situation) := xs.size == ys.size && (xs.zip ys).all fun (x, y) => x.same y
  a.text == b.text && a.options == b.options && all a.before b.before && all a.after b.after

/-- `none` if it cannot be asked twice. -/
private def asked? (ctx : ContextInfo) (before after : MetavarContext) (goalsBefore goalsAfter : List MVarId) (text : String) : IO (Option Asked) := do
  if distill.above.get ctx.options == 0 then return none
  let all (mctx : MetavarContext) (goals : List MVarId) : IO (Option (Array Situation)) := do
    let found ← ({ ctx with mctx }).runMetaM {} <| goals.toArray.mapM Situation.of?
    return if found.all (·.isSome) then some (found.filterMap (·.map (·.1))) else none
  let some before ← all before goalsBefore | return none
  let some after ← all after goalsAfter | return none
  -- What is said about the place of a sentence is for reading its formulas, and this is Lean.
  return some { text, options := s!"{distill.around.set ctx.options false} {ctx.currNamespace} {ctx.openDecls}", before, after }

/-- What came out for a step. Below an edit, Lean checks all steps again, and most of them do the same as before. The second map is from longer ago, and what
nobody asks for goes away with it. -/
private initialize known : IO.Ref (Std.HashMap UInt64 (Asked × ShownLean) × Std.HashMap UInt64 (Asked × ShownLean)) ← IO.mkRef ({}, {})

private def remember (asked : Asked) (shown : ShownLean) : IO Unit := known.modify fun (new, old) =>
  let (new, old) := if new.size ≥ 1000 then ({}, new) else (new, old)
  (new.insert asked.hash (asked, shown), old)

/-- See `shownLean?`. -/
private def shownLeanNow? (ctx : ContextInfo) (before after : MetavarContext) (goalsBefore goalsAfter : List MVarId) (text : String) (isRead : Bool) :
    IO (Option ShownLean) := do
  if goalsBefore.isEmpty || text.trimAscii.isEmpty then return some { text }
  let left ← ({ ctx with mctx := after }).runMetaM {} <| goalsAfter.mapM leftIn
  let run? (text : String) : IO (Option (Array Name × List String)) := do
    try ({ ctx with mctx := before }).runMetaM {} <| withinLimit none (heartbeats := 400000) do
      let some (now, shorter) ← leftBy? goalsBefore text | return none
      unless now.length == left.length do return none
      return (missingIn now left).map (·, shorter)
    catch _ => return none
  let missing? (text : String) : IO (Option (Array Name)) := return (← run? text).map (·.1)
  let found? ← run? text
  let mut text := text
  if let (some (missing, shorter), true) := (found?, isRead) then
    for other in shorter do
      if (← missing? other) == some missing then
        text := other
        break
  match found?.map (·.1) with
  | some #[] => return some { text }
  | some usedUp =>
    let other := keepingAll text
    if (← missing? other) == some #[] then return some { text, usedUp, keepingAll? := some other }
  | none => pure ()
  let some goal := goalsBefore.head? | return none
  let some written ← (try ({ ctx with mctx := after }).runMetaM {} (writtenOut? goal) catch _ => pure none) | return none
  return if (← missing? written) == some #[] then some { text := written, isWrittenOut := true } else none

/-- `text` if it does what the step from `before` to `after` did, and otherwise something that does. With `unconfirmed?`, nobody waits for Lean: if the answer is
not known, it is `text`, and `unconfirmed?` becomes true. If nobody reads it, it is not made shorter. -/
def shownLean? (ctx : ContextInfo) (before after : MetavarContext) (goalsBefore goalsAfter : List MVarId) (text : String) (unconfirmed? : Option (IO.Ref Bool) := none) (isRead := true) :
    IO (Option ShownLean) := do
  let look : IO (Option ShownLean) := do
    let some unconfirmed := unconfirmed? | shownLeanNow? ctx before after goalsBefore goalsAfter text isRead
    unconfirmed.set true
    return some { text }
  let some asked ← asked? ctx before after goalsBefore goalsAfter text | look
  let (new, old) ← known.get
  let key := asked.hash
  if let some (asked', shown) := new[key]? <|> old[key]? then if asked'.same asked then
    -- What is asked for again stays.
    unless new.contains key do remember asked shown
    return some shown
  let shown? ← look
  if unconfirmed?.isSome then return shown?
  -- A proof that is written out in full is not in the question.
  if let some shown := shown? then if isRead && !shown.isWrittenOut then remember asked shown
  return shown?

end Distill.Informalize
