import Distill.Core.Phrase

/-!
# The Lean that is shown for an English step does that step

Each kind of step writes its Lean while it is carried out, and there are many kinds. Whether Lean reads that text as the same step is not left to
them: all of it goes through here. The text is run where the step began, and has to leave what the step left, with the same names, since the
steps after it use them. If it does not, the proof that was found is written out in full. If Lean does not read that either, there is no Lean for
the step, and Code view says so.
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

/-- What `text` leaves of these goals. `none` if Lean does not read it, or if it fails. -/
private def leftBy? (goals : List MVarId) (text : String) : MetaM (Option (List Left)) := do
  let indented := "\n".intercalate ((text.splitOn "\n").map ("  " ++ ·))
  let .ok stx := Parser.runParserCategory (← getEnv) `term s!"by\n{indented}\n" | return none
  let some first := goals.head? | return none
  -- Lean adds definitions of its own for a proof, and nothing of this stays.
  setEnv (← getEnv).unlockAsync
  try
    -- This is Lean, and what is only said on paper means nothing in it.
    let left ← withOptions (·.setBool `distill.onPaper false) <| Term.TermElabM.run' <| Term.withoutErrToSorry <| Tactic.run first do
      Tactic.setGoals goals
      Tactic.withoutRecover (Tactic.evalTactic stx[1])
      Tactic.pruneSolvedGoals
    if (← Core.getMessageLog).hasErrors || (← instantiateMVars (.mvar first)).hasSorry then return none
    some <$> left.mapM leftIn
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
  deriving Inhabited

/-- `rcases h with …` uses up `h`, and `rcases id h with …` does not. -/
private def keepingAll (text : String) : String :=
  "\n".intercalate <| (text.splitOn "\n").map fun line => match line.splitOn "rcases " with
    | [start, rest] => if start.trimAscii.isEmpty && !rest.startsWith "(" then s!"{start}rcases id {rest}" else line
    | _ => line

private unsafe def sameObjectUnsafe {α : Type} (a b : α) : BaseIO Bool := return ptrEq a b

/-- `true` only if `a` and `b` are the same object in memory. -/
@[implemented_by sameObjectUnsafe]
private opaque sameObject {α : Type} (a b : α) : BaseIO Bool

/-- What came out for a step. While somebody types at the end of a proof, Lean keeps what it knows of the steps above, and then the step from `before`
to `after` is the same object as last time. -/
private structure Known where
  before : MetavarContext
  after : MetavarContext
  goals : List MVarId
  shown? : Option ShownLean

/-- By the text of the step. The second map is from longer ago, and what nobody asks for goes away with it. -/
private initialize known : IO.Ref (Std.HashMap String (List Known) × Std.HashMap String (List Known)) ← IO.mkRef ({}, {})

private def remember (text : String) (entry : Known) : IO Unit := known.modify fun (new, old) =>
  let (new, old) := if new.size ≥ 400 then ({}, new) else (new, old)
  (new.insert text (entry :: (new.getD text []).take 7), old)

/-- See `shownLean?`. -/
private def shownLeanNow? (ctx : ContextInfo) (before after : MetavarContext) (goalsBefore goalsAfter : List MVarId) (text : String) : IO (Option ShownLean) := do
  if goalsBefore.isEmpty || text.trimAscii.isEmpty then return some { text }
  let left ← ({ ctx with mctx := after }).runMetaM {} <| goalsAfter.mapM leftIn
  let missing? (text : String) : IO (Option (Array Name)) := do
    try ({ ctx with mctx := before }).runMetaM {} <| withinLimit none (heartbeats := 400000) do
      let some now ← leftBy? goalsBefore text | return none
      unless now.length == left.length do return none
      return missingIn now left
    catch _ => return none
  match ← missing? text with
  | some #[] => return some { text }
  | some usedUp =>
    let other := keepingAll text
    if (← missing? other) == some #[] then return some { text, usedUp, keepingAll? := some other }
  | none => pure ()
  let some goal := goalsBefore.head? | return none
  let some written ← (try ({ ctx with mctx := after }).runMetaM {} (writtenOut? goal) catch _ => pure none) | return none
  return if (← missing? written) == some #[] then some { text := written } else none

/-- `text` if it does what the step from `before` to `after` did, and otherwise something that does. -/
def shownLean? (ctx : ContextInfo) (before after : MetavarContext) (goalsBefore goalsAfter : List MVarId) (text : String) : IO (Option ShownLean) := do
  let (new, old) ← known.get
  for entry in new.getD text [] ++ old.getD text [] do
    if (← sameObject entry.before before) && (← sameObject entry.after after) && entry.goals == goalsBefore then
      -- What is asked for again stays.
      unless new.contains text do remember text entry
      return entry.shown?
  let shown? ← shownLeanNow? ctx before after goalsBefore goalsAfter text
  remember text { before, after, goals := goalsBefore, shown? }
  return shown?

end Distill.Informalize
