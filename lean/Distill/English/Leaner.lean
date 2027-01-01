import Distill.English.Methods
import Distill.English.Script
import Distill.English.Recall

/-!
# Lean without what it does not need

A search finds tactics that work, and tries them with everything that could help. A reader of the Lean takes each part of it for a reason, so what did nothing goes away
again: lemmas that a `simp` did not use, places that it did not need to look at, and a second `simp` where one can do both. Whatever is left has to close the same goal.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

private structure LeanText where
  text : String
  deriving TypeName

/-- A piece of the text, and what comes in its place -/
private abbrev Edit := String.Pos.Raw × String.Pos.Raw × String

private def apply (text : String) (edits : Array Edit) : String := Id.run do
  let mut out := ""
  let mut last : String.Pos.Raw := 0
  for (start, stop, new) in edits.qsort (·.1 < ·.1) do
    if start < last then continue
    out := out ++ String.Pos.Raw.extract text last start ++ new
    last := stop
  return out ++ String.Pos.Raw.extract text last text.rawEndPos

private def simpsIn (stx : Syntax) : Array Syntax := Id.run do
  let mut found := #[]
  for s in stx.topDown do
    if [``Lean.Parser.Tactic.simp, ``Lean.Parser.Tactic.dsimp].contains s.getKind then found := found.push s
  return found

/-- Which lemmas each `simp` has used, by its place. -/
private partial def masksIn : InfoTree → Array (String.Pos.Raw × Array Bool)
  | .context _ t => masksIn t
  | .hole _ => #[]
  | .node info children =>
    let here := match info with
      | .ofCustomInfo { stx, value } => match value.get? UnusedSimpArgsInfo, stx.getPos? with
        | some { mask }, some pos => #[(pos, mask)]
        | _, _ => #[]
      | _ => #[]
    here ++ children.toArray.flatMap masksIn

/-- One that runs several times needs what any of these runs has used. -/
private def usedIn (trees : PersistentArray InfoTree) : Std.HashMap String.Pos.Raw (Array Bool) :=
  (trees.toArray.flatMap masksIn).foldl (init := {}) fun used (pos, mask) =>
    used.insert pos <| match used[pos]? with
      | some before => before.zipWith (· || ·) mask
      | none => mask

private def withoutUnusedLemmas (stx : Syntax) (used : Std.HashMap String.Pos.Raw (Array Bool)) : Array Edit := Id.run do
  let mut edits := #[]
  for simp in simpsIn stx do
    let some mask := simp.getPos?.bind (used[·]?) | continue
    let lemmas := getSimpParams ⟨simp⟩
    unless lemmas.size == mask.size && mask.contains true do continue
    let kept := (lemmas.zip mask).filterMap fun (l, isUsed) => if isUsed then some (l.reprint.getD "").trimAscii.toString else none
    let some start := lemmas[0]?.bind (·.getPos?) | continue
    let some stop := lemmas.back?.bind (·.getTailPos?) | continue
    if kept.size < lemmas.size then edits := edits.push (start, stop, ", ".intercalate kept.toList)
  return edits

/-- `at h ⊢` for `at *`, with the facts that the proof `pf` uses and that one of the lemmas can change. -/
private def withPlaces (g : MVarId) (stx : Syntax) (pf : Expr) : MetaM (Array Edit) := g.withContext do
  let mut edits := #[]
  let lctx ← getLCtx
  let used := (collectFVars {} pf).fvarSet
  let facts ← lctx.decls.toArray.filterMap id |>.filterM fun d => return !d.isImplementationDetail && used.contains d.fvarId && (← isProp d.type)
  for simp in simpsIn stx do
    let some place := simp.find? (·.isOfKind ``Lean.Parser.Tactic.locationWildcard) | continue
    let some range := place.getRange? | continue
    let words ← (getSimpParams ⟨simp⟩).filterMapM fun l => do
      let some id := l.find? (·.isIdent) | return none
      try some <$> resolveGlobalConstNoOverload id catch _ => return none
    let isAbout (e : Expr) : MetaM Bool := return (← instantiateMVars e).getUsedConstants.any words.contains
    let changed ← facts.filterM fun d => isAbout d.type
    if changed.any fun d => d.userName.hasMacroScopes || (lctx.findFromUserName? d.userName).any (·.fvarId != d.fvarId) then continue
    let places := changed.map (toString ·.userName) ++ (if ← isAbout (← g.getType) then #["⊢"] else #[])
    unless places.isEmpty do edits := edits.push (range.start, range.stop, " ".intercalate places.toList)
  return edits

/-- `simp only [a, b]` for `simp only [a]` and then `simp only [b]` at the same places -/
private def withOneSimp (text : String) : String := Id.run do
  let mut out : Array String := #[]
  for line in text.splitOn "\n" do
    let parts (l : String) : Option (String × String × String) := do
      let [head, rest] := l.splitOn "simp only [" | none
      let [lemmas, place] := rest.splitOn "]" | none
      guard ((place.isEmpty || place.startsWith " at ") && !place.contains '<' && !place.contains ';')
      return (head, lemmas, place)
    if let (some (a, x, p), some (b, y, q)) := (out.back?.bind parts, parts line) then
      if p == q && a.trimAscii.toString == b.trimAscii.toString && a.length ≥ b.length then
        out := out.pop.push s!"{a}simp only [{x}, {y}]{p}"
        continue
    out := out.push line
  return "\n".intercalate out.toList

/-- The tactics `text`, which prove `claim`, without what they do not need. -/
def leaner (claim : Expr) (text : String) : TacticM String := do
  if (text.splitOn "simp").length < 2 then return text
  let goals ← getGoals
  let g ← mkFreshExprSyntheticOpaqueMVar claim
  let found? ← tryCatchRuntimeEx (recalling s!"leaner {text}" #[] refusals g.mvarId! (search g.mvarId!)) fun _ => return none
  setGoals goals
  return (found?.map (·.text)).getD text
where
  read? (text : String) : CoreM (Option Syntax) := return (Parser.runParserCategory (← getEnv) `tactic (asOneTactic text)).toOption
  /-- Whether `text` closes `g`, and what Lean says about its `simp`s -/
  run? (g : MVarId) (stx : Syntax) : TacticM (Option (PersistentArray InfoTree)) := do
    let saved ← saveState
    let (messages, info) := (← Core.getMessageLog, ← getInfoState)
    let act : TacticM (Option (PersistentArray InfoTree)) := do
      setGoals [← withoutAuxDecls g]
      setInfoState { enabled := true }
      Term.withoutErrToSorry <| withoutRecover <| evalTactic stx
      let trees := (← getInfoTrees)
      return if (← getGoals).isEmpty then some trees else none
    let trees? ← tryCatchRuntimeEx (withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := 8000 * 1000 }) <|
      withOptions (linter.unusedSimpArgs.set · true) act) fun _ => return none
    if trees?.isNone then restoreState saved
    setInfoState info
    Core.setMessageLog messages
    return trees?
  search (g : MVarId) : TacticM (Option LeanText) := do
    let some stx ← read? text | return none
    let start ← saveState
    let some trees ← run? g stx | return none
    let pf ← instantiateMVars (.mvar g)
    -- The parser has seen the text as one tactic.
    let whole := asOneTactic text
    let back (whole : String) : String := "\n".intercalate (((whole.drop 1).dropEnd 1).toString.splitOn "\n" |>.map fun l => if l.startsWith " " then (l.drop 1).toString else l)
    let lemmas := withoutUnusedLemmas stx (usedIn trees)
    start.restore
    let places ← withPlaces g stx pf
    let less := back (apply whole lemmas)
    let least := back (apply whole (lemmas ++ places))
    for shorter in [withOneSimp least, least, less] do
      if shorter == text then break
      let some stx ← read? shorter | continue
      if (← run? g stx).isSome then return some { text := shorter }
      start.restore
    -- What was there stays, and next time nobody has to look again.
    discard <| run? g stx
    return some { text }

end Distill.English
