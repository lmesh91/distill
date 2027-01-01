import Lean.Elab.Tactic.Simp

/-!
# Lean without what it does not need

A search finds tactics that work, and tries them with everything that could help. A reader of the Lean takes each part of it for a reason, so what did nothing goes away
again: lemmas that a `simp` did not use, places that it did not need to look at, and a second `simp` where one can do both. Whatever is left has to do the same, so
whoever asks for a shorter text runs it.
-/

namespace Distill.Core

open Lean Meta Elab Tactic

/-- Run `act` so that `shorterThan` can learn from the trees that it leaves. -/
def noticingUnused [Monad m] [MonadInfoTree m] [MonadFinally m] [MonadWithOptions m] (act : m α) : m (α × PersistentArray InfoTree) := do
  let before ← getInfoState
  try
    setInfoState { enabled := true }
    let a ← withOptions (linter.unusedSimpArgs.set · true) act
    return (a, ← getInfoTrees)
  finally setInfoState before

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

/-- The goals of each tactic with a place in the text -/
private partial def goalsIn : InfoTree → Array (String.Pos.Raw × List MVarId)
  | .context _ t => goalsIn t
  | .hole _ => #[]
  | .node info children =>
    let here := match info with
      | .ofTacticInfo { stx, goalsBefore, .. } => stx.getPos?.elim #[] fun pos => #[(pos, goalsBefore)]
      | _ => #[]
    here ++ children.toArray.flatMap goalsIn

/-- `at h ⊢` for `at *`, with the facts that the proof of each goal uses there and that one of the lemmas can change -/
private def withPlaces (stx : Syntax) (trees : PersistentArray InfoTree) : MetaM (Array Edit) := do
  let mut edits := #[]
  let goals := trees.toArray.flatMap goalsIn
  for simp in simpsIn stx do
    let some place := simp.find? (·.isOfKind ``Lean.Parser.Tactic.locationWildcard) | continue
    let some range := place.getRange? | continue
    let words ← (getSimpParams ⟨simp⟩).filterMapM fun l => do
      let some id := l.find? (·.isIdent) | return none
      try some <$> resolveGlobalConstNoOverload id catch _ => return none
    let isAbout (e : Expr) : MetaM Bool := return (← instantiateMVars e).getUsedConstants.any words.contains
    let mut names : Array String := #[]
    let mut isInGoal := false
    let mut isNamed := true
    for g in goals.filter (some ·.1 == simp.getPos?) |>.flatMap (·.2.toArray) |>.toList.eraseDups do
      let (changed, hides, toShow) ← g.withContext do
        let lctx ← getLCtx
        let used := (collectFVars {} (← instantiateMVars (.mvar g))).fvarSet
        let changed ← lctx.decls.toArray.filterMap id |>.filterM fun d => return !d.isImplementationDetail && used.contains d.fvarId && (← isProp d.type) && (← isAbout d.type)
        let hides := changed.any fun d => d.userName.hasMacroScopes || (lctx.findFromUserName? d.userName).any (·.fvarId != d.fvarId)
        return (changed.map (toString ·.userName), hides, ← isAbout (← g.getType))
      names := changed.foldl (init := names) fun names x => if names.contains x then names else names.push x
      (isNamed, isInGoal) := (isNamed && !hides, isInGoal || toShow)
    let places := names ++ (if isInGoal then #["⊢"] else #[])
    if isNamed && !places.isEmpty then edits := edits.push (range.start, range.stop, " ".intercalate places.toList)
  return edits

/-- `simp only [a, b]` for `simp only [a]` and then `simp only [b]` at the same places -/
private def withOneSimp (text : String) : String := Id.run do
  let mut out : Array String := #[]
  -- `(simp only [a]` begins like ` simp only [b]` below it: see `asOneTactic`.
  let isOpen := text.startsWith "("
  let text := if isOpen then " " ++ (text.drop 1).toString else text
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
  let text := "\n".intercalate out.toList
  return if isOpen then "(" ++ (text.drop 1).toString else text

/-- Shorter texts that may do the same as `text`, the best first. `stx` is `text` as Lean has read it, and `trees` is what `noticingUnused` gave for it. -/
def shorterThan (text : String) (stx : Syntax) (trees : PersistentArray InfoTree) : MetaM (List String) := do
  let lemmas := withoutUnusedLemmas stx (usedIn trees)
  let least := apply text (lemmas ++ (← withPlaces stx trees))
  return [withOneSimp least, least, apply text lemmas].eraseDups.takeWhile (· != text)

end Distill.Core
