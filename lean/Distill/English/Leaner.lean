import Distill.Core.Leaner
import Distill.Core.TimeLimit
import Distill.English.Methods
import Distill.English.Script
import Distill.English.Recall

/-!
# The Lean of a claim without what it does not need

See `Distill.Core.Leaner`. The Lean of a whole step is made shorter where it is shown (`Distill.Informalize.shownLean?`), and this is for a claim in a detail.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

private structure LeanText where
  text : String
  deriving TypeName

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
    let messages ← Core.getMessageLog
    let act : TacticM (Option (PersistentArray InfoTree)) := do
      setGoals [← withoutAuxDecls g]
      let ((), trees) ← noticingUnused <| Term.withoutErrToSorry <| withoutRecover <| evalTactic stx
      return if (← getGoals).isEmpty then some trees else none
    let trees? ← tryCatchRuntimeEx (withTimeLimit 8000 act) fun _ => return none
    if trees?.isNone then restoreState saved
    Core.setMessageLog messages
    return trees?
  search (g : MVarId) : TacticM (Option LeanText) := do
    let some stx ← read? text | return none
    let start ← saveState
    let some trees ← run? g stx | return none
    -- The parser has seen the text as one tactic.
    let back (whole : String) : String := "\n".intercalate (((whole.drop 1).dropEnd 1).toString.splitOn "\n" |>.map fun l => if l.startsWith " " then (l.drop 1).toString else l)
    let candidates := (← shorterThan (asOneTactic text) stx trees).map back
    start.restore
    for shorter in candidates do
      let some stx ← read? shorter | continue
      if (← run? g stx).isSome then return some { text := shorter }
      start.restore
    -- What was there stays, and next time nobody has to look again.
    discard <| run? g stx
    return some { text }

end Distill.English
