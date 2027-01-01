import Distill.Core.TimeLimit
import Lean.Elab.Tactic.Basic

/-!
# Trying a tactic where nothing of it stays

An explanation can ask whether something follows, and runs a tactic to find out. A tactic such as `omega` or `grind` adds lemmas of its own. In the editor, Lean checks
proofs beside each other, and what belongs to one of them cannot add a declaration with another name. So a tactic that works in the command line fails there, and
without an error that anybody sees. Whoever asks goes through `provesHere`, which allows it, since nothing of it stays.
-/

namespace Distill.Core

open Lean Meta Elab

/-- Whether `tactic` shows `claim` from what is known here. It has failed if it takes too long. -/
def provesHere (claim : Expr) (tactic : TSyntax `tactic) (heartbeats : Nat := 20000) : MetaM Bool := withoutModifyingState <| withoutModifyingEnv do
  let act : MetaM Bool := do
    let goal ← mkFreshExprSyntheticOpaqueMVar claim
    let left ← Term.TermElabM.run' <| Term.withoutErrToSorry <| Tactic.run goal.mvarId! (Tactic.evalTactic tactic)
    return left.isEmpty
  tryCatchRuntimeEx (withTimeLimit heartbeats act) fun _ => return false

end Distill.Core
