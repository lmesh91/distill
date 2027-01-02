import Lean.Meta.Basic

/-!
# A limit for how long a search may take

Every limit in Distill is set here, so that a search finds the same wherever it runs.
-/

namespace Distill

open Lean

/-- `act` with its own time, counted as in `set_option maxHeartbeats`. It throws if that is not enough.

Lean checks the lemmas that a tactic makes on another thread, unless `Elab.async` is off, as it is on a sentence that is half typed. Then that work counted as part of
the search, and a search that had found a proof could run out of time. So here they are always checked on another thread.

What `isLater` is asked for when the file has been checked, and then it does not matter that somebody has stopped that check. -/
def withTimeLimit [Monad m] [MonadControlT CoreM m] [MonadWithReaderOf Core.Context m] [MonadWithOptions m] (heartbeats : Nat) (act : m α) (isLater := false) : m α :=
  withOptions (Elab.async.set · true) <| withCurrHeartbeats <| withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := heartbeats * 1000, cancelTk? := if isLater then none else ctx.cancelTk? }) act

end Distill
