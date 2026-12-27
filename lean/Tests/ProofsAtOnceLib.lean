import Distill.Course

/-! A proof that is not done before the rest of its file has been read. See `Tests.ProofsAtOnce`. -/

namespace Distill.Tests.ProofsAtOnce

open Lean Elab

initialize restIsRead : IO.Ref Bool ← IO.mkRef false

/-- Finish the goal once `restIsRead` is set, which is done further down in the file. -/
elab "after_the_rest" : tactic => do
  for _ in [0:600] do
    if ← restIsRead.get then
      Tactic.evalTactic (← `(tactic| exact fun _ h => h))
      return
    IO.sleep 100
  throwError "for a minute nothing below this proof has been read, so something waits for it"

elab "the_rest_is_read" : tactic => do
  restIsRead.set true
  Tactic.evalTactic (← `(tactic| trivial))

end Distill.Tests.ProofsAtOnce
