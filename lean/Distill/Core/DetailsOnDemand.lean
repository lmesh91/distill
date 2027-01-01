import Distill.Core.Document
import Std.Sync.Mutex

/-!
# What is only found when somebody asks for it

Checking a proof says whether it is right. What a step leaves to the reader is for somebody who opens that step, and finding it takes as long as proving the
step: each sentence of it is read by Lean like one of the author's. So a check only keeps what it takes to find this (`DetailsOnDemand`), and it is found when it is
asked for, once.

| What                                     | What needs it                                                                        | When            |
| ---------------------------------------- | ------------------------------------------------------------------------------------ | --------------- |
| Whether a claim follows, and from what   | The verdict, and the warnings about reasons                                          | In the check    |
| The Lean of a step                       | Code view and the verdict: a step that cannot be said in Lean counts as not verified | In the check    |
| The same Lean without what it can spare  | Code view                                                                            | In `shownLean?` |
| A detail, if `distill.stepSize` is large | The reader who opens the step                                                        | `expandStep`    |
| A detail otherwise                       | The warning that the step is too large, which says what it could say instead         | In the check    |
-/

open Lean

namespace Distill.Core

/-- The details of a step, which nobody has asked for yet -/
structure DetailsOnDemand where
  private mk ::
  /-- The first who asks waits for it, and everybody after that has it at once. -/
  find : IO (Array InteractiveStep)
  deriving TypeName

/-- What `find` finds, for as long as Lean keeps the step. -/
def DetailsOnDemand.of (find : IO (Array InteractiveStep)) : BaseIO DetailsOnDemand := do
  let found ← Std.Mutex.new (none : Option (Array InteractiveStep))
  return ⟨found.atomically do
    if let some steps ← get then return steps
    let steps ← find
    set (some steps)
    return steps⟩

/-- Whose details a translation has -/
inductive Details where
  | ofAll
  /-- A step with details says only that it has some. A step with others under it has all of them, since the reader is shown those at once. -/
  | onDemand
  /-- As with `onDemand`, and the details of the steps at this place in the text -/
  | ofStepAt (span : RpcSpan)
  /-- Nobody reads the steps. -/
  | ofNone

def Details.areOf (details : Details) (span : RpcSpan) (hasStepsInside : Bool) : Bool := match details with
  | .ofAll => true
  | .onDemand => hasStepsInside
  | .ofStepAt s => hasStepsInside || s == span
  | .ofNone => false

end Distill.Core
