import Distill.Course

namespace Distill.Tests.Remembered

/-- How often Lean has carried out the step `counted`. -/
initialize counter : IO.Ref Nat ← IO.mkRef 0

elab "counted" : tactic => counter.modify (· + 1)

end Distill.Tests.Remembered
