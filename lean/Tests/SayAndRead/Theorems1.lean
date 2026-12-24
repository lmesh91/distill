import Tests.SayAndReadLib

namespace Distill.Tests.SayAndRead

open Lean Elab Command

def theorems1 : Fin theoremParts := 1

set_option maxHeartbeats 0 in
run_cmd liftTermElabM (checkTheorems theorems1)

end Distill.Tests.SayAndRead
