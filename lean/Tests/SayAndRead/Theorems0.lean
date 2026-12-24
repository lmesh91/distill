import Tests.SayAndReadLib

namespace Distill.Tests.SayAndRead

open Lean Elab Command

def theorems0 : Fin theoremParts := 0

set_option maxHeartbeats 0 in
run_cmd liftTermElabM (checkTheorems theorems0)

end Distill.Tests.SayAndRead
