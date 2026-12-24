import Tests.SayAndReadLib

namespace Distill.Tests.SayAndRead

-- What the grammar of English can read is only there where it is open.
open Lean Elab Command Distill Distill.Core Distill.English

def theorems1 : Fin theoremParts := 1

set_option maxHeartbeats 0 in
run_cmd liftTermElabM (checkTheorems theorems1)

end Distill.Tests.SayAndRead
