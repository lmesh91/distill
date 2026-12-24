import Tests.SayAndReadLib

namespace Distill.Tests.SayAndRead

-- What the grammar of English can read is only there where it is open.
open Lean Elab Command Distill Distill.Core Distill.English

def random1 : Fin randomParts := 1

set_option maxHeartbeats 0 in
run_cmd liftTermElabM (checkRandom random1)

end Distill.Tests.SayAndRead
