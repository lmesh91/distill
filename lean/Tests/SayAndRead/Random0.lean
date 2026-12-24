import Tests.SayAndReadLib

namespace Distill.Tests.SayAndRead

open Lean Elab Command

def random0 : Fin randomParts := 0

set_option maxHeartbeats 0 in
run_cmd liftTermElabM (checkRandom random0)

end Distill.Tests.SayAndRead
