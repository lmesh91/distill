import Tests.SayAndReadLib

namespace Distill.Tests.SayAndRead

open Lean Elab Command

def random1 : Fin randomParts := 1

set_option maxHeartbeats 0 in
run_cmd liftTermElabM (checkRandom random1)

end Distill.Tests.SayAndRead
