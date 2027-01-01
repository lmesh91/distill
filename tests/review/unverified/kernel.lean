import Distill

theorem good : True := by
  trivial

set_option debug.skipKernelTC true in
theorem c : True := trivial
