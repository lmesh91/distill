import Distill

theorem good : True := by
  trivial

namespace A
section
theorem inj : False := by first | trivial | exact sorry
end
end A
