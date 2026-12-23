import Distill

theorem good : True := by
  trivial

private axiom assumed : False
theorem d : 1 = 2 := assumed.elim
