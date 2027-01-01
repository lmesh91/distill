import Distill

theorem first (P : Prop) : P → P := by
  intro h
  exact h

-- separate section

theorem second : True := by
  trivial
