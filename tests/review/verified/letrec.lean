import Distill

theorem good : True := by
  trivial

theorem e (n : Nat) : n = n := aux n
where aux : ∀ n : Nat, n = n := fun _ => rfl
