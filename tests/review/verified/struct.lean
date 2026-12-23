import Distill

theorem good : True := by
  trivial

structure P where
  x : Nat
  h : x = x
  deriving Repr, DecidableEq
inductive T | a | b (n : Nat)
def f : Nat → Nat | 0 => 0 | n + 1 => f n
partial def g (n : Nat) : Nat := g (n + 1)
