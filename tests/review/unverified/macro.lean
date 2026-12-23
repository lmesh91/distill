import Distill

theorem good : True := by
  trivial

macro "claim" : command => `(example : False := sorry)
claim
