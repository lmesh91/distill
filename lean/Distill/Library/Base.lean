import Distill.Core.Methods

/-!
# Names for the mathematics that comes with Lean

Nothing here is defined by Distill, so it can be used with any other library.
-/

namespace Distill.Library

/-! ## Methods

Their names have to be honest: "by arithmetic" says how a fact is proved, and "clearly" would not.
`Distill.Core.Methods` explains the options. -/

proof_method "arithmetic"
  for (_ : Nat) = _, (_ : Nat) ≠ _, (_ : Nat) < _, (_ : Nat) ≤ _, (_ : Nat) ∣ _,
    ¬ (_ : Nat) < _, ¬ (_ : Nat) ≤ _, ¬ (_ : Nat) ∣ _,
    (_ : Int) = _, (_ : Int) ≠ _, (_ : Int) < _, (_ : Int) ≤ _, (_ : Int) ∣ _,
    ¬ (_ : Int) < _, ¬ (_ : Int) ≤ _, ¬ (_ : Int) ∣ _
  := omega

/-- Both sides are the same once definitions are unfolded. -/
proof_method (cite_only) (unfolds)
  (explains := rfl Eq.refl Iff.rfl Iff.refl HEq.rfl HEq.refl Lean.Parser.Tactic.dsimp
    Lean.Parser.Tactic.unfold)
  "definition" := rfl

/-- Lean evaluates a procedure that decides the statement, such as comparing two numbers. -/
proof_method (cite_only) (priority := 900) (explains := of_decide_eq_true) "computation" := decide | rfl

proof_method (cite_only) "associativity and commutativity" := ac_rfl

proof_method (cite_only) (explains := of_eq_true) "simplification" :=
  simp | simp [facts] | simpa using facts | simp at facts | simp_all

/-- Lean's general search. It combines cases, equalities and arithmetic, so it has no better name. -/
proof_method (cite_only) (priority := 100) "automation" := grind

end Distill.Library

tactic_internals Lean.Omega Lean.Grind Int.Linear Nat.Linear
