import DistillMathlib.Names.Calculus
import DistillMathlib.Names.Functions
import DistillMathlib.Names.Groups
import DistillMathlib.Names.NumberTheory
import DistillMathlib.Names.Orders
import DistillMathlib.Names.Sequences
import DistillMathlib.Names.Sets
import DistillMathlib.Names.Topology

/-!
# Adjectives and verbs of undergraduate mathematics

`DistillMathlib/Names` says what definitions are called. This says how they are used in a sentence:
"n is even", "f is continuous on [0, 1]", "A and B are disjoint". See `Distill.Core.Concepts`.
-/

namespace DistillMathlib

/-! ## Numbers -/

distill adjective Even "even"
distill adjective Odd "odd"
distill adjective Nat.Prime "prime"
distill adjective Prime "prime"
distill adjective Irrational "irrational"
distill adjective Squarefree "squarefree"
distill noun IsSquare "perfect square"

/-! ## Sets and functions -/

distill adjective Set.Nonempty "nonempty"
distill adjective Set.Finite "finite"
distill adjective Set.Infinite "infinite"
distill adjective Set.Countable "countable"
distill phrase Disjoint "{1} and {2} are disjoint"
distill adjective Function.Bijective "bijective"

/-! ## Orders -/

distill adjective Monotone "monotone"
distill adjective Antitone "antitone"
distill adjective StrictMono "strictly increasing"
distill adjective StrictAnti "strictly decreasing"
distill adjective BddAbove "bounded above"
distill adjective BddBelow "bounded below"

/-! ## Topology and analysis -/

distill adjective IsOpen "open"
distill adjective IsClosed "closed"
distill adjective IsCompact "compact"
distill adjective IsConnected "connected"
distill adjective Dense "dense"
distill adjective Continuous "continuous"
distill adjective ContinuousAt "continuous at {2}"
distill adjective ContinuousOn "continuous on {2}"
distill adjective Differentiable "differentiable over {1}"
distill noun CauchySeq "Cauchy sequence"
distill adjective "summable" [AddCommMonoid α] [TopologicalSpace α] (f : β → α) := Summable f

/-! ## Algebra -/

distill adjective Subgroup.Normal "normal"
distill noun IsUnit "unit"
distill adjective IsNilpotent "nilpotent"

end DistillMathlib
