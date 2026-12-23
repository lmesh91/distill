import DistillMathlib

/-! # One proof from each of several areas -/

open Distill.English

/-- info: distill theorem ub mono
  Let α be a partially ordered set.
  Let A and B be sets.
  Let b be an element of α.
  Suppose that A ⊆ B and b ∈ upperBounds B.
  Then b ∈ upperBounds A.
proof
  Let x ∈ A.
  We show that x ≤ b.
    Because A ⊆ B and x ∈ A, we have that x ∈ B by the definition of subset.
    Since b ∈ upperBounds B and x ∈ B, x ≤ b by the definition of upper bound. -/
#guard_msgs (info, drop warning) in
explain in
theorem ub_mono {α : Type*} [PartialOrder α] {A B : Set α} {b : α} (h : A ⊆ B)
    (hb : b ∈ upperBounds B) : b ∈ upperBounds A := by
  intro x hx
  exact hb (h hx)

/-- info: distill theorem ker mul
  Let G and H be groups.
  Let f be a homomorphism from G to H.
  Let x and y be elements of G.
  Suppose that x ∈ f.ker and y ∈ f.ker.
  Then x * y ∈ f.ker.
proof
  By MulMemClass.mul_mem, since x ∈ f.ker and y ∈ f.ker, x * y ∈ f.ker. -/
#guard_msgs (info, drop warning) in
-- The lines after "Let G be a group" forget the structure: see REQUESTS.md.
explain (one_way) in
theorem ker_mul {G H : Type*} [Group G] [Group H] (f : G →* H) {x y : G} (hx : x ∈ f.ker)
    (hy : y ∈ f.ker) : x * y ∈ f.ker := by
  exact mul_mem hx hy

-- What a theorem says is not found among the facts yet: see REQUESTS.md.
/-- info: distill theorem center comm
  Let G be a group.
  Let z and g be elements of G.
  Suppose that z ∈ Subgroup.center G.
  Then g * z = z * g.
proof
  Since z ∈ Subgroup.center G ↔ ∀ (g : G), g * z = z * g and z ∈ Subgroup.center G, g * z = z * g. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem center_comm {G : Type*} [Group G] {z g : G} (hz : z ∈ Subgroup.center G) : g * z = z * g := by
  exact Subgroup.mem_center_iff.mp hz g

/-- info: distill theorem lim sum
  Let a and b be functions from ℕ to ℝ.
  Let L and M be real numbers.
  Suppose that Filter.Tendsto a Filter.atTop (nhds L) and Filter.Tendsto b Filter.atTop (nhds M).
  Then Filter.Tendsto (fun n => a n + b n) Filter.atTop (nhds (L + M)).
proof
  Since Filter.Tendsto a Filter.atTop (nhds L) and Filter.Tendsto b Filter.atTop (nhds M), Filter.Tendsto (fun n => a n + b n) Filter.atTop (nhds (L + M)) by sum rule for limits. -/
#guard_msgs (info, drop warning) in
explain in
theorem lim_sum {a b : ℕ → ℝ} {L M : ℝ} (h : Filter.Tendsto a Filter.atTop (nhds L))
    (k : Filter.Tendsto b Filter.atTop (nhds M)) :
    Filter.Tendsto (fun n => a n + b n) Filter.atTop (nhds (L + M)) := by
  exact h.add k

/-- info: distill theorem deriv cont
  Let f be a function from ℝ to ℝ.
  Let x be a real number.
  Suppose that DifferentiableAt ℝ f x.
  Then f is continuous at x.
proof
  By DifferentiableAt.continuousAt, since DifferentiableAt ℝ f x, f is continuous at x. -/
#guard_msgs (info, drop warning) in
explain in
theorem deriv_cont {f : ℝ → ℝ} {x : ℝ} (h : DifferentiableAt ℝ f x) : ContinuousAt f x := by
  exact h.continuousAt
