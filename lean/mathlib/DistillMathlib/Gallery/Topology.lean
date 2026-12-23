import DistillMathlib

/-! # Topology: open and closed sets, continuity, compactness, connectedness and metric spaces -/

namespace Gallery

open Set Function Topology

section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ## Open and closed sets -/

theorem open_union {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) : IsOpen (A ∪ B) := by
  exact hA.union hB

theorem open_diff {A B : Set X} (hA : IsOpen A) (hB : IsClosed B) : IsOpen (A \ B) := by
  rw [diff_eq]
  exact hA.inter hB.isOpen_compl

theorem open_of_neighborhoods {A : Set X} (h : ∀ x ∈ A, ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ A) : IsOpen A := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨U, hU, hxU, hUA⟩ := h x hx
  exact Filter.mem_of_superset (hU.mem_nhds hxU) hUA

theorem closure_union' (A B : Set X) : closure A ∪ closure B ⊆ closure (A ∪ B) := by
  apply union_subset
  · exact closure_mono subset_union_left
  · exact closure_mono subset_union_right

theorem interior_inter' (A B : Set X) : interior (A ∩ B) ⊆ interior A ∩ interior B := by
  intro x hx
  constructor
  · exact interior_mono inter_subset_left hx
  · exact interior_mono inter_subset_right hx

theorem closed_iff_closure (A : Set X) : IsClosed A ↔ closure A = A := by
  constructor
  · intro h
    exact h.closure_eq
  · intro h
    rw [← h]
    exact isClosed_closure

/-! ## Continuity -/

theorem closed_preimage {f : X → Y} (hf : Continuous f) {C : Set Y} (hC : IsClosed C) : IsClosed (f ⁻¹' C) := by
  rw [← isOpen_compl_iff, ← preimage_compl]
  exact hC.isOpen_compl.preimage hf

theorem continuous_closure {f : X → Y} (hf : Continuous f) (A : Set X) : f '' closure A ⊆ closure (f '' A) := by
  rw [image_subset_iff]
  apply closure_minimal
  · intro x hx
    exact subset_closure ⟨x, hx, rfl⟩
  · exact isClosed_closure.preimage hf

theorem equal_on_dense [T2Space Y] {f g : X → Y} (hf : Continuous f) (hg : Continuous g) {A : Set X} (hA : Dense A)
    (h : ∀ x ∈ A, f x = g x) : f = g := by
  exact hf.ext_on hA hg h

/-! ## Compact and connected sets -/

theorem compact_image {f : X → Y} (hf : Continuous f) {A : Set X} (hA : IsCompact A) : IsCompact (f '' A) := by
  exact hA.image hf

theorem compact_closed [T2Space X] {A B : Set X} (hA : IsCompact A) (hB : IsCompact B) : IsCompact (A ∩ B) := by
  exact hA.inter_right hB.isClosed

theorem maximum_attained {f : X → ℝ} (hf : Continuous f) {A : Set X} (hA : IsCompact A) (hne : A.Nonempty) :
    ∃ x ∈ A, ∀ y ∈ A, f y ≤ f x := by
  exact hA.exists_isMaxOn hne hf.continuousOn

theorem connected_image {f : X → Y} (hf : Continuous f) {A : Set X} (hA : IsConnected A) : IsConnected (f '' A) := by
  exact hA.image f hf.continuousOn

end

/-! ## Metric spaces -/

section
variable {X : Type*} [MetricSpace X]

theorem ball_open {x y : X} {r : ℝ} (hy : dist y x < r) : ∃ s > 0, Metric.ball y s ⊆ Metric.ball x r := by
  refine ⟨r - dist y x, by linarith, ?_⟩
  intro z hz
  rw [Metric.mem_ball] at *
  calc dist z x ≤ dist z y + dist y x := dist_triangle _ _ _
    _ < r := by linarith

theorem disjoint_balls {x y : X} (h : x ≠ y) : ∃ r > 0, Metric.ball x r ∩ Metric.ball y r = ∅ := by
  have hd : 0 < dist x y := dist_pos.mpr h
  refine ⟨dist x y / 2, by linarith, ?_⟩
  by_contra hne
  obtain ⟨z, hx, hy⟩ := nonempty_iff_ne_empty.mpr hne
  rw [Metric.mem_ball] at hx hy
  have h₁ : dist x y ≤ dist x z + dist z y := dist_triangle _ _ _
  rw [dist_comm x z] at h₁
  linarith

theorem limit_unique_metric {a : ℕ → X} {x y : X} (hx : ∀ ε > 0, ∃ N, ∀ n ≥ N, dist (a n) x < ε)
    (hy : ∀ ε > 0, ∃ N, ∀ n ≥ N, dist (a n) y < ε) : x = y := by
  by_contra h
  have hd : 0 < dist x y / 2 := by
    have := dist_pos.mpr h
    linarith
  obtain ⟨N₁, h₁⟩ := hx _ hd
  obtain ⟨N₂, h₂⟩ := hy _ hd
  have h₃ := h₁ (max N₁ N₂) (le_max_left _ _)
  have h₄ := h₂ (max N₁ N₂) (le_max_right _ _)
  have h₅ := dist_triangle_left x y (a (max N₁ N₂))
  linarith

theorem isometry_injective {Y : Type*} [MetricSpace Y] {f : X → Y} (h : ∀ x y, dist (f x) (f y) = dist x y) :
    Injective f := by
  intro x y hxy
  have : dist x y = 0 := by rw [← h, hxy, dist_self]
  exact dist_eq_zero.mp this

end

end Gallery
