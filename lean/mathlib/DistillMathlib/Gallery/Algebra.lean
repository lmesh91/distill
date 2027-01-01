import DistillMathlib

/-! # Algebra: groups, rings and vector spaces -/

namespace Gallery

open Function

/-! ## Groups -/

section
variable {G H : Type*} [Group G] [Group H]

theorem identity_unique {e : G} (h : ∀ g : G, e * g = g) : e = 1 := by
  have h₁ := h 1
  rwa [mul_one] at h₁

theorem cancel_left {a b c : G} (h : a * b = a * c) : b = c := by
  calc b = a⁻¹ * (a * b) := by group
    _ = a⁻¹ * (a * c) := by rw [h]
    _ = c := by group

theorem inverse_of_product (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  calc a * b * (b⁻¹ * a⁻¹) = a * (b * b⁻¹) * a⁻¹ := by group
    _ = 1 := by group

theorem hom_one (f : G →* H) : f 1 = 1 := by
  have h : f 1 * f 1 = f 1 * 1 := by
    rw [← map_mul, mul_one, mul_one]
  exact mul_left_cancel h

theorem hom_inv (f : G →* H) (g : G) : f g⁻¹ = (f g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, inv_mul_cancel, map_one]

theorem injective_iff_ker (f : G →* H) (hf : Injective f) : f.ker = ⊥ := by
  ext g
  constructor
  · intro hg
    rw [MonoidHom.mem_ker] at hg
    have h : f g = f 1 := by rw [hg, map_one]
    exact hf h
  · intro hg
    rw [Subgroup.mem_bot] at hg
    rw [hg]
    exact one_mem _

theorem ker_normal (f : G →* H) {k : G} (hk : k ∈ f.ker) (g : G) : g * k * g⁻¹ ∈ f.ker := by
  rw [MonoidHom.mem_ker] at *
  calc f (g * k * g⁻¹) = f g * f k * (f g)⁻¹ := by rw [map_mul, map_mul, map_inv]
    _ = f g * (f g)⁻¹ := by rw [hk, mul_one]
    _ = 1 := mul_inv_cancel _

theorem abelian_iff_square (h : ∀ a b : G, (a * b) ^ 2 = a ^ 2 * b ^ 2) (a b : G) : a * b = b * a := by
  have h₁ := h a b
  rw [pow_two, pow_two, pow_two] at h₁
  have h₂ : a * (b * a) * b = a * (a * b) * b := by
    calc a * (b * a) * b = a * b * (a * b) := by group
      _ = a * a * (b * b) := h₁
      _ = a * (a * b) * b := by group
  have h₃ : a * (b * a) = a * (a * b) := mul_right_cancel h₂
  exact (mul_left_cancel h₃).symm

theorem center_closed {x y : G} (hx : ∀ g, g * x = x * g) (hy : ∀ g, g * y = y * g) (g : G) :
    g * (x * y) = x * y * g := by
  calc g * (x * y) = g * x * y := (mul_assoc _ _ _).symm
    _ = x * g * y := by rw [hx]
    _ = x * (g * y) := mul_assoc _ _ _
    _ = x * (y * g) := by rw [hy]
    _ = x * y * g := (mul_assoc _ _ _).symm

theorem subgroup_by_one_test {S : Set G} (hne : S.Nonempty) (h : ∀ x ∈ S, ∀ y ∈ S, x * y⁻¹ ∈ S) :
    1 ∈ S ∧ ∀ x ∈ S, x⁻¹ ∈ S := by
  obtain ⟨a, ha⟩ := hne
  have h₁ : (1 : G) ∈ S := by
    have := h a ha a ha
    rwa [mul_inv_cancel] at this
  refine ⟨h₁, ?_⟩
  intro x hx
  have := h 1 h₁ x hx
  rwa [one_mul] at this

theorem order_divides [Finite G] (g : G) : orderOf g ∣ Nat.card G := by
  exact orderOf_dvd_natCard g

theorem coset_eq (K : Subgroup G) {a b : G} (h : a⁻¹ * b ∈ K) {x : G} (hx : b⁻¹ * x ∈ K) : a⁻¹ * x ∈ K := by
  have : a⁻¹ * x = (a⁻¹ * b) * (b⁻¹ * x) := by group
  rw [this]
  exact K.mul_mem h hx

theorem hom_comp_injective {K : Type*} [Group K] (f : G →* H) (g : H →* K) (hf : Injective f) (hg : Injective g) :
    Injective (g.comp f) := by
  intro x y h
  exact hf (hg h)

end

/-! ## Rings -/

section
variable {R : Type*} [CommRing R]

theorem mul_zero' (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← mul_add, add_zero, add_zero]
  exact add_left_cancel h

theorem neg_times_neg (a b : R) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem square_difference (a b : R) : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by
  ring

theorem ideal_with_one (I : Ideal R) (h : 1 ∈ I) (r : R) : r ∈ I := by
  have := I.mul_mem_left r h
  rwa [mul_one] at this

theorem ideal_inter (I J : Ideal R) {x r : R} (hx : x ∈ I ∧ x ∈ J) : r * x ∈ I ∧ r * x ∈ J := by
  exact ⟨I.mul_mem_left r hx.1, J.mul_mem_left r hx.2⟩

theorem nilpotent_mul {a : R} (h : IsNilpotent a) (b : R) : IsNilpotent (a * b) := by
  obtain ⟨n, hn⟩ := h
  use n
  rw [mul_pow, hn, zero_mul]

theorem cancel_in_domain [IsDomain R] {a b c : R} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h₁ : a * (b - c) = 0 := by rw [mul_sub, h, sub_self]
  rcases mul_eq_zero.mp h₁ with h₂ | h₂
  · exact absurd h₂ ha
  · exact sub_eq_zero.mp h₂

theorem unit_mul {a b : R} (ha : IsUnit a) (hb : IsUnit b) : IsUnit (a * b) := by
  exact ha.mul hb

end

/-! ## Linear algebra -/

section
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem linear_zero (f : V →ₗ[K] W) : f 0 = 0 := by
  exact map_zero f

theorem kernel_closed (f : V →ₗ[K] W) {x y : V} (hx : f x = 0) (hy : f y = 0) (a : K) : f (a • x + y) = 0 := by
  rw [map_add, map_smul, hx, hy, smul_zero, add_zero]

theorem injective_of_kernel (f : V →ₗ[K] W) (h : ∀ x, f x = 0 → x = 0) : Injective f := by
  intro x y hxy
  have h₁ : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have h₂ : x - y = 0 := h _ h₁
  exact sub_eq_zero.mp h₂

theorem subspace_inter (U U' : Submodule K V) {x y : V} (hx : x ∈ U ⊓ U') (hy : y ∈ U ⊓ U') : x + y ∈ U ⊓ U' := by
  constructor
  · exact U.add_mem hx.1 hy.1
  · exact U'.add_mem hx.2 hy.2

theorem eigenvectors_scale (f : V →ₗ[K] V) {x : V} {a : K} (h : f x = a • x) (c : K) : f (c • x) = a • (c • x) := by
  calc f (c • x) = c • f x := map_smul f c x
    _ = c • (a • x) := by rw [h]
    _ = a • (c • x) := smul_comm c a x

theorem scalar_zero {a : K} {x : V} (h : a • x = 0) (ha : a ≠ 0) : x = 0 := by
  calc x = a⁻¹ • (a • x) := (inv_smul_smul₀ ha x).symm
    _ = 0 := by rw [h, smul_zero]

end

end Gallery
