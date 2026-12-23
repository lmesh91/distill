import DistillMathlib

open Distill.English

/-! ## Written in English -/

distill theorem intersection is a subset
  Let A and B be sets.
  Then A ∩ B ⊆ A.
proof
  Let x ∈ A ∩ B.
  Since x ∈ A ∩ B, x ∈ A by the definition of intersection.

distill theorem intersection commutes
  Let A and B be sets.
  Then A ∩ B = B ∩ A.
proof
  We show both inclusions.
  Let x ∈ A ∩ B.
  Since x ∈ A ∩ B, x ∈ B ∩ A by the definition of intersection.
  Let x ∈ B ∩ A.
  Since x ∈ B ∩ A, x ∈ A ∩ B by the definition of intersection.

/-! ## Read from Lean -/

/-- info: distill theorem inter subset
  Let A and B be sets.
  Then A ∩ B ⊆ A.
proof
  Let x ∈ A ∩ B.
  Since x ∈ A ∩ B, x ∈ A by the definition of intersection. -/
#guard_msgs (info, drop warning) in
explain in
theorem inter_subset {α : Type*} (A B : Set α) : A ∩ B ⊆ A := by
  intro x hx
  exact hx.1

/-- info: distill theorem subset of both
  Let A, B, and C be sets.
  Suppose that A ⊆ B and A ⊆ C.
  Then A ⊆ B ∩ C.
proof
  Let x ∈ A.
  We show that x ∈ B ∩ C.
    Because A ⊆ B and x ∈ A, we have that x ∈ B by the definition of subset.
    Similarly, because A ⊆ C and x ∈ A, we have that x ∈ C by the definition of subset.
    Since x ∈ B and x ∈ C, x ∈ B ∩ C by the definition of intersection. -/
#guard_msgs (info, drop warning) in
explain in
theorem subset_of_both {α : Type*} {A B C : Set α} (h : A ⊆ B) (k : A ⊆ C) : A ⊆ B ∩ C :=
  fun _ hx => ⟨h hx, k hx⟩

/-- info: distill theorem union subset of both
  Let A, B, and C be sets.
  Suppose that A ⊆ C and B ⊆ C.
  Then A ∪ B ⊆ C.
proof
  Let x ∈ A ∪ B.
  Since x ∈ A or x ∈ B, we consider two cases.
  Case x ∈ A holds.
    Since A ⊆ C and x ∈ A, x ∈ C by the definition of subset.
  Case x ∈ B holds.
    Since B ⊆ C and x ∈ B, x ∈ C by the definition of subset. -/
#guard_msgs (info, drop warning) in
explain in
theorem union_subset_of_both {α : Type*} {A B C : Set α} (h : A ⊆ C) (k : B ⊆ C) : A ∪ B ⊆ C := by
  intro x hx
  rcases hx with hx | hx
  · exact h hx
  · exact k hx

/-- info: distill theorem compl reverses subset
  Let A and B be sets.
  Suppose that A ⊆ B.
  Then Bᶜ ⊆ Aᶜ.
proof
  Let x ∈ Bᶜ.
  Suppose that x ∈ A.
  We show that False.
    Because A ⊆ B and x ∈ A, we have that x ∈ B by the definition of subset.
    Since x ∈ Bᶜ and x ∈ B, False. -/
#guard_msgs (info, drop warning) in
explain in
theorem compl_reverses_subset {α : Type*} {A B : Set α} (h : A ⊆ B) : Bᶜ ⊆ Aᶜ := by
  intro x hx hA
  exact hx (h hA)

/-- info: distill theorem union subset comm
  Let A and B be sets.
  Then A ∪ B ⊆ B ∪ A.
proof
  Therefore, A ∪ B ⊆ B ∪ A by commutativity of union and reflexivity of the order. -/
#guard_msgs (info, drop warning) in
explain in
theorem union_subset_comm {α : Type*} (A B : Set α) : A ∪ B ⊆ B ∪ A := by
  rw [Set.union_comm]

/-- info: distill theorem comp inj
  Let g be a function from β to γ.
  Let f be a function from α to β.
  Suppose that g is injective and f is injective.
  Then g ∘ f is injective.
proof
  Let x.
  Let y.
  Suppose that (g ∘ f) x = (g ∘ f) y.
  We show that x = y.
    Because g is injective and (g ∘ f) x = (g ∘ f) y, we have that f x = f y by the definition of injective.
    Since f is injective and f x = f y, x = y by the definition of injective. -/
#guard_msgs (info, drop warning) in
explain in
theorem comp_inj {α β γ : Type*} {g : β → γ} {f : α → β} (hg : Function.Injective g)
    (hf : Function.Injective f) : Function.Injective (g ∘ f) := by
  intro x y h
  exact hf (hg h)

/-- info: distill theorem comp surj
  Let g be a function from β to γ.
  Let f be a function from α to β.
  Suppose that g is surjective and f is surjective.
  Then g ∘ f is surjective.
proof
  Let z.
  This step is proved in Lean (by obtain); no English explanation is available. Goal before: there exists a such that (g ∘ f) a = z. Goal after: ∃ a, (g ∘ f) a = z.
  This step is proved in Lean (by obtain); no English explanation is available. Goal before: there exists a such that (g ∘ f) a = z. Goal after: ∃ a, (g ∘ f) a = z.
  We show that there exists a such that (g ∘ f) a = z.
    Because g y = z and f x = y, we have that (g ∘ f) x = z by simplification.
    Since (g ∘ f) x = z, there exists a such that (g ∘ f) a = z. -/
#guard_msgs (info, drop warning) in
explain (partial) in
theorem comp_surj {α β γ : Type*} {g : β → γ} {f : α → β} (hg : Function.Surjective g)
    (hf : Function.Surjective f) : Function.Surjective (g ∘ f) := by
  intro z
  obtain ⟨y, hy⟩ := hg z
  obtain ⟨x, hx⟩ := hf y
  exact ⟨x, by simp [hx, hy]⟩

/-- info: distill theorem image preserves subset
  Let f be a function from α to β.
  Let A and B be sets.
  Suppose that A ⊆ B.
  Then f '' A ⊆ f '' B.
proof
  This step is proved in Lean (by rintro); no English explanation is available. Goal before: f '' A ⊆ f '' B. Goal after: f x ∈ f '' B.
  We show that f x ∈ f '' B.
    We show that x ∈ B and f x = f x.
      Because A ⊆ B and x ∈ A, we have that x ∈ B by the definition of subset.
      We have that f x = f x.
      Therefore, x ∈ B and f x = f x.
    Since x ∈ B and f x = f x, f x ∈ f '' B by the definition of image. -/
#guard_msgs (info, drop warning) in
explain (partial) in
theorem image_preserves_subset {α β : Type*} {f : α → β} {A B : Set α} (h : A ⊆ B) : f '' A ⊆ f '' B := by
  rintro y ⟨x, hx, rfl⟩
  exact ⟨x, h hx, rfl⟩

/-! Lean's `ext` says first what is to be shown for every object. Not read back yet: in Distill's
English, extensionality for sets means both inclusions. -/

/-- info: distill theorem ext sets
  Let s and t be sets.
  Suppose that for every x, x ∈ s if and only if x ∈ t.
  Then s = t.
proof
  By extensionality, it suffices to show that for every y, y ∈ s if and only if y ∈ t.
  Let y.
  Since for every x, x ∈ s if and only if x ∈ t, y ∈ s if and only if y ∈ t. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem ext_sets {α} (s t : Set α) (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by
  ext y
  exact h y

/-! An argument that is a proof of several steps is explained step by step. -/

/-- info: distill theorem every and self
  Let p and q be predicates on ℕ.
  Suppose that for every n, p n if and only if q n.
  Then (∀ n, p n ↔ q n) ∧ ∀ n, p n ↔ q n.
proof
  We show that (∀ n, p n ↔ q n) ∧ ∀ n, p n ↔ q n.
    We show that for every n, p n if and only if q n.
      Let n.
      We show both directions.
      First, we show that if p n then q n.
        Suppose that p n.
        We show that q n.
          Because for every y, p y if and only if q y, we have that p n if and only if q n.
          Since p n and p n ↔ q n, q n.
      Next, we show that if q n then p n.
        Suppose that q n.
        We show that p n.
          Because for every y, p y if and only if q y, we have that p n if and only if q n.
          Since q n and p n ↔ q n, p n.
    Since for every n, p n if and only if q n, (∀ n, p n ↔ q n) ∧ ∀ n, p n ↔ q n. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem every_and_self {p q : ℕ → Prop} (h : ∀ n, p n ↔ q n) :
    (∀ n, p n ↔ q n) ∧ ∀ n, (p n ↔ q n) :=
  ⟨h, fun n => ⟨fun a => (h n).1 a, fun a => (h n).2 a⟩⟩
