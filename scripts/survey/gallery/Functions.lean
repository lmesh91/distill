import Distill
open Distill Distill.Set Distill.English

/-! Functions and relations. -/

namespace Gallery

@[distill_adjective "bijective"]
def Bijective (f : α → β) : Prop := Function.Injective f ∧ Function.Surjective f

@[distill_adjective "increasing"]
def Increasing (f : Nat → Nat) : Prop := ∀ a b, a < b → f a < f b

@[distill_adjective "symmetric"]
def Symmetric (R : α → α → Prop) : Prop := ∀ a b, R a b → R b a

@[distill_adjective "transitive"]
def Transitive (R : α → α → Prop) : Prop := ∀ a b c, R a b → R b c → R a c

@[distill_adjective "reflexive"]
def Reflexive (R : α → α → Prop) : Prop := ∀ a, R a a

structure Equivalence' (R : α → α → Prop) : Prop where
  refl : Reflexive R
  symm : Symmetric R
  trans : Transitive R

def swap (p : α × β) : β × α := (p.2, p.1)

theorem injective_comp {f : α → β} {g : β → γ} (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (g ∘ f) := by
  intro a b h
  exact hf (hg h)

theorem surjective_comp {f : α → β} {g : β → γ} (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Surjective (g ∘ f) := by
  intro c
  obtain ⟨b, hb⟩ := hg c
  obtain ⟨a, ha⟩ := hf b
  exact ⟨a, by simp [ha, hb]⟩

theorem injective_of_comp {f : α → β} {g : β → γ} (h : Function.Injective (g ∘ f)) : Function.Injective f := by
  intro a b hab
  apply h
  show g (f a) = g (f b)
  rw [hab]

theorem injective_iff (f : Nat → Int) (h : Function.Injective f) : ∀ a b, f a = f b ↔ a = b := by
  intro a b
  exact ⟨fun e => h e, fun e => by rw [e]⟩

theorem double_injective : Function.Injective (fun n : Nat => 2 * n) := by
  intro a b h
  have h' : 2 * a = 2 * b := h
  omega

theorem bijective_comp {f : α → β} {g : β → γ} (hf : Bijective f) (hg : Bijective g) : Bijective (g ∘ f) := by
  constructor
  · exact injective_comp hf.1 hg.1
  · exact surjective_comp hf.2 hg.2

theorem increasing_injective {f : Nat → Nat} (h : Increasing f) : Function.Injective f := by
  intro a b hab
  rcases Nat.lt_trichotomy a b with hlt | heq | hgt
  · have := h a b hlt
    omega
  · exact heq
  · have := h b a hgt
    omega

theorem swap_swap (p : α × β) : swap (swap p) = p := by
  rfl

theorem comp_id (f : α → β) : f ∘ id = f := by
  funext x
  rfl

theorem same_remainder : Equivalence' (fun a b : Nat => a % 3 = b % 3) := by
  constructor
  · intro a
    rfl
  · intro a b h
    exact h.symm
  · intro a b c h k
    rw [h, k]

theorem symm_trans {R : α → α → Prop} (hs : Symmetric R) (ht : Transitive R) (a b : α) (h : R a b) : R a a := by
  have h' : R b a := hs a b h
  exact ht a b a h h'

distill theorem left inverses
  Let f be a function from α to β.
  Let g be a function from β to α.
  Suppose that for every x, g (f x) = x.
  Then f is injective.
proof
  Let a and b be elements of α and suppose that f a = f b.
  We have that g (f a) = a.
  We have that g (f b) = b.
  Therefore, a = b by automation.

end Gallery
