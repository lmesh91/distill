-- Definitions for Sets in Distill
-- Based on Lean's Mathlib library, with some simplifications
import Distill.Library.Base

namespace Distill

/-- A set `A` is a collection of elements of some universal type `α`.
Membership is defined by a predicate that takes an element of type `α` and
returns a proposition indicating whether the element belongs to the set, i.e.
a proposition that `x ∈ A`.
-/
@[distill_name set]
structure Set (α : Type u) where
  mem : α → Prop

distill noun Set "set of {1}"
/-- A set whose elements are all from this type. -/
distill noun "subset of {α}" (α : Type u) := Set α
-- In a formula, the type of sets is the power set.
distill latex (Set α) "\\mathcal{P}(#α)"

/-! The type of sets, in "a function from ℕ to 𝒫(α)". -/
distill latex Set "\\mathcal{P}(#1)"

-- Set builder notation, {x | p x}
-- Only where `Distill` is open: other libraries have a notation of their own that looks the same.
scoped syntax "{" ident " | " term "}" : term
scoped syntax "{" ident " : " term " | " term "}" : term

macro_rules
  | `({ $x:ident | $p }) => `(Set.mk fun $x:ident => $p)
  | `({ $x:ident : $t | $p }) => `(Set.mk fun ($x:ident : $t) => $p)

/-- `{x ∈ A | p}` is `{x | x ∈ A ∧ p}`, and `{n ∈ ℤ | p}` is about all integers. -/
scoped syntax (name := setFrom) "{" ident " ∈ " term " | " term "}" : term

open Lean Elab Term in
@[term_elab setFrom] def elabSetFrom : TermElab := fun stx type? => do
  let `({ $x:ident ∈ $A | $p }) := stx | throwUnsupportedSyntax
  let isType ← withoutModifyingState do
    let A ← elabTerm A none
    return (← Meta.whnf (← Meta.inferType A)).isSort
  if isType then elabTerm (← `(Set.mk fun ($x:ident : $A) => $p)) type?
  else elabTerm (← `(Set.mk fun $x:ident => $x ∈ $A ∧ $p)) type?

/-- `{n ∈ ℤ | 4 | n}`: the second bar says "divides", as it does in a sentence. -/
scoped syntax "{" ident " ∈ " term " | " term:51 " | " term:51 "}" : term
scoped syntax "{" ident " : " term " | " term:51 " | " term:51 "}" : term
scoped syntax "{" ident " | " term:51 " | " term:51 "}" : term
macro_rules
  | `({ $x:ident ∈ $A | $a | $b }) => `({ $x:ident ∈ $A | $a ∣ $b })
  | `({ $x:ident : $t | $a | $b }) => `({ $x:ident : $t | $a ∣ $b })
  | `({ $x:ident | $a | $b }) => `({ $x:ident | $a ∣ $b })

-- `y ∈ {x | p x}` says `p y`.
attribute [distill_name set builder notation, distill_unfold Membership.mem] Set.mk

-- Show `Set.mk fun x => p x` as `{x | p x}` in goals
@[app_unexpander Set.mk]
def Set.unexpandMk : Lean.PrettyPrinter.Unexpander
  | `($_ fun $x:ident => $p) => `({ $x:ident | $p })
  | `($_ fun ($x:ident : $t) => $p) => `({ $x:ident : $t | $p })
  | _ => throw ()

-- Set membership notation, x ∈ A
instance : Membership α (Set α) where
  mem A x := A.mem x

/-- We say that a set `A` is a subset of a set `B` (written `A ⊆ B`) if
every element of `A` is also an element of `B`.
-/
@[distill_name subset, distill_unfold HasSubset.Subset]
def Set.Subset (A B : Set α) : Prop :=
  ∀ x, x ∈ A → x ∈ B

-- Subset notation, A ⊆ B
-- These are default instances: `A ⊆ B` is about sets, unless something says what `A` and `B` are.
@[default_instance]
instance : HasSubset (Set α) where
  Subset := Set.Subset

-- Set equality notation, A = B
-- `=` is Lean's built-in equality and can't be redefined, so instead we prove
-- that it agrees with the classical definition of set equality.
-- The `ext` tactic then turns a goal `A = B` into `A ⊆ B` and `B ⊆ A`.
@[ext (iff := false), distill_name extensionality, distill_name set extensionality, distill_ext]
theorem Set.ext {A B : Set α} (h₁ : A ⊆ B) (h₂ : B ⊆ A) : A = B := by
  cases A; cases B
  congr
  funext x
  exact propext ⟨h₁ x, h₂ x⟩

/-- We define the union of two sets `A` and `B` (written `A ∪ B`) to be
the set of all elements that belong to either `A` or `B`.
-/
@[distill_name union, distill_unfold Union.union Membership.mem]
def Set.Union (A B : Set α) : Set α where
  mem x := x ∈ A ∨ x ∈ B

-- Union notation, A ∪ B
@[default_instance]
instance : Union (Set α) where
  union := Set.Union

/-- We define the intersection of two sets `A` and `B` (written `A ∩ B`) to be
the set of all elements that belong to both `A` and `B`.
-/
@[distill_name intersection, distill_unfold Inter.inter Membership.mem]
def Set.Intersection (A B : Set α) : Set α where
  mem x := x ∈ A ∧ x ∈ B

-- Intersection notation, A ∩ B
@[default_instance]
instance : Inter (Set α) where
  inter := Set.Intersection

/-- The empty set `∅` is the set containing no elements. -/
@[distill_name empty set, distill_unfold EmptyCollection.emptyCollection Membership.mem]
def Set.Empty : Set α where
  mem _ := False

-- Empty set notation, ∅
@[default_instance]
instance : EmptyCollection (Set α) where
  emptyCollection := Set.Empty

distill operation "empty set" := (∅ : Set α)

/-- The set `{a}` has `a` as its only element. -/
@[distill_name singleton, distill_unfold Singleton.singleton Membership.mem]
def Set.Singleton (a : α) : Set α where
  mem x := x = a

-- Notation for sets that are listed, {a} and {a, b, c}
@[default_instance]
instance : Singleton α (Set α) where
  singleton := Set.Singleton

/-- The set `{a, b, c}` has the elements that are listed: `a`, and those of `{b, c}`. -/
@[distill_name listed set, distill_unfold Insert.insert Membership.mem]
def Set.Insert (a : α) (A : Set α) : Set α where
  mem x := x = a ∨ x ∈ A

@[default_instance]
instance : Insert α (Set α) where
  insert := Set.Insert

/-- We define the set difference `A \ B` to be the set of all elements that belong to `A`
and do not belong to `B`.
-/
@[distill_name difference, distill_name set difference, distill_unfold SDiff.sdiff Membership.mem]
def Set.Diff (A B : Set α) : Set α where
  mem x := x ∈ A ∧ x ∉ B

-- Set difference notation, A \ B
@[default_instance]
instance : SDiff (Set α) where
  sdiff := Set.Diff
