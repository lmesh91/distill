# Monograph Note: Relative Residue and Separation of Sets

When studying collections drawn from a fixed ambient universe $\alpha$, one frequently wants to strip away a forbidden region from a given set and track which collections remain completely isolated from one another. Rather than repeating membership exclusions ad hoc, we package these two ideas into a pair of lightweight notions and derive four structural consequences that build directly on one another.

## 1. Stripping Away a Region and Isolating Collections

Given two sets $A$ and $B$ over $\alpha$, write $\mathrm{Residue}(A, B)$ for the portion of $A$ that survives after discarding every point of $B$:
$$\mathrm{Residue}(A, B) := \{x \mid x \in A \land x \notin B\}.$$
In parallel, call $A$ *separated* from $B$, denoted $\mathrm{Separated}(A, B)$, whenever no point of $A$ is permitted to enter $B$:
$$\mathrm{Separated}(A, B) :\iff \forall x,\; x \in A \to x \notin B.$$

Notice how immediately these notions interact with inclusion: cutting points out of $A$ can never enlarge it, and shrinking the first argument of a separated pair cannot introduce an overlap. We record both observations next.

## 2. Two Foundational Observations

**Observation 1 (`residue_inside_source`).** *For all sets $A$ and $B$, the residue $\mathrm{Residue}(A, B)$ lies inside $A$.*

*Argument.* Pick any point $p$ from $\mathrm{Residue}(A, B)$. Membership in the residue requires $p$ to belong to $A$ while avoiding $B$; keeping the first requirement already locates $p$ inside $A$.

**Observation 2 (`separated_downward`).** *Whenever $C \subseteq A$ and $A$ is separated from $B$, the smaller set $C$ is separated from $B$ as well.*

*Argument.* Take any point $p$ belonging to $C$. The assumed inclusion $C \subseteq A$ transports $p$ into $A$, and because $A$ is separated from $B$, no element of $A$ can lie in $B$; hence $p \notin B$.

## 3. Structural Consequences

With these two observations in hand, we can deduce two stronger separation principles without descending back into raw set-builder bookkeeping at every step.

**Result A (`residue_preserves_separation`).** *If $A$ is separated from $C$, then $\mathrm{Residue}(A, B)$ remains separated from $C$ for every choice of $B$.*

*Argument.* Observation 1 tells us that $\mathrm{Residue}(A, B)$ sits inside $A$. Feeding that inclusion together with the assumption that $A$ is separated from $C$ into Observation 2 immediately shows that $\mathrm{Residue}(A, B)$ is separated from $C$.

**Result B (`residue_inter_separated`).** *For any sets $A, B, C$, the intersection $\mathrm{Residue}(A, B) \cap C$ is separated from $B$.*

*Argument.* Every point of $\mathrm{Residue}(A, B) \cap C$ belongs to its left factor $\mathrm{Residue}(A, B)$, so $\mathrm{Residue}(A, B) \cap C \subseteq \mathrm{Residue}(A, B)$. Meanwhile, by how the residue is formed, any point of $\mathrm{Residue}(A, B)$ explicitly avoids $B$, meaning $\mathrm{Residue}(A, B)$ itself is separated from $B$. Combining this separation with the inclusion via Observation 2 establishes that $\mathrm{Residue}(A, B) \cap C$ is separated from $B$.

## Appendix: Verified Reference Formalization (Lean 4)

```lean
import Distill
open Distill

namespace ShortTextbookIter3

def Residue (A B : Set α) : Set α := {x | x ∈ A ∧ x ∉ B}

def Separated (A B : Set α) : Prop := ∀ x, x ∈ A → x ∉ B

theorem residue_inside_source (A B : Set α) : Residue A B ⊆ A := by
  intro x hx
  exact hx.left

theorem separated_downward {A B C : Set α} (hCA : C ⊆ A) (hSep : Separated A B) : Separated C B := by
  intro x hxC
  exact hSep x (hCA x hxC)

theorem residue_preserves_separation {A B C : Set α} (hSep : Separated A C) : Separated (Residue A B) C := by
  exact separated_downward (residue_inside_source A B) hSep

theorem residue_inter_separated (A B C : Set α) : Separated (Residue A B ∩ C) B := by
  have hSub : Residue A B ∩ C ⊆ Residue A B := fun _ hx => hx.left
  have hRes : Separated (Residue A B) B := fun _ hx => hx.right
  exact separated_downward hSub hRes

end ShortTextbookIter3
```
