/** The documents that the menu of the sandbox offers. The guide is one of them. */
import { BLANK_HINT } from './editor/drafts.ts';
import GUIDE from './guide.lean?raw';

export const SAMPLES: Record<string, { label: string; code: string }> = {
	'english-intersection': {
		label: 'English: subset property of intersection',
		code: `import Distill
open Distill Distill.English

distill theorem subset property of intersection
  Let A, B, and C be sets.
  Suppose that C ⊆ A and C ⊆ B.
  Then C ⊆ A ∩ B.
proof
  By the definition of subset, it suffices to show that if x ∈ C, x ∈ A ∩ B.
  Let x ∈ C.
  Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.
  Similarly, because C ⊆ B and x ∈ C, we have that x ∈ B by the definition of subset.
  Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection.
`
	},
	'lean-subset-inter': {
		label: 'Lean: subset_inter',
		code: `import Distill
open Distill

@[distill_name subset property of intersection]
theorem subset_inter {α : Type _} {A B C : Set α} (hCA : C ⊆ A) (hCB : C ⊆ B) :
    C ⊆ A ∩ B := by
  intro x hx
  have hA : x ∈ A := hCA x hx
  have hB : x ∈ B := hCB x hx
  exact ⟨hA, hB⟩
`
	},
	'term-proof': {
		label: 'Lean: term-mode proof',
		code: `import Distill
open Distill

theorem inter_comm_subset {α : Type} (A B : Set α) : A ∩ B ⊆ B ∩ A :=
  fun _ hx => ⟨hx.2, hx.1⟩

theorem add_zero_eq (n : Nat) : n + 0 = n := rfl
`
	},
	'syntax-guide-examples': {
		label: 'English and Lean in one document',
		code: `import Distill
open Distill Distill.Set Distill.English

-- 1. Introductions, justified claims, & extensionality
distill theorem intersection commutativity
  Let A and B be sets.
  Then A ∩ B = B ∩ A.
proof
  We show both inclusions.
  (⇒) Let x ∈ A ∩ B. Clearly, x ∈ A and x ∈ B, whence x ∈ B ∩ A (by the definition of intersection).
  Conversely, let x ∈ B ∩ A. Immediately, x ∈ B and x ∈ A, which means x ∈ A ∩ B.

-- 2. Intermediate local claim & applying it
distill theorem intersection symmetry
  Let A and B be sets.
  Then A ∩ B = B ∩ A.
proof
  Observe that for any sets X and Y, X ∩ Y ⊆ Y ∩ X : let x ∈ X ∩ Y; then x ∈ X and x ∈ Y, so x ∈ Y ∩ X.
  Applying this inclusion to (A, B) gives A ∩ B ⊆ B ∩ A.
  Applying this inclusion to (B, A) gives B ∩ A ⊆ A ∩ B.
  By extensionality, A ∩ B = B ∩ A.

-- 3. Lean → English supported tactics (intro, have, exact, apply, ext)
theorem subset_inter_example {α : Type} (A B : Set α) : A ∩ B ⊆ B ∩ A := by
  intro x hx
  have hA : x ∈ A := hx.left
  have hB : x ∈ B := hx.right
  exact ⟨hB, hA⟩
`
	},
	/** `lean/Tests/Guide.lean` checks that all of it is verified. */
	guide: { label: 'Guide', code: GUIDE },
	blank: {
		label: 'Blank document',
		code: `import Distill.Course
open Distill Distill.English

/-!
${BLANK_HINT} to start a theorem or a definition, or write it like this:

\`\`\`text
distill theorem <title>
  Let A and B be sets.
  Suppose that …
  Then …
proof
  …
\`\`\`

Everything else is text in Markdown, with formulas such as $A \\cap B$.
-/

`
	}
};
