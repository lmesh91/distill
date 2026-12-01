/**
 * The six demo levels: the theorems of lean/Distill/Levels/Demo.lean as `levels` documents.
 * `import Distill` brings the library versions of these theorems into every level, and a submission
 * may cite one once the user has completed its level (`libraryTheorem`), so later levels build on
 * earlier ones without repeating their proofs. Seed them with seed-demo.ts.
 */
import type { Level } from '../../src/lib/types/level.ts';

type DemoLevel = Omit<Level, '_id' | 'parentId' | 'createdAt' | 'updatedAt'>;

interface Spec {
	slug: string;
	theoremName: string;
	title: string;
	statementLine: string;
	statement: string;
	expectedGoal: string;
	description: string;
	targetProof: string;
	hints: string[];
	/** the body that replaces `sorry`, for tests */
	solution: string;
}

const header = 'import Distill\nopen Distill Distill.Levels.Demo\n';

const background = `In Lean, everything is a type: natural numbers, sets, propositions and functions alike.

A set $A$ is a collection of elements of some type $\\alpha$, given by its membership predicate: $x \\in A$ is a proposition saying whether $x$ belongs to $A$.

- $A \\subseteq B$ means that for every $x$, if $x \\in A$ then $x \\in B$.
- $A \\cap B$ is the set of elements that belong to both $A$ and $B$.

A Lean proof is a program that builds a term of the proposition's type, one step (a *tactic*) at a time.`;

const specs: Spec[] = [
	{
		slug: 'subset-rfl',
		theoremName: 'subset_rfl',
		title: 'Every set is a subset of itself',
		statementLine: 'theorem subset_rfl (A : Set α) : A ⊆ A := by',
		statement: 'For any set $A$, $A \\subseteq A$.',
		expectedGoal: 'A ⊆ A',
		description: `${background}

Prove that $\\subseteq$ is reflexive: every set is a subset of itself.`,
		targetProof: `By the definition of subset (one set is a subset of another if every element of the first is an element of the second), we need to show that for every $x \\in A$, $x \\in A$.
Let $x \\in A$.
We already know that $x \\in A$, which is what we needed to show.`,
		hints: [
			'To prove $A \\subseteq A$, show that any $x \\in A$ is in $A$. `intro x hx` introduces an arbitrary element `x` and the assumption `hx : x ∈ A`.',
			'The goal is now exactly `hx`. Finish with `exact hx`.'
		],
		solution: '  intro x hx\n  exact hx\n'
	},
	{
		slug: 'inter-subset-left',
		theoremName: 'inter_subset_left',
		title: 'An intersection is inside its left set',
		statementLine: 'theorem inter_subset_left (A B : Set α) : A ∩ B ⊆ A := by',
		statement: 'For any sets $A$ and $B$, $A \\cap B \\subseteq A$.',
		expectedGoal: 'A ∩ B ⊆ A',
		description:
			'Every element of $A \\cap B$ belongs to both $A$ and $B$, so in particular to $A$. Prove it in Lean.',
		targetProof: `By the definition of subset (one set is a subset of another if every element of the first is an element of the second), we need to show that for every $x \\in A \\cap B$, $x \\in A$.
Let $x \\in A \\cap B$.
Then $x \\in A$ and $x \\in B$ by the definition of intersection (the intersection of two sets consists of the elements that belong to both of them).
In particular, $x \\in A$.`,
		hints: [
			'Start with `intro x hx`, so `hx : x ∈ A ∩ B`.',
			'By definition, `x ∈ A ∩ B` means `x ∈ A ∧ x ∈ B`. Write `have h : x ∈ A ∧ x ∈ B := hx` to restate it.',
			'`h.left` is a proof of the left half of the conjunction, `x ∈ A`.'
		],
		solution: '  intro x hx\n  have h : x ∈ A ∧ x ∈ B := hx\n  exact h.left\n'
	},
	{
		slug: 'inter-subset-right',
		theoremName: 'inter_subset_right',
		title: 'An intersection is inside its right set',
		statementLine: 'theorem inter_subset_right (A B : Set α) : A ∩ B ⊆ B := by',
		statement: 'For any sets $A$ and $B$, $A \\cap B \\subseteq B$.',
		expectedGoal: 'A ∩ B ⊆ B',
		description:
			'The mirror image of the previous level. This time, try it without restating the definition of $\\cap$ first.',
		targetProof: `By the definition of subset (one set is a subset of another if every element of the first is an element of the second), we need to show that for every $x \\in A \\cap B$, $x \\in B$.
Let $x \\in A \\cap B$.
Then $x \\in A$ and $x \\in B$ by the definition of intersection (the intersection of two sets consists of the elements that belong to both of them).
In particular, $x \\in B$.`,
		hints: [
			'Start with `intro x hx`.',
			'Lean unfolds `x ∈ A ∩ B` to `x ∈ A ∧ x ∈ B` on its own, so you can use `hx.right` directly.'
		],
		solution: '  intro x hx\n  exact hx.right\n'
	},
	{
		slug: 'subset-inter',
		theoremName: 'subset_inter',
		title: 'A subset of both is a subset of the intersection',
		statementLine:
			'theorem subset_inter {A B C : Set α} (hCA : C ⊆ A) (hCB : C ⊆ B) : C ⊆ A ∩ B := by',
		statement:
			'For any sets $A$, $B$ and $C$, if $C \\subseteq A$ and $C \\subseteq B$, then $C \\subseteq A \\cap B$.',
		expectedGoal: 'C ⊆ A ∩ B',
		description:
			'Now the hypotheses are subset relations too. A proof of $C \\subseteq A$ can be used like a function: given an element and a proof that it is in $C$, it returns a proof that the element is in $A$.',
		targetProof: `By the definition of subset (one set is a subset of another if every element of the first is an element of the second), we need to show that for every $x \\in C$, $x \\in A \\cap B$.
Let $x \\in C$.
Since $C \\subseteq A$ and $x \\in C$, we have $x \\in A$ by the definition of subset.
Since $C \\subseteq B$ and $x \\in C$, we have $x \\in B$ by the definition of subset.
Since $x \\in A$ and $x \\in B$, we conclude that $x \\in A \\cap B$ by the definition of intersection (the intersection of two sets consists of the elements that belong to both of them).`,
		hints: [
			'Start with `intro x hx`, so `hx : x ∈ C`.',
			'`hCA x hx` is a proof of `x ∈ A`. Try `have ha : x ∈ A := hCA x hx`, and the same for `B`.',
			'`⟨ha, hb⟩` builds a proof of `x ∈ A ∩ B` from proofs of `x ∈ A` and `x ∈ B`.'
		],
		solution:
			'  intro x hx\n  have ha : x ∈ A := hCA x hx\n  have hb : x ∈ B := hCB x hx\n  exact ⟨ha, hb⟩\n'
	},
	{
		slug: 'inter-subset-inter-comm',
		theoremName: 'inter_subset_inter_comm',
		title: 'Swapping an intersection',
		statementLine: 'theorem inter_subset_inter_comm (A B : Set α) : A ∩ B ⊆ B ∩ A := by',
		statement: 'For any sets $A$ and $B$, $A \\cap B \\subseteq B \\cap A$.',
		expectedGoal: 'A ∩ B ⊆ B ∩ A',
		description:
			'The theorems from the last three levels, `inter_subset_left`, `inter_subset_right` and `subset_inter`, are available by name. Use them instead of unfolding any definitions. A proof can only cite a level’s theorem once you have completed that level.',
		targetProof: `We have $A \\cap B \\subseteq A$ by the previously proved theorem that for all sets $A$ and $B$, $A \\cap B \\subseteq A$.
We have $A \\cap B \\subseteq B$ by the previously proved theorem that for all sets $A$ and $B$, $A \\cap B \\subseteq B$.
Since $A \\cap B \\subseteq B$ and $A \\cap B \\subseteq A$, we conclude that $A \\cap B \\subseteq B \\cap A$ by the previously proved theorem that for all sets $A$, $B$ and $C$, if $C \\subseteq A$ and $C \\subseteq B$, then $C \\subseteq A \\cap B$, applied with $B$, $A$ and $A \\cap B$ in place of $A$, $B$ and $C$.`,
		hints: [
			'`inter_subset_left A B` is a proof of `A ∩ B ⊆ A`. Name it with `have hA : A ∩ B ⊆ A := inter_subset_left A B`.',
			'`subset_inter` takes proofs of `C ⊆ A` and `C ⊆ B`, and Lean works out `A`, `B` and `C` from them. Here you want `subset_inter hB hA`.'
		],
		solution:
			'  have hA : A ∩ B ⊆ A := inter_subset_left A B\n  have hB : A ∩ B ⊆ B := inter_subset_right A B\n  exact subset_inter hB hA\n'
	},
	{
		slug: 'inter-comm',
		theoremName: 'inter_comm',
		title: 'Intersection is commutative',
		statementLine: 'theorem inter_comm (A B : Set α) : A ∩ B = B ∩ A := by',
		statement: 'For any sets $A$ and $B$, $A \\cap B = B \\cap A$.',
		expectedGoal: 'A ∩ B = B ∩ A',
		description:
			'Two sets are equal when each is a subset of the other. The `ext` tactic applies this principle, turning the goal $A = B$ into two goals, $A \\subseteq B$ and $B \\subseteq A$. The previous level’s `inter_subset_inter_comm` will help.',
		targetProof: `By extensionality for sets (two sets are equal if each is a subset of the other), it suffices to show that $A \\cap B \\subseteq B \\cap A$ and $B \\cap A \\subseteq A \\cap B$.
First, we show that $A \\cap B \\subseteq B \\cap A$.
This holds by the previously proved theorem that for all sets $A$ and $B$, $A \\cap B \\subseteq B \\cap A$.
Next, we show that $B \\cap A \\subseteq A \\cap B$.
This holds by the previously proved theorem that for all sets $A$ and $B$, $A \\cap B \\subseteq B \\cap A$, applied with $B$ and $A$ in place of $A$ and $B$.
Therefore, $A \\cap B = B \\cap A$.`,
		hints: [
			'Start with `ext`. You will then have two goals, which you prove one after the other.',
			'Both goals are instances of `inter_subset_inter_comm`: use it with `A B`, then with `B A`.'
		],
		solution: '  ext\n  exact inter_subset_inter_comm A B\n  exact inter_subset_inter_comm B A\n'
	}
];

/** each level's document, and a proof the verifier accepts (for tests) */
export const demoLevels: { level: DemoLevel; solution: string }[] = specs.map((spec, index) => {
	const starterCode = `${header}\n${spec.statementLine}\n  sorry\n`;
	return {
		level: {
			order: index + 1,
			slug: spec.slug,
			title: spec.title,
			description: spec.description,
			type: 'guided',
			statement: spec.statement,
			starterCode,
			// the imports, the `open` and the theorem statement
			lockedLines: [1, 2, 4],
			expectedGoal: spec.expectedGoal,
			targetProof: spec.targetProof,
			verification: { theoremName: spec.theoremName, challengeSource: starterCode },
			libraryTheorem: `Distill.Levels.Demo.${spec.theoremName}`,
			hints: spec.hints,
			published: true
		},
		solution: starterCode.replace(/ {2}sorry\n$/, spec.solution)
	};
});
