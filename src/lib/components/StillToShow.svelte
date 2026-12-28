<script lang="ts">
	import RichText from '$lib/components/RichText.svelte';
	import type { AtomInfo, AtomKind, GoalContext } from '$lib/lean/client';

	/** What is known and what is left to show at the cursor, in English, for an author who has paused. */
	let {
		goals,
		isFolded = $bindable(false),
		resolveAtom
	}: {
		goals: GoalContext[];
		/** Only the title is there, so that it can be opened again. */
		isFolded?: boolean;
		resolveAtom?: (kind: AtomKind, leanName: string, title: string) => Promise<AtomInfo | null>;
	} = $props();

	const goal = $derived(goals[0]);
	/** The newest facts are the ones that the author is working with. */
	const facts = $derived((goal?.englishItems ?? []).filter((item) => item.text.length > 0));
	const shown = $derived(facts.slice(-6));
</script>

{#if goal && goal.targetEnglish.length > 0 && isFolded}
	<button type="button" class="still-to-show folded" onclick={() => (isFolded = false)}>
		Still to show ▴
	</button>
{:else if goal && goal.targetEnglish.length > 0}
	<aside class="still-to-show" aria-label="What is left to show">
		<button
			type="button"
			class="close"
			aria-label="Fold"
			title="Fold"
			onclick={() => (isFolded = true)}>▾</button
		>
		{#if shown.length > 0}
			<h3>You know</h3>
			<ul>
				{#if facts.length > shown.length}
					<li class="more">{facts.length - shown.length} more above</li>
				{/if}
				{#each shown as item (item.id)}
					<li><RichText parts={item.text} {resolveAtom} /></li>
				{/each}
			</ul>
		{/if}
		<h3>Still to show</h3>
		<p class="target"><RichText parts={goal.targetEnglish} {resolveAtom} /></p>
		{#if goals.length > 1}
			<p class="more">
				and then {goals.length - 1} more {goals.length === 2 ? 'part' : 'parts'} of the proof
			</p>
		{/if}
	</aside>
{/if}

<style>
	.still-to-show {
		position: absolute;
		right: var(--space-4);
		bottom: var(--space-4);
		z-index: 15;
		box-sizing: border-box;
		width: min(20rem, calc(100% - 2 * var(--space-4)));
		max-height: 45%;
		overflow-y: auto;
		padding: var(--space-3);
		border: 1px solid var(--color-border);
		border-radius: var(--radius-md);
		background: var(--color-surface);
		box-shadow: 0 4px 14px rgba(0, 0, 0, 0.08);
		font-family: var(--font-body);
		font-size: var(--text-sm);
		animation: appear 160ms ease-out;
	}

	.folded {
		width: auto;
		padding: var(--space-1) var(--space-3);
		color: var(--color-text-muted);
		cursor: pointer;
	}

	.folded:hover {
		color: var(--color-text);
	}

	h3 {
		margin: 0 0 var(--space-1);
		font-size: var(--text-xs);
		font-weight: var(--weight-bold);
		color: var(--color-text-muted);
	}

	ul {
		margin: 0 0 var(--space-3);
		padding: 0;
		list-style: none;
	}

	li {
		padding: 1px 0;
	}

	.target {
		margin: 0;
	}

	.more {
		margin: var(--space-1) 0 0;
		font-size: var(--text-xs);
		color: var(--color-text-muted);
	}

	.close {
		float: right;
		margin: -4px -4px 0 0;
		padding: 0 6px;
		border: none;
		background: transparent;
		color: var(--color-text-muted);
		font-size: var(--text-base, 1rem);
		line-height: 1.4;
		cursor: pointer;
	}

	.close:hover {
		color: var(--color-text);
	}

	@keyframes appear {
		from {
			opacity: 0;
			transform: translateY(4px);
		}
	}

	@media (prefers-reduced-motion: reduce) {
		.still-to-show {
			animation: none;
		}
	}
</style>
