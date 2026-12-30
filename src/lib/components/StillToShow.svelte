<script lang="ts">
	import RichText from '$lib/components/RichText.svelte';
	import { isNotShown, neededFacts } from '$lib/editor/notShown';
	import type { AtomInfo, AtomKind, GoalContext } from '$lib/lean/client';

	/** What is known and what is left to show at the cursor, in English, for an author who has paused. */
	let {
		goals,
		notShown = new Set(),
		isFolded = $bindable(false),
		resolveAtom
	}: {
		goals: GoalContext[];
		/** The names of facts that a step only claims. */
		notShown?: Set<string>;
		/** Only the title is there, so that it can be opened again. */
		isFolded?: boolean;
		resolveAtom?: (kind: AtomKind, leanName: string, title: string) => Promise<AtomInfo | null>;
	} = $props();

	const goal = $derived(goals[0]);
	/** The newest facts are the ones that the author is working with. */
	const facts = $derived(
		neededFacts(
			(goal?.englishItems ?? []).filter((item) => item.text.length > 0),
			notShown
		)
	);

	/** What is new is at the end. */
	function atItsEnd(list: HTMLElement) {
		$effect(() => {
			void facts;
			list.scrollTop = list.scrollHeight;
		});
	}
</script>

{#if goal && goal.targetEnglish.length > 0}
	<aside class="still-to-show" class:folded={isFolded} aria-label="What is left to show">
		<!-- One button for both, so that the keyboard stays where it is. -->
		<button
			type="button"
			class="fold"
			aria-expanded={!isFolded}
			title={isFolded ? 'Open' : 'Fold'}
			onclick={() => (isFolded = !isFolded)}
		>
			{isFolded ? 'Still to show ▴' : '▾'}{#if !isFolded}<span class="for-readers">Fold</span>{/if}
		</button>
		{#if !isFolded}
			{#if facts.length > 0}
				<h3>You know</h3>
				<!-- svelte-ignore a11y_no_noninteractive_tabindex -->
				<ul tabindex="0" aria-label="What you know" {@attach atItsEnd}>
					{#each facts as item (item.id)}
						<li>
							<RichText parts={item.text} {resolveAtom} />{#if isNotShown(item, notShown)}<span
									class="more">&nbsp;(not shown yet)</span
								>{/if}
						</li>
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
		display: flex;
		flex-direction: column;
		width: min(20rem, calc(100% - 2 * var(--space-4)));
		max-height: 45%;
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
		padding: 0;
	}

	.folded .fold {
		position: static;
		margin: 0;
		padding: var(--space-1) var(--space-3);
		font-size: var(--text-sm);
	}

	.for-readers {
		position: absolute;
		width: 1px;
		height: 1px;
		overflow: hidden;
		clip-path: inset(50%);
	}

	h3 {
		margin: 0 0 var(--space-1);
		font-size: var(--text-xs);
		font-weight: var(--weight-bold);
		color: var(--color-text-muted);
	}

	ul {
		flex: 0 1 auto;
		min-height: 3.5rem;
		overflow-y: auto;
		overscroll-behavior: contain;
		margin: 0 0 var(--space-3);
		padding: 0;
		list-style: none;
	}

	li {
		padding: 1px 0;
	}

	.target {
		flex: none;
		max-height: 8rem;
		overflow-y: auto;
		margin: 0;
	}

	.more {
		margin: var(--space-1) 0 0;
		font-size: var(--text-xs);
		color: var(--color-text-muted);
	}

	.fold {
		position: absolute;
		top: var(--space-3);
		right: var(--space-3);
		margin: -4px -4px 0 0;
		padding: 0 6px;
		border: none;
		background: transparent;
		color: var(--color-text-muted);
		font-size: var(--text-base, 1rem);
		line-height: 1.4;
		cursor: pointer;
	}

	.fold:hover {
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
