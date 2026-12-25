<script lang="ts">
	import { onMount } from 'svelte';
	import type { Protection } from '$lib/platform/platform';
	import { guard } from './platform';

	let protection = $state<Protection>('checking');
	let isOpen = $state(false);
	onMount(() => guard.subscribe((state) => (protection = state.protection)));

	// This is about the programs in documents. It has nothing to do with the protection that the window itself has, so it
	// does not say that the app is safe.
	const texts: Record<Protection, { title: string; text: string }> = {
		checking: {
			title: 'Programs in documents: finding out…',
			text: 'Distill is finding out whether this computer can keep the programs in a document away from your files.'
		},
		sandbox: {
			title: 'Programs in documents cannot reach your files',
			text: 'A document can contain programs, and they run when Lean checks it. On this computer Lean cannot open or change your files, and has no network.'
		},
		none: {
			title: 'Programs in documents can reach your files',
			text: 'A document can contain programs, and they run when Lean checks it. Nothing on this computer keeps Lean away from your files. So Distill only shows documents that are not your own, until you say that one may be checked.'
		},
		unknown: {
			title: 'Programs in documents may be able to reach your files',
			text: 'A document can contain programs, and they run when Lean checks it. Distill could not find out in time whether Lean can be kept away from your files. So it only shows documents, until you say that one may be checked. Choose “Restart the proof checker” in the View menu to try again.'
		}
	};
	const isWarning = $derived(protection === 'none' || protection === 'unknown');
</script>

<svelte:window
	onpointerdown={(e) => {
		if (!(e.target as Element | null)?.closest('.protection')) isOpen = false;
	}}
	onkeydown={(e) => {
		if (e.key === 'Escape') isOpen = false;
	}}
/>

<div class="protection">
	<button
		class="button ghost small"
		class:warning={isWarning}
		type="button"
		aria-label={texts[protection].title}
		aria-expanded={isOpen}
		title={texts[protection].title}
		onclick={() => (isOpen = !isOpen)}
	>
		<svg viewBox="0 0 16 16" width="16" height="16" aria-hidden="true">
			<!-- a pixel shield, with a gap if it does not hold -->
			{#if isWarning}
				<path
					d="M2 2h5v1H3v5H2zM9 2h5v6h-1V3H9zM3 8h1v2H3zM12 8h1v2h-1zM4 10h1v2H4zM11 10h1v2h-1zM5 12h2v1H5zM9 12h2v1H9zM7 5h2v4H7zM7 10h2v2H7z"
				/>
			{:else}
				<path d="M2 2h12v6h-1v2h-1v2h-1v1H9v1H7v-1H5v-1H4v-2H3V8H2z" />
			{/if}
		</svg>
	</button>
	{#if isOpen}
		<div class="explanation" role="status">
			<strong>{texts[protection].title}</strong>
			<p>{texts[protection].text}</p>
		</div>
	{/if}
</div>

<style>
	.protection {
		position: relative;
	}

	.button {
		min-width: 2rem;
		padding-inline: var(--space-2);
	}

	.warning {
		color: var(--color-warning);
	}

	svg {
		fill: currentColor;
		shape-rendering: crispEdges;
	}

	.explanation {
		position: absolute;
		top: calc(100% + 6px);
		right: 0;
		z-index: 40;
		width: min(20rem, calc(100vw - 2rem));
		padding: var(--space-3);
		border: 1px solid var(--color-border);
		border-radius: var(--radius-md);
		background: var(--color-surface);
		box-shadow: 0 8px 24px rgba(0, 0, 0, 0.16);
		font: 0.86rem var(--font-body);
	}

	.explanation p {
		margin: var(--space-1) 0 0;
	}
</style>
