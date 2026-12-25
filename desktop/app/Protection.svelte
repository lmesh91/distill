<script lang="ts">
	import { onMount } from 'svelte';
	import type { Protection } from '$lib/platform/platform';
	import { guard } from './platform';

	let protection = $state<Protection>('checking');
	let isOpen = $state(false);
	onMount(() => guard.subscribe((state) => (protection = state.protection)));

	const texts: Record<Protection, { title: string; text: string }> = {
		checking: {
			title: 'Looking for protection…',
			text: 'Distill is finding out whether this computer can keep proofs away from your files.'
		},
		sandbox: {
			title: 'Your files are protected',
			text: 'A file with proofs can also contain programs. Distill checks it where they cannot change your files or use the network.'
		},
		none: {
			title: 'Your files are not protected',
			text: 'A file with proofs can also contain programs, and nothing on this computer can hold them back. Distill asks before it checks a document that came from a file.'
		},
		unknown: {
			title: 'It is not known whether your files are protected',
			text: 'Finding out took too long, so Distill asks before it checks any document. Choose “Restart the proof checker” in the View menu to try again.'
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
