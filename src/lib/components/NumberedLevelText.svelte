<script lang="ts">
	import RichText from '$lib/components/RichText.svelte';
	import type { DialogueLine } from '$lib/richText/dialogue';
	let { lines }: { lines: DialogueLine[] } = $props();
</script>

{#if lines.length}
	<ol start={lines[0].number ?? 1}>
		{#each lines as line (line.number)}
			<li value={line.number}><RichText segments={line.segments} /></li>
		{/each}
	</ol>
{/if}

<style>
	ol {
		margin: 0;
		padding-inline-start: 1.8rem;
	}
	li {
		padding-inline-start: var(--space-1);
		margin-block-end: var(--space-3);
		white-space: pre-wrap;
		overflow-wrap: anywhere;
	}
	li:last-child {
		margin-block-end: 0;
	}
	li::marker {
		color: var(--color-text-muted);
		font-family: var(--font-mono);
		font-size: var(--text-sm);
		font-variant-numeric: tabular-nums;
	}
</style>
