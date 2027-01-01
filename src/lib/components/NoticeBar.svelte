<script lang="ts">
	import type { Notice } from '$lib/platform/notices';

	/** One thing that the author should know, with what can be done about it. */
	let { notice: shown }: { notice: Notice } = $props();
</script>

<p class="notice" class:problem={shown.isProblem} role="status">
	{shown.text}
	{#if shown.action}
		<button type="button" class="tool-btn" onclick={shown.action.run}>{shown.action.label}</button>
	{/if}
	{#if shown.other}
		<button type="button" class="tool-btn" onclick={shown.other.run}>{shown.other.label}</button>
	{/if}
	{#if shown.close}
		<button type="button" class="close-notice" onclick={shown.close} aria-label="Close this message"
			>×</button
		>
	{/if}
</p>

<style>
	.notice {
		display: flex;
		align-items: center;
		justify-content: space-between;
		gap: var(--space-3);
		margin: 0;
		padding: 0.35rem var(--space-4);
		border-bottom: 1px solid var(--color-border-subtle);
		background: var(--color-surface-sunken);
		color: var(--color-text);
		font: 0.84rem var(--font-body);
	}

	.notice.problem {
		color: var(--color-error);
	}

	.close-notice {
		margin-left: auto;
	}

	.notice .close-notice {
		border: none;
		background: transparent;
		color: inherit;
		font-size: 1.1rem;
		cursor: pointer;
	}

	.tool-btn {
		white-space: nowrap;
		font-family: var(--font-body);
		font-size: 0.82rem;
		font-weight: 600;
		padding: 0.3rem 0.65rem;
		border: 1px solid var(--color-border);
		border-radius: var(--radius-sm);
		background: var(--color-surface);
		color: var(--color-text);
		cursor: pointer;
		display: inline-flex;
		align-items: center;
		gap: 5px;
	}

	.tool-btn:hover:not(:disabled) {
		background: var(--color-surface-sunken);
	}
</style>
