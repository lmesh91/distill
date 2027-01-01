<script lang="ts">
	// Asks before the guide takes the place of a document that is in no file.
	import { onMount } from 'svelte';

	let {
		isKept,
		onopen,
		onclose
	}: {
		/** There is a draft of the document. */
		isKept: boolean;
		onopen: () => void;
		onclose: () => void;
	} = $props();

	let dialog = $state<HTMLDialogElement>();
	onMount(() => dialog?.showModal());
</script>

<dialog bind:this={dialog} {onclose} aria-labelledby="open-guide-title">
	<h2 id="open-guide-title">Open the guide?</h2>
	<p>
		{#if isKept}
			Your document is not saved to a file. It stays in the File menu as a draft.
		{:else}
			Your document is not saved to a file, and Distill cannot keep a draft of it. Save it first if
			you want to keep it.
		{/if}
	</p>
	<div class="actions">
		<button type="button" onclick={() => dialog?.close()}>Cancel</button>
		<button type="button" class="main" onclick={onopen}>Open the guide</button>
	</div>
</dialog>

<style>
	dialog {
		width: min(420px, calc(100vw - 32px));
		margin: auto;
		padding: 20px 24px;
		border: 1px solid var(--color-border-subtle);
		border-radius: 8px;
		background: var(--color-surface);
		color: var(--color-text);
		font-size: var(--text-sm);
	}
	dialog::backdrop {
		background: rgba(0, 0, 0, 0.35);
	}
	h2 {
		margin: 0 0 8px;
		font-size: var(--text-lg);
	}
	p {
		margin: 0 0 16px;
	}
	.actions {
		display: flex;
		flex-wrap: wrap;
		justify-content: flex-end;
		gap: 10px;
	}
	button {
		padding: 7px 14px;
		border: 1px solid var(--color-text);
		border-radius: 5px;
		background: transparent;
		color: inherit;
		font: inherit;
		cursor: pointer;
	}
	.main {
		background: var(--color-text);
		color: var(--color-surface);
	}
</style>
