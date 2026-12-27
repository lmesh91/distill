<script lang="ts">
	// Shows what a report says before anything leaves this page. GitHub opens only when the person asks for it.
	import { onMount } from 'svelte';
	import { asText, EMPTY_FORM, formFor, KINDS, type Kind, type Report } from '$lib/report';

	let { report, onclose }: { report: Report; onclose: () => void } = $props();

	const version = __DISTILL_VERSION__;
	let dialog = $state<HTMLDialogElement>();
	// svelte-ignore state_referenced_locally
	let text = $state(report.text);
	// svelte-ignore state_referenced_locally
	let said = $state(report.said);
	// svelte-ignore state_referenced_locally
	let kind = $state<Kind>(report.kind);
	let copied = $state('');

	const now = $derived<Report>({ text, said, kind });
	const form = $derived(formFor(now, version));

	onMount(() => dialog?.showModal());
	const isChanged = () => (copied = '');

	async function copy() {
		try {
			await navigator.clipboard.writeText(asText(now, version));
			copied = 'Copied';
		} catch {
			copied = 'This cannot be copied here';
		}
	}
</script>

<dialog bind:this={dialog} {onclose} aria-labelledby="report-title">
	<h2 id="report-title">Report a problem</h2>
	<p>
		This opens a form on GitHub, where you need an account. <strong>What you send is public.</strong
		>
		It is only what you see here, and nothing has been sent yet. Take out what should not be there, such
		as your name or homework that is not due yet.
	</p>
	<label>
		What happened?
		<select bind:value={kind} onchange={isChanged}>
			{#each KINDS as choice (choice)}<option>{choice}</option>{/each}
		</select>
	</label>
	<label>
		What you wrote
		<textarea bind:value={text} oninput={isChanged} rows="8" spellcheck="false"></textarea>
	</label>
	<label>
		What Distill said, and what you expected
		<textarea bind:value={said} oninput={isChanged} rows="3"></textarea>
	</label>
	<div class="actions">
		<button type="button" onclick={() => dialog?.close()}>Cancel</button>
		<button type="button" onclick={copy}>{copied || 'Copy'}</button>
		{#if form}
			<a class="main" href={form} target="_blank" rel="external noopener noreferrer"
				>Open the form on GitHub</a
			>
		{:else}
			<a
				class="main"
				href={EMPTY_FORM}
				target="_blank"
				rel="external noopener noreferrer"
				onclick={copy}
			>
				Copy, and open the form on GitHub
			</a>
		{/if}
	</div>
	{#if !form}
		<p class="small">This is too long to fill in the form, so paste it there.</p>
	{/if}
</dialog>

<style>
	dialog {
		width: min(620px, calc(100vw - 32px));
		max-height: calc(100vh - 32px);
		overflow-y: auto;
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
		margin: 0 0 12px;
	}
	label {
		display: block;
		margin-bottom: 12px;
		font-weight: 600;
	}
	select,
	textarea {
		display: block;
		box-sizing: border-box;
		width: 100%;
		margin-top: 4px;
		padding: 7px 9px;
		border: 1px solid var(--color-border-subtle);
		border-radius: 5px;
		background: var(--color-bg, transparent);
		color: inherit;
		font: inherit;
		font-weight: 400;
	}
	textarea {
		font-family: var(--font-mono);
		font-size: 0.8rem;
		resize: vertical;
	}
	.actions {
		display: flex;
		flex-wrap: wrap;
		justify-content: flex-end;
		gap: 10px;
		/* In a small window, the buttons stay in view. */
		position: sticky;
		bottom: -20px;
		margin: 0 -24px -20px;
		padding: 10px 24px 20px;
		background: var(--color-surface);
	}
	.actions button,
	.actions a {
		padding: 7px 14px;
		border: 1px solid var(--color-text);
		border-radius: 5px;
		background: transparent;
		color: inherit;
		font: inherit;
		text-decoration: none;
		cursor: pointer;
	}
	.actions .main {
		background: var(--color-text);
		color: var(--color-surface);
	}
	.small {
		margin: 10px 0 0;
		color: var(--color-text-muted);
	}
</style>
