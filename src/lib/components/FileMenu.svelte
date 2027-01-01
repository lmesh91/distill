<script lang="ts">
	import type { StepDetail } from '$lib/document/stepDetail';
	import type { DraftEntry } from '$lib/platform/platform';

	/** The menu with files, drafts, and what is about the whole document */
	let {
		isOpen = $bindable(),
		draftToDelete,
		isKept,
		drafts,
		draftsAre,
		isLeanAccepted,
		differsIn = [],
		detail,
		ontoggle,
		onnew,
		onopen,
		onsave,
		onsaveelsewhere,
		onexport,
		ondetail,
		onreport,
		ondraft,
		ondeletedraft
	}: {
		isOpen: boolean;
		/** The draft that is deleted if the author says so once more */
		draftToDelete: string;
		/** Whether documents are in files here. */
		isKept: boolean;
		drafts: DraftEntry[];
		/** Where the drafts are: "in this browser" */
		draftsAre: string;
		/** Whether Lean has accepted what Code view shows. */
		isLeanAccepted: boolean;
		/** The theorems that Code view states in another way than the document */
		differsIn?: string[];
		detail: StepDetail;
		ontoggle: () => void;
		onnew: () => void;
		onopen: () => void;
		onsave: () => void;
		onsaveelsewhere: () => void;
		onexport: () => void;
		ondetail: (detail: StepDetail) => void;
		onreport: () => void;
		ondraft: (draft: DraftEntry) => void;
		ondeletedraft: (draft: DraftEntry) => void;
	} = $props();

	/** They are saved with the document. */
	const STEP_SIZES: { size: StepDetail; name: string; note: string }[] = [
		{
			size: 'small',
			name: 'Nothing: explain every step',
			note: 'For a first course on proofs: Distill points out what a step leaves out'
		},
		{ size: 'medium', name: 'Facts from further above', note: 'Theorems have to be named' },
		{
			size: 'large',
			name: 'Facts, theorems and routine steps',
			note: 'As usual. Distill shows them as a detail'
		}
	];

	/** Move the menu to the left, and let it scroll, as far as the window is too small for it. */
	function keepInWindow(menu: HTMLElement) {
		const place = () => {
			menu.style.left = '0';
			const { top, right } = menu.getBoundingClientRect();
			menu.style.left = `${Math.min(0, document.documentElement.clientWidth - 16 - right)}px`;
			menu.style.maxHeight = `calc(100dvh - ${Math.max(0, top)}px - 1rem)`;
		};
		place();
		window.addEventListener('resize', place);
		return () => window.removeEventListener('resize', place);
	}
</script>

<svelte:window
	onpointerdown={(e) => {
		if (!(e.target as Element | null)?.closest('.file-menu')) isOpen = false;
	}}
	onkeydown={(e) => {
		if (e.key === 'Escape') isOpen = false;
	}}
/>

<div class="file-menu">
	<button
		type="button"
		class="tool-btn"
		aria-haspopup="true"
		aria-expanded={isOpen}
		onclick={ontoggle}>File ▾</button
	>
	{#if isOpen}
		<div class="file-popover" role="group" aria-label="File" {@attach keepInWindow}>
			{#if isKept}
				<button type="button" onclick={onnew}>
					New<small>A blank document, with a few words on how to begin</small>
				</button>
			{/if}
			<button type="button" onclick={onopen}>
				Open…<small>A .lean file from this computer</small>
			</button>
			<button type="button" onclick={onsave}>
				Save<small>Your document as you wrote it, English and Lean</small>
			</button>
			{#if isKept}
				<button type="button" onclick={onsaveelsewhere}>
					Save as…<small>The same in another file</small>
				</button>
			{/if}
			<button type="button" onclick={onexport}>
				Export as Lean<small
					>What Code view shows, for other Lean projects{differsIn.length > 0
						? `. It does not say the same as your document in ${differsIn.join(', ')}`
						: isLeanAccepted
							? ''
							: '. Lean has not accepted it yet'}</small
				>
			</button>
			<h3 id="step-size">What a step may leave to the reader</h3>
			<div role="group" aria-labelledby="step-size">
				{#each STEP_SIZES as { size, name, note } (size)}
					<button type="button" aria-pressed={detail === size} onclick={() => ondetail(size)}>
						{detail === size ? '✓ ' : ''}{name}<small>{note}</small>
					</button>
				{/each}
			</div>
			<button type="button" onclick={onreport}>
				Report a problem…<small>A sentence that is not read, or a step that is not accepted</small>
			</button>
			{#if drafts.length > 0}
				<h3>Drafts {draftsAre}, until you delete them</h3>
				<div class="drafts">
					{#each drafts as draft (draft.revision ?? draft.id)}
						<div class="draft">
							<button type="button" onclick={() => ondraft(draft)}>
								{draft.title === 'Untitled' ? (draft.fileName ?? draft.title) : draft.title}<small
									>{isKept && draft.fileName ? `${draft.fileName}, ` : ''}{new Date(
										draft.savedAt
									).toLocaleString()}{draft.isSeparate ? ', a separate version' : ''}</small
								>
							</button>
							<button
								type="button"
								class="delete-draft"
								aria-label={`Delete the draft ${draft.title}`}
								onclick={() => ondeletedraft(draft)}
								>{draftToDelete === (draft.revision ?? draft.id)
									? 'Really delete?'
									: 'Delete'}</button
							>
						</div>
					{/each}
				</div>
			{/if}
		</div>
	{/if}
</div>

<style>
	.file-menu {
		position: relative;
	}

	.file-popover {
		position: absolute;
		top: calc(100% + 6px);
		left: 0;
		z-index: 40;
		width: min(20rem, calc(100vw - 2rem));
		padding: var(--space-2);
		border: 1px solid var(--color-border);
		border-radius: var(--radius-md);
		background: var(--color-surface);
		box-shadow: 0 8px 24px rgba(0, 0, 0, 0.16);
		overflow-y: auto;
	}

	.file-popover button {
		display: block;
		width: 100%;
		padding: 0.45rem 0.6rem;
		border: none;
		border-radius: var(--radius-sm);
		background: transparent;
		color: var(--color-text);
		font: 600 0.86rem var(--font-body);
		text-align: left;
		cursor: pointer;
		overflow-wrap: anywhere;
	}

	.file-popover button:hover,
	.file-popover button:focus-visible {
		background: var(--color-surface-sunken);
	}

	.file-popover small {
		display: block;
		color: var(--color-text-muted);
		font-weight: 400;
	}

	.file-popover h3 {
		margin: var(--space-2) 0.6rem 0.2rem;
		color: var(--color-text-muted);
		font: 600 0.76rem var(--font-body);
	}

	.drafts {
		max-height: 16rem;
		overflow: auto;
	}

	.draft {
		display: flex;
		align-items: center;
	}

	.file-popover .delete-draft {
		width: auto;
		flex: none;
		color: var(--color-text-muted);
		font-weight: 400;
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
