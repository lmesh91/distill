<script lang="ts">
	import MathTextInput from '$lib/components/MathTextInput.svelte';
	import RichText from '$lib/components/RichText.svelte';
	import { parseRichTextParts } from '$lib/richText/parse';
	import type { ComposedDeclKind } from '$lib/lean/client';

	export type ComposerEditTarget = {
		kind: ComposedDeclKind;
		name: string;
		title: string;
		statement: string;
		extra?: string;
	};

	let {
		open = $bindable(false),
		insertAfterLine = null,
		insertPositionLabel = null,
		editingTarget = null,
		oninsert,
		onupdate,
		onclose
	}: {
		open?: boolean;
		insertAfterLine?: number | null;
		insertPositionLabel?: string | null;
		editingTarget?: ComposerEditTarget | null;
		oninsert: (
			kind: ComposedDeclKind,
			name: string,
			statement: string,
			extra: string,
			insertAfterLine?: number | null
		) => Promise<boolean> | boolean;
		onupdate?: (newStatement: string, newTitle: string) => Promise<boolean> | boolean;
		onclose?: () => void;
	} = $props();

	let kind = $state<ComposedDeclKind>('theorem');
	let title = $state('');
	let internalName = $state('');
	let advancedExtra = $state('');
	let draftLine = $state('');
	let statementLines = $state<string[]>([]);
	let submitting = $state(false);

	const isEditing = $derived(editingTarget !== null);

	$effect(() => {
		if (open && editingTarget) {
			kind = editingTarget.kind;
			title = editingTarget.title;
			internalName = editingTarget.name;
			advancedExtra = editingTarget.extra ?? '';
			draftLine = editingTarget.statement;
			statementLines = [];
		} else if (!open) {
			statementLines = [];
		}
	});

	const PLACEHOLDERS: Record<
		ComposedDeclKind,
		{ title: string; stmt: string; internalName: string; advancedExtra: string }
	> = {
		theorem: {
			title: 'e.g. Reflexivity of inclusion',
			stmt: 'Let $A$, $B$ be sets. Then $A \\cap B \\subseteq A$.',
			internalName: 'e.g. inter_subset_left (auto-generated if blank)',
			advancedExtra: ''
		},
		lemma: {
			title: 'e.g. Transitivity of subset',
			stmt: 'Let $A$, $B$, $C$ be sets. Suppose $A \\subseteq B$ and $B \\subseteq C$. Then $A \\subseteq C$.',
			internalName: 'e.g. subset_trans (auto-generated if blank)',
			advancedExtra: ''
		},
		definition: {
			title: 'e.g. Disjoint sets',
			stmt: 'For all $x$, if $x \\in A$ then $x \\notin B$.',
			internalName: 'e.g. DisjointSets (auto-generated if blank)',
			advancedExtra: 'e.g. (A B : Set α)'
		},
		concept: {
			title: 'e.g. Disjoint',
			stmt: 'Two sets $A$ and $B$ are disjoint when for all $x \\in A$, $x \\notin B$.',
			internalName: 'e.g. DisjointSets',
			advancedExtra: 'e.g. \\perp'
		},
		note: {
			title: 'e.g. Introduction',
			stmt: 'In this section we establish basic properties of $A \\cap B$.',
			internalName: '',
			advancedExtra: ''
		},
		passage: {
			title: 'e.g. Introduction',
			stmt: 'In this section we establish basic properties of $A \\cap B$.',
			internalName: '',
			advancedExtra: ''
		}
	};

	function isPremiseLine(line: string): boolean {
		const low = line.trim().toLowerCase();
		if (/\b(then|show that|prove that|therefore|hence)\b/.test(low)) return false;
		return (
			low.startsWith('let ') ||
			low.startsWith('suppose ') ||
			low.startsWith('assume ') ||
			low.startsWith('given ') ||
			low.startsWith('for any ') ||
			low.startsWith('for all ') ||
			low.startsWith('for every ') ||
			low.startsWith('if ') ||
			low.startsWith('with ')
		);
	}

	function closeComposer() {
		open = false;
		onclose?.();
	}

	async function finalizeSubmit(allLines: string[]) {
		if (submitting) return;
		const fullStatement = allLines
			.map((l) => l.trim())
			.filter(Boolean)
			.join('\n');
		if (!fullStatement) return;
		submitting = true;
		try {
			let ok: boolean;
			if (isEditing && onupdate) {
				ok = await onupdate(fullStatement, title.trim());
			} else {
				// For theorem/lemma/note, `extra` carries the English title;
				// for definition/concept, `extra` carries optional parameters/notation while
				// `name` falls back to title if internalName is blank (slugified by caller).
				const effectiveName = internalName.trim() || title.trim();
				const effectiveExtra =
					kind === 'theorem' || kind === 'lemma' || kind === 'note'
						? title.trim()
						: advancedExtra.trim();
				ok = await oninsert(
					kind,
					effectiveName,
					fullStatement,
					effectiveExtra,
					insertAfterLine
				);
			}
			if (ok) {
				title = '';
				internalName = '';
				advancedExtra = '';
				draftLine = '';
				statementLines = [];
				closeComposer();
			}
		} finally {
			submitting = false;
		}
	}

	function handleLineSubmit(line: string) {
		const trimmed = line.trim();
		if (!trimmed || submitting) return;
		if (!isEditing && (kind === 'theorem' || kind === 'lemma') && isPremiseLine(trimmed)) {
			statementLines = [...statementLines, trimmed];
			draftLine = '';
			return;
		}
		void finalizeSubmit([...statementLines, trimmed]);
	}

	function handleFormSubmit(e: SubmitEvent) {
		e.preventDefault();
		const lines = draftLine.trim() ? [...statementLines, draftLine.trim()] : statementLines;
		void finalizeSubmit(lines);
	}
</script>

{#if open}
	<form class="composer-card" onsubmit={handleFormSubmit}>
		<div class="composer-head">
			<div class="composer-title">
				<strong>
					{#if isEditing}
						Edit {kind === 'note' ? 'passage' : kind}
					{:else}
						New {kind === 'note' ? 'passage' : kind}
					{/if}
				</strong>
				{#if !isEditing && insertPositionLabel}
					<span class="position-chip">{insertPositionLabel}</span>
				{/if}
			</div>
			<button
				type="button"
				class="close-btn"
				aria-label="Close composer"
				onclick={closeComposer}
			>
				×
			</button>
		</div>

		{#if !isEditing}
			<div class="kind-tabs" role="group" aria-label="Block type">
				{#each ['theorem', 'lemma', 'definition', 'concept', 'note'] as k (k)}
					<button
						type="button"
						class="kind-tab"
						class:active={kind === k}
						onclick={() => {
							kind = k as ComposedDeclKind;
							statementLines = [];
							draftLine = '';
						}}
					>
						{k === 'note' ? 'Passage' : k[0].toUpperCase() + k.slice(1)}
					</button>
				{/each}
			</div>
		{/if}

		{#if kind !== 'note'}
			<label class="field">
				<span>Title (optional)</span>
				<input type="text" bind:value={title} placeholder={PLACEHOLDERS[kind].title} />
			</label>
		{/if}

		{#if statementLines.length > 0}
			<ul class="premise-lines">
				{#each statementLines as line, idx (idx)}
					<li class="premise-line">
						<span class="premise-text"><RichText parts={parseRichTextParts(line)} /></span>
						<button
							type="button"
							class="premise-remove"
							aria-label="Remove line"
							onclick={() => (statementLines = statementLines.filter((_, i) => i !== idx))}
						>
							×
						</button>
					</li>
				{/each}
			</ul>
		{/if}

		<div class="field">
			<span>
				{#if kind === 'note'}
					Statement
				{:else if statementLines.length > 0}
					Next assumption or conclusion (press Enter to finish)
				{:else}
					Statement
				{/if}
			</span>
			<MathTextInput
				bind:value={draftLine}
				autofocus={true}
				multiline={kind === 'note'}
				placeholder={statementLines.length > 0
					? 'Then $A \\cap B \\subseteq A$.'
					: PLACEHOLDERS[kind].stmt}
				ariaLabel="Statement"
				onsubmit={handleLineSubmit}
				oncancel={closeComposer}
			/>
		</div>

		{#if !isEditing && kind !== 'note'}
			<details class="advanced-section">
				<summary>Internal name / Lean parameters (advanced)</summary>
				<div class="advanced-fields">
					<label class="field">
						<span>Internal identifier (optional)</span>
						<input
							type="text"
							bind:value={internalName}
							placeholder={PLACEHOLDERS[kind].internalName}
						/>
					</label>
					{#if kind === 'definition' || kind === 'concept'}
						<label class="field">
							<span>{kind === 'concept' ? 'Notation (optional)' : 'Lean parameters (optional)'}</span>
							<input
								type="text"
								bind:value={advancedExtra}
								placeholder={PLACEHOLDERS[kind].advancedExtra}
							/>
						</label>
					{/if}
				</div>
			</details>
		{/if}

		<div class="composer-actions">
			<button type="button" class="btn-secondary" onclick={closeComposer}>Cancel</button>
			<button
				type="submit"
				class="btn-primary"
				disabled={submitting || (statementLines.length === 0 && !draftLine.trim())}
			>
				{isEditing ? 'Save changes' : 'Create'}
			</button>
		</div>
	</form>
{/if}

<style>
	.composer-card {
		margin: 8px 0 12px;
		padding: 12px;
		border: 1px solid var(--color-border);
		border-radius: var(--radius);
		background: var(--color-surface);
		display: flex;
		flex-direction: column;
		gap: 8px;
		box-shadow: 0 4px 16px rgba(0, 0, 0, 0.06);
	}

	.composer-head {
		display: flex;
		align-items: center;
		justify-content: space-between;
		font-size: 0.88rem;
	}

	.composer-title {
		display: flex;
		align-items: center;
		gap: 8px;
		flex-wrap: wrap;
	}

	.position-chip {
		padding: 1px 7px;
		border-radius: 999px;
		background: var(--color-surface-sunken);
		border: 1px solid var(--color-border-subtle);
		color: var(--color-text-muted);
		font-size: 0.72rem;
	}

	.close-btn {
		border: none;
		background: transparent;
		font-size: 1.1rem;
		cursor: pointer;
		color: var(--color-text-subtle);
	}

	.kind-tabs {
		display: flex;
		flex-wrap: wrap;
		gap: 4px;
	}

	.kind-tab {
		padding: 3px 9px;
		font-size: 0.76rem;
		border: 1px solid var(--color-border-subtle);
		border-radius: 999px;
		background: var(--color-surface-sunken);
		color: var(--color-text-muted);
		cursor: pointer;
	}

	.kind-tab.active {
		background: var(--color-brand);
		border-color: var(--color-brand);
		color: var(--color-text-on-brand);
	}

	.field {
		display: flex;
		flex-direction: column;
		gap: 3px;
		font-size: 0.78rem;
		color: var(--color-text-muted);
	}

	.field input {
		padding: 6px 8px;
		font-size: 0.85rem;
		border: 1px solid var(--color-border-subtle);
		border-radius: var(--radius-sm);
		background: var(--color-surface);
		color: var(--color-text);
		font-family: inherit;
	}

	.advanced-section {
		border-top: 1px dashed var(--color-border-subtle);
		padding-top: 6px;
		font-size: 0.76rem;
		color: var(--color-text-muted);
	}

	.advanced-section summary {
		cursor: pointer;
		user-select: none;
		padding: 2px 0;
	}

	.advanced-fields {
		display: grid;
		grid-template-columns: repeat(auto-fit, minmax(180px, 1fr));
		gap: 8px;
		margin-top: 6px;
	}

	.premise-lines {
		list-style: none;
		margin: 0;
		padding: 6px 8px;
		background: var(--color-surface-sunken);
		border-radius: var(--radius-sm);
		display: flex;
		flex-direction: column;
		gap: 4px;
	}

	.premise-line {
		display: flex;
		align-items: center;
		justify-content: space-between;
		gap: 8px;
		font-family: var(--font-prose);
		font-size: 0.94rem;
		color: var(--color-text);
	}

	.premise-remove {
		border: none;
		background: transparent;
		color: var(--color-text-subtle);
		cursor: pointer;
		font-size: 0.95rem;
	}

	.composer-actions {
		display: flex;
		justify-content: flex-end;
		gap: 8px;
	}

	.btn-secondary {
		padding: 5px 12px;
		font-size: 0.8rem;
		border: 1px solid var(--color-border-subtle);
		border-radius: var(--radius-sm);
		background: var(--color-surface);
		color: var(--color-text);
		cursor: pointer;
	}

	.btn-primary {
		padding: 5px 12px;
		font-size: 0.8rem;
		border: none;
		border-radius: var(--radius-sm);
		background: var(--color-brand);
		color: var(--color-text-on-brand);
		cursor: pointer;
	}

	.btn-primary:disabled {
		opacity: 0.5;
		cursor: not-allowed;
	}
</style>
