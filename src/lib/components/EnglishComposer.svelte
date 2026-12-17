<script lang="ts">
	import MathTextInput from '$lib/components/MathTextInput.svelte';
	import RichText from '$lib/components/RichText.svelte';
	import { parseRichTextParts } from '$lib/richText/parse';
	import type { ComposedDeclKind } from '$lib/lean/client';

	let {
		open = $bindable(false),
		oninsert
	}: {
		open?: boolean;
		oninsert: (
			kind: ComposedDeclKind,
			name: string,
			statement: string,
			extra: string
		) => Promise<boolean> | boolean;
	} = $props();

	let kind = $state<ComposedDeclKind>('theorem');
	let name = $state('');
	let extra = $state('');
	let draftLine = $state('');
	let statementLines = $state<string[]>([]);

	const PLACEHOLDERS: Record<ComposedDeclKind, { name: string; stmt: string; extra: string }> = {
		theorem: {
			name: 'inter_subset_left',
			stmt: 'Let $A$, $B$ be sets. (Enter) — then: Then $A \\cap B \\subseteq A$.',
			extra: 'English title (optional), e.g. left subset property of intersection'
		},
		lemma: {
			name: 'subset_trans',
			stmt: 'Let $A$, $B$, $C$ be sets. Suppose $A \\subseteq B$ and $B \\subseteq C$. Then $A \\subseteq C$.',
			extra: 'English title (optional)'
		},
		definition: {
			name: 'DisjointSets',
			stmt: '∀ x, x ∈ A → x ∉ B',
			extra: 'Parameters (optional), e.g. (A B : Set α)'
		},
		concept: {
			name: 'DisjointSets',
			stmt: 'two sets $A$ and $B$ are disjoint when for all $x \\in A$, $x \\notin B$',
			extra: 'Notation (optional), e.g. \\perp'
		},
		note: {
			name: '',
			stmt: 'In this section we establish properties of $A \\cap B$.',
			extra: ''
		}
	};

	let submitting = $state(false);

	function isPremiseLine(line: string): boolean {
		const low = line.trim().toLowerCase();
		// If the line already contains a conclusion clause, submit the full declaration now
		if (/\b(then|show that|prove that|therefore|hence)\b/.test(low)) return false;
		return (
			low.startsWith('let ') ||
			low.startsWith('suppose ') ||
			low.startsWith('assume ') ||
			low.startsWith('given ') ||
			low.startsWith('for any ') ||
			low.startsWith('for all ') ||
			low.startsWith('if ') ||
			low.startsWith('with ')
		);
	}

	async function finalizeInsert(allLines: string[]) {
		if (submitting) return;
		const fullStatement = allLines
			.map((l) => l.trim())
			.filter(Boolean)
			.join('\n');
		if (!fullStatement) return;
		submitting = true;
		try {
			const ok = await oninsert(kind, name.trim(), fullStatement, extra.trim());
			if (ok) {
				name = '';
				extra = '';
				draftLine = '';
				statementLines = [];
				open = false;
			}
		} finally {
			submitting = false;
		}
	}

	function handleLineSubmit(line: string) {
		const trimmed = line.trim();
		if (!trimmed || submitting) return;
		if ((kind === 'theorem' || kind === 'lemma') && isPremiseLine(trimmed)) {
			statementLines = [...statementLines, trimmed];
			draftLine = '';
			return;
		}
		void finalizeInsert([...statementLines, trimmed]);
	}

	function handleFormSubmit(e: SubmitEvent) {
		e.preventDefault();
		const lines = draftLine.trim() ? [...statementLines, draftLine.trim()] : statementLines;
		void finalizeInsert(lines);
	}
</script>

{#if open}
	<form class="composer-card" onsubmit={handleFormSubmit}>
		<div class="composer-head">
			<strong>New {kind === 'note' ? 'passage' : kind}</strong>
			<button type="button" class="close-btn" onclick={() => (open = false)}>×</button>
		</div>

		<div class="kind-tabs" role="group" aria-label="Declaration type">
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

		{#if kind !== 'note'}
			<div class="name-row">
				<label class="field">
					<span>{kind === 'concept' ? 'Lean declaration' : 'Lean name'}</span>
					<input type="text" bind:value={name} placeholder={PLACEHOLDERS[kind].name} />
				</label>
				<label class="field">
					<span>
						{#if kind === 'theorem' || kind === 'lemma'}
							English name (optional)
						{:else if kind === 'concept'}
							Notation (optional)
						{:else}
							Parameters (optional)
						{/if}
					</span>
					<input type="text" bind:value={extra} placeholder={PLACEHOLDERS[kind].extra} />
				</label>
			</div>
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
					Passage text (supports $LaTeX$ and `code`)
				{:else if kind === 'concept'}
					English definition
				{:else if statementLines.length > 0}
					Next assumption or conclusion (Enter to create)
				{:else}
					Statement (start with “Let $A$, $B$ be sets.” + Enter, or write the statement directly)
				{/if}
			</span>
			<MathTextInput
				bind:value={draftLine}
				autofocus={true}
				placeholder={statementLines.length > 0
					? 'Then $A \\cap B \\subseteq A$.'
					: PLACEHOLDERS[kind].stmt}
				ariaLabel="Declaration statement"
				onsubmit={handleLineSubmit}
				oncancel={() => (open = false)}
			/>
		</div>

		<div class="composer-actions">
			<button type="button" class="btn-secondary" onclick={() => (open = false)}>Cancel</button>
			<button
				type="submit"
				class="btn-primary"
				disabled={statementLines.length === 0 && !draftLine.trim()}
			>
				Create
			</button>
		</div>
	</form>
{/if}

<style>
	.composer-card {
		margin: 8px 12px 12px;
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

	.name-row {
		display: grid;
		grid-template-columns: 1fr 1fr;
		gap: 8px;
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
