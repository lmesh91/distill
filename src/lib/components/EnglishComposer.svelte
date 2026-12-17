<script lang="ts">
	import type { ComposedDeclKind } from '$lib/lean/client';

	let {
		open = $bindable(false),
		oninsert
	}: {
		open?: boolean;
		oninsert: (kind: ComposedDeclKind, name: string, statement: string, extra: string) => void;
	} = $props();

	let kind = $state<ComposedDeclKind>('theorem');
	let name = $state('');
	let statement = $state('');
	let extra = $state('');

	const PLACEHOLDERS: Record<ComposedDeclKind, { name: string; stmt: string; extra: string }> = {
		theorem: {
			name: 'inter_subset_self',
			stmt: 'A ∩ B ⊆ A',
			extra: 'Optional binders, e.g. (A B : Set α)'
		},
		lemma: {
			name: 'subset_trans',
			stmt: 'A ⊆ B → B ⊆ C → A ⊆ C',
			extra: 'Optional binders, e.g. (A B C : Set α)'
		},
		definition: {
			name: 'Disjoint',
			stmt: '∀ x, x ∈ A → x ∉ B',
			extra: 'Parameters, e.g. (A B : Set α)'
		},
		concept: {
			name: 'Set.Subset',
			stmt: 'one set is a subset of another if every element of the first belongs to the second',
			extra: 'Optional LaTeX notation, e.g. \\subseteq'
		},
		note: {
			name: '',
			stmt: 'In this section we establish the basic properties of set intersection.',
			extra: ''
		}
	};

	function handleSubmit(e: SubmitEvent) {
		e.preventDefault();
		if (!statement.trim()) return;
		oninsert(kind, name.trim(), statement.trim(), extra.trim());
		name = '';
		statement = '';
		extra = '';
		open = false;
	}
</script>

{#if open}
	<form class="composer-card" onsubmit={handleSubmit}>
		<div class="composer-head">
			<strong>Add to document (English → Lean)</strong>
			<button type="button" class="close-btn" onclick={() => (open = false)}>×</button>
		</div>

		<div class="kind-tabs" role="group" aria-label="Declaration type">
			{#each ['theorem', 'lemma', 'definition', 'concept', 'note'] as k (k)}
				<button
					type="button"
					class="kind-tab"
					class:active={kind === k}
					onclick={() => (kind = k as ComposedDeclKind)}
				>
					{k === 'note' ? 'Textbook note' : k[0].toUpperCase() + k.slice(1)}
				</button>
			{/each}
		</div>

		{#if kind !== 'note'}
			<label class="field">
				<span>{kind === 'concept' ? 'Lean declaration name' : 'Name'}</span>
				<input type="text" bind:value={name} placeholder={PLACEHOLDERS[kind].name} />
			</label>
		{/if}

		<label class="field">
			<span>
				{#if kind === 'note'}
					Textbook passage text
				{:else if kind === 'concept'}
					English definition
				{:else}
					Statement (plain English, Unicode, or LaTeX)
				{/if}
			</span>
			<textarea rows="2" bind:value={statement} placeholder={PLACEHOLDERS[kind].stmt} required
			></textarea>
		</label>

		{#if kind !== 'note'}
			<label class="field">
				<span>{kind === 'concept' ? 'Notation (optional)' : 'Parameters (optional)'}</span>
				<input type="text" bind:value={extra} placeholder={PLACEHOLDERS[kind].extra} />
			</label>
		{/if}

		<div class="composer-actions">
			<button type="button" class="btn-secondary" onclick={() => (open = false)}>Cancel</button>
			<button type="submit" class="btn-primary">Insert into document</button>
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
		box-shadow: 0 4px 16px rgba(0, 0, 0, 0.08);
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

	.field {
		display: flex;
		flex-direction: column;
		gap: 3px;
		font-size: 0.78rem;
		color: var(--color-text-muted);
	}

	.field input,
	.field textarea {
		padding: 6px 8px;
		font-size: 0.85rem;
		border: 1px solid var(--color-border-subtle);
		border-radius: var(--radius-sm);
		background: var(--color-surface);
		color: var(--color-text);
		font-family: inherit;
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
		font-weight: 600;
		cursor: pointer;
	}
</style>
