<script lang="ts">
	import { enhance } from '$app/forms';
	import type { AdminLevelSummary } from '$lib/server/adminLevels';
	import type { LevelType } from '$lib/types/level';

	interface Props {
		levels: AdminLevelSummary[];
		labelledBy?: string;
		toggleAction?: string;
	}

	let { levels, labelledBy, toggleAction }: Props = $props();
	const fallbackCaptionId = 'admin-levels-caption';
	let pendingIds = $state<Record<string, boolean>>({});

	const typeLabels: Record<LevelType, string> = {
		guided: 'Guided',
		hints: 'Hints',
		'from-scratch': 'From scratch'
	};

	const dateFormat = new Intl.DateTimeFormat('en-US', {
		month: 'short',
		day: 'numeric',
		year: 'numeric'
	});

	function formatDate(iso: string): string {
		const date = new Date(iso);
		return Number.isNaN(date.getTime()) ? '—' : dateFormat.format(date);
	}
</script>

{#if levels.length === 0}
	<p class="card empty muted">No levels exist yet.</p>
{:else}
	<!-- svelte-ignore a11y_no_noninteractive_tabindex -->
	<div
		class="table-wrapper card"
		tabindex="0"
		role="region"
		aria-labelledby={labelledBy ?? fallbackCaptionId}
	>
		<table>
			<caption id={labelledBy ? undefined : fallbackCaptionId} class="sr-only">
				Existing Distill levels
			</caption>
			<thead>
				<tr>
					<th scope="col">Level</th>
					<th scope="col">Type</th>
					<th scope="col">Order</th>
					<th scope="col">Status</th>
					<th scope="col">Updated</th>
					{#if toggleAction}
						<th scope="col">Actions</th>
					{/if}
				</tr>
			</thead>
			<tbody>
				{#each levels as level (level.id)}
					<tr class:disabled-row={!level.published}>
						<th scope="row">
							<span class="level-title">{level.title}</span>
							<code class="level-slug">{level.slug}</code>
							{#if level.parentTitle}
								<span class="level-parent muted">Under {level.parentTitle}</span>
							{/if}
						</th>
						<td>{typeLabels[level.type]}</td>
						<td>{level.order}</td>
						<td>
							{#if level.published}
								<span class="badge success">Enabled</span>
							{:else}
								<span class="badge">Disabled</span>
							{/if}
						</td>
						<td>
							<time datetime={level.updatedAt}>{formatDate(level.updatedAt)}</time>
						</td>
						{#if toggleAction}
							<td>
								<form
									method="POST"
									action={toggleAction}
									use:enhance={() => {
										pendingIds = { ...pendingIds, [level.id]: true };
										return async ({ update }) => {
											try {
												await update();
											} finally {
												const next = { ...pendingIds };
												delete next[level.id];
												pendingIds = next;
											}
										};
									}}
								>
									<input type="hidden" name="id" value={level.id} />
									<input type="hidden" name="published" value={String(!level.published)} />
									<button
										type="submit"
										class="button small"
										disabled={Boolean(pendingIds[level.id])}
										aria-label="{level.published ? 'Disable' : 'Enable'} {level.title}"
									>
										{#if pendingIds[level.id]}
											Saving…
										{:else if level.published}
											Disable
										{:else}
											Enable
										{/if}
									</button>
								</form>
							</td>
						{/if}
					</tr>
				{/each}
			</tbody>
		</table>
	</div>
{/if}

<style>
	.empty {
		text-align: center;
	}

	.table-wrapper {
		padding: 0;
		overflow: auto;
		max-inline-size: 100%;
		max-block-size: min(650px, 75vh);
		container-type: inline-size;
	}

	table {
		width: 100%;
		border-collapse: separate;
		border-spacing: 0;
		font-size: var(--text-sm);
		--label-2: 'Type';
		--label-3: 'Order';
		--label-4: 'Status';
		--label-5: 'Updated';
		--label-6: 'Actions';
	}

	thead {
		position: sticky;
		inset-block-start: 0;
		z-index: 2;
		background: var(--color-surface-sunken);
	}

	th,
	td {
		padding: var(--space-3) var(--space-4);
		border-block-end: 1px solid var(--color-border-subtle);
		text-align: start;
		vertical-align: middle;
	}

	thead th {
		border-block-end: var(--border-width) solid var(--color-border);
		color: var(--color-text-muted);
		font-size: var(--text-xs);
		font-weight: var(--weight-bold);
		letter-spacing: 0.06em;
		text-transform: uppercase;
		white-space: nowrap;
	}

	tbody th {
		position: sticky;
		inset-inline-start: 0;
		z-index: 1;
		background: var(--color-surface);
		font-weight: var(--weight-medium);
	}

	tbody tr:last-child th,
	tbody tr:last-child td {
		border-block-end: none;
	}

	tbody tr.disabled-row th,
	tbody tr.disabled-row td {
		background: var(--color-surface-sunken);
	}

	.level-title {
		display: block;
		font-weight: var(--weight-bold);
		color: var(--color-text);
	}

	.level-slug {
		display: inline-block;
		margin-block-start: var(--space-1);
		font-size: var(--text-xs);
		color: var(--color-text-muted);
	}

	.level-parent {
		display: block;
		margin-block-start: var(--space-1);
		font-size: var(--text-xs);
	}

	td {
		white-space: nowrap;
	}

	@container (width < 600px) {
		.table-wrapper {
			max-block-size: none;
		}

		table,
		thead,
		tbody,
		tr,
		th,
		td {
			display: block;
		}

		thead {
			display: none;
		}

		tbody tr {
			border-block-end: var(--border-width) solid var(--color-border);
		}

		tbody tr:last-child {
			border-block-end: none;
		}

		tbody th {
			position: sticky;
			inset-block-start: 0;
			z-index: 2;
			background: var(--color-surface-sunken);
			border-block-end: 1px solid var(--color-border-subtle);
		}

		tbody td {
			display: flex;
			justify-content: space-between;
			align-items: center;
			gap: var(--space-3);
			border-block-end: 1px solid var(--color-border-subtle);
		}

		tbody td:last-child {
			border-block-end: none;
		}

		td::before {
			color: var(--color-text-muted);
			font-size: var(--text-xs);
			font-weight: var(--weight-bold);
			letter-spacing: 0.06em;
			text-transform: uppercase;
		}

		td:nth-child(2)::before {
			content: var(--label-2) ': ';
		}

		td:nth-child(3)::before {
			content: var(--label-3) ': ';
		}

		td:nth-child(4)::before {
			content: var(--label-4) ': ';
		}

		td:nth-child(5)::before {
			content: var(--label-5) ': ';
		}

		td:nth-child(6)::before {
			content: var(--label-6) ': ';
		}
	}
</style>
