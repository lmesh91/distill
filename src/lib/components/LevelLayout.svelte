<script lang="ts">
	import type { Snippet } from 'svelte';
	import { resolve } from '$app/paths';
	import ResizeHandle from '$lib/components/ResizeHandle.svelte';
	import LevelHelp from '$lib/components/LevelHelp.svelte';

	let {
		title,
		langMode = 'both',
		toolbar,
		help,
		goal,
		brief,
		editor,
		translation,
		output,
		diagnostics
	}: {
		title: string;
		langMode?: 'both' | 'english' | 'lean';
		toolbar?: Snippet;
		help?: Snippet;
		goal: Snippet;
		brief?: Snippet;
		editor: Snippet;
		translation?: Snippet;
		output: Snippet;
		diagnostics?: Snippet;
	} = $props();

	const id = $props.id();
	const minSideRem = 10;
	const minWorkspaceRem = 16;

	let columnsWidth = $state(0);
	let leftSize = $state(0);
	let workspaceSize = $state(0);
	let rightSize = $state(0);

	// undefined until the user resizes, so the default proportions apply
	let leftWidth = $state<number>();
	let rightWidth = $state<number>();

	let start = { left: 0, right: 0, workspace: 0 };

	const goalCollapsed = $derived(
		leftWidth !== undefined ? leftWidth === 0 : langMode === 'both'
	);

	const columns = $derived(
		[
			goalCollapsed
				? '0px'
				: `minmax(${minSideRem}rem, ${leftWidth ? `${leftWidth}px` : '0.85fr'})`,
			'auto',
			`minmax(${minWorkspaceRem}rem, 1.85fr)`,
			'auto',
			`minmax(16rem, ${rightWidth ? `${rightWidth}px` : '1.1fr'})`
		].join(' ')
	);

	function rem(value: number) {
		return value * parseFloat(getComputedStyle(document.documentElement).fontSize);
	}

	function clamp(value: number, min: number, max: number) {
		return Math.max(min, Math.min(value, max));
	}

	function percent(part: number, whole: number) {
		return whole ? (part / whole) * 100 : 0;
	}

	function startColumnResize() {
		start = {
			left: leftSize,
			right: rightSize,
			workspace: workspaceSize
		};
		leftWidth = leftSize;
		rightWidth = rightSize;
	}

	function resizeLeft(delta: number) {
		const max = start.left + start.workspace - rem(minWorkspaceRem);
		const next = start.left + delta;
		if (next < rem(4)) {
			leftWidth = 0;
		} else {
			leftWidth = clamp(next, rem(minSideRem), max);
		}
	}

	function resizeRight(delta: number) {
		const max = start.right + start.workspace - rem(minWorkspaceRem);
		rightWidth = clamp(start.right - delta, rem(14), max);
	}
</script>

<main class="level">
	<header class="top-bar">
		<div class="heading">
			<a class="back button ghost small" href={resolve('/app')}>
				<span aria-hidden="true">←</span> Map
			</a>
			<h1 class="display">{title}</h1>
		</div>
		{#if toolbar || help}
			<div class="toolbar">
				{@render toolbar?.()}
				{#if help}
					<LevelHelp>{@render help()}</LevelHelp>
				{/if}
			</div>
		{/if}
	</header>

	<div class="columns" style:--columns={columns} bind:clientWidth={columnsWidth}>
		<div
			class="panel goal-panel"
			class:collapsed={goalCollapsed}
			aria-hidden={goalCollapsed}
			id={`${id}-goal`}
			bind:offsetWidth={leftSize}
		>
			<h2>Your goal</h2>
			{@render goal()}
			{@render brief?.()}
		</div>

		<ResizeHandle
			orientation="vertical"
			label="Resize goal panel"
			controls={`${id}-goal`}
			value={percent(leftSize, columnsWidth)}
			onstart={startColumnResize}
			onmove={resizeLeft}
		/>

		<div class="workspace mode-{langMode}" bind:offsetWidth={workspaceSize}>
			<!-- Keep LeanEditor mounted in English-only mode so the Lean RPC session stays live -->
			<div class="editor-slot" class:hidden={langMode === 'english'}>
				{@render editor()}
			</div>

			{#if langMode !== 'lean' && translation}
				<section class="panel-chrome translation-slot" aria-label="Interactive English proof">
					{@render translation()}
				</section>
			{/if}
		</div>

		<ResizeHandle
			orientation="vertical"
			label="Resize proof context panel"
			controls={`${id}-inspector`}
			value={percent(rightSize, columnsWidth)}
			onstart={startColumnResize}
			onmove={resizeRight}
		/>

		<aside class="inspector" id={`${id}-inspector`} bind:offsetWidth={rightSize}>
			<section class="panel-chrome context-slot" aria-label="Proof context">
				{@render output()}
			</section>

			{#if diagnostics}
				<section class="panel-chrome diagnostics-slot" aria-labelledby={`${id}-diag`}>
					<div class="chrome-header">
						<h2 id={`${id}-diag`}>Diagnostics</h2>
					</div>
					<div class="chrome-body">
						{@render diagnostics()}
					</div>
				</section>
			{/if}
		</aside>
	</div>
</main>

<style>
	.level {
		display: flex;
		flex-direction: column;
		height: calc(100vh - 4rem);
		max-width: var(--page-width);
		margin: 0 auto;
		padding: var(--space-4) var(--page-gutter);
	}

	.top-bar {
		display: grid;
		grid-template-columns: minmax(0, 1fr) auto;
		align-items: center;
		gap: var(--space-5);
		margin-bottom: var(--space-4);
		padding-bottom: var(--space-3);
		border-bottom: var(--border-width) solid var(--color-border);
	}

	.heading {
		display: flex;
		flex-wrap: wrap;
		align-items: center;
		gap: var(--space-2) var(--space-4);
	}

	.back {
		margin-left: calc(-1 * var(--space-3));
	}

	h1 {
		margin: 0;
		font-size: 2rem;
	}

	.toolbar {
		display: flex;
		flex-wrap: wrap;
		grid-column: 2;
		justify-self: end;
		align-items: center;
		gap: var(--space-3);
	}

	.columns {
		display: grid;
		grid-template-columns: var(--columns);
		grid-template-rows: minmax(0, 1fr);
		flex: 1 1 0;
		min-height: 0;
	}

	.workspace {
		display: grid;
		grid-template-rows: minmax(0, 1fr);
		gap: var(--space-3);
		min-width: 0;
		min-height: 0;
	}

	.workspace.mode-both {
		grid-template-columns: minmax(0, 1fr) minmax(0, 1fr);
	}

	.workspace.mode-english,
	.workspace.mode-lean {
		grid-template-columns: minmax(0, 1fr);
	}

	.editor-slot {
		display: flex;
		flex-direction: column;
		min-width: 0;
		min-height: 0;
		overflow: hidden;
	}

	.editor-slot.hidden {
		position: absolute;
		width: 1px;
		height: 1px;
		overflow: hidden;
		opacity: 0;
		pointer-events: none;
	}

	.inspector {
		display: flex;
		flex-direction: column;
		gap: var(--space-3);
		min-width: 0;
		min-height: 0;
	}

	.panel-chrome {
		display: flex;
		flex-direction: column;
		min-width: 0;
		min-height: 0;
		border: var(--border-width) solid var(--color-border);
		border-radius: var(--radius);
		background: var(--color-surface);
		color: var(--color-text);
		overflow: hidden;
	}

	.translation-slot {
		height: 100%;
	}

	.context-slot {
		flex: 1 1 70%;
	}

	.diagnostics-slot {
		flex: 0 1 30%;
		min-height: 6rem;
	}

	.chrome-header {
		flex: none;
		padding: var(--space-2) var(--space-3);
		border-bottom: 1px solid var(--color-border-subtle);
		background: var(--color-surface-sunken);
	}

	.chrome-header h2 {
		margin: 0;
		font-family: var(--font-body);
		font-size: var(--text-sm);
		font-weight: var(--weight-bold);
		line-height: 1.4;
	}

	.chrome-body {
		flex: 1 1 auto;
		min-height: 0;
		overflow-y: auto;
		padding: var(--space-3);
	}

	/* the grip sits on a section's edge while the pointer is over that section */
	.panel:hover + :global(.resize-handle) :global(.grip),
	:global(.resize-handle):has(+ .workspace:hover) :global(.grip),
	.workspace:hover + :global(.resize-handle) :global(.grip),
	:global(.resize-handle):has(+ .inspector:hover) :global(.grip) {
		opacity: 1;
	}

	.goal-panel.collapsed {
		padding: 0;
		border-width: 0;
		overflow: hidden;
		visibility: hidden;
	}

	.goal-panel.collapsed + :global(.resize-handle) :global(.grip) {
		opacity: 0.45;
	}

	.panel {
		min-width: 0;
		overflow-y: auto;
		padding: var(--space-3) var(--space-4);
		border: var(--border-width) solid var(--color-border);
		border-radius: var(--radius);
		background: var(--color-surface);
		color: var(--color-text);
		font-family: var(--font-reading);
		font-size: var(--text-md);
	}

	.panel :global(h2) {
		margin: 0 0 var(--space-2);
		font-family: var(--font-body);
		font-size: var(--text-xs);
		font-weight: var(--weight-bold);
		letter-spacing: 0.06em;
		text-transform: uppercase;
		color: var(--color-text-muted);
	}

	.panel :global(* + h2) {
		margin-top: var(--space-5);
	}

	@media (max-width: 64rem) {
		.level {
			height: auto;
		}

		.level :global(.resize-handle) {
			display: none;
		}

		.columns {
			flex: none;
			grid-template-columns: minmax(0, 1fr);
			grid-template-rows: none;
			gap: var(--space-4);
		}

		.workspace.mode-both {
			grid-template-columns: minmax(0, 1fr);
		}

		.editor-slot {
			min-height: 20rem;
		}

		.panel,
		.context-slot {
			max-height: 24rem;
		}
	}
</style>
