<script lang="ts">
	import PixelIcon from './PixelIcon.svelte';
	import LeanEditor from './LeanEditor.svelte';
	import LeanResults from './LeanResults.svelte';
	import RichText from './RichText.svelte';
	import type { Diagnostic, LineTranslation } from '$lib/lean/client';

	const examples = [
		{
			name: 'A simple implication',
			file: 'implication.lean',
			code: 'import Distill\n\nexample (p : Prop) : p → p := by\n  intro hp\n  exact hp\n'
		},
		{
			name: 'Build a conjunction',
			file: 'conjunction.lean',
			code: 'import Distill\n\nexample (p q : Prop) (hp : p) (hq : q) : p ∧ q := by\n  constructor\n  · exact hp\n  · exact hq\n'
		},
		{
			name: 'Swap the order',
			file: 'and_swap.lean',
			code: 'import Distill\n\nexample (p q : Prop) : p ∧ q → q ∧ p := by\n  intro h\n  cases h with\n  | intro hp hq =>\n    constructor\n    · exact hq\n    · exact hp\n'
		}
	];
	const id = $props.id();
	let selected = $state(0);
	let code = $state(examples[0].code);
	let session = $state(0);
	let editor = $state<LeanEditor>();
	let status = $state('Connecting…');
	let diagnostics = $state<Diagnostic[]>([]);
	let lines = $state<LineTranslation[] | null>([]);
	const offline = $derived(/Disconnected|Unable to connect|initialization failed/.test(status));

	function choose(index: number) {
		if (selected === index && code === examples[index].code) return;
		selected = index;
		code = examples[index].code;
		lines = [];
		diagnostics = [];
	}
	function reconnect() {
		status = 'Connecting…';
		lines = [];
		diagnostics = [];
		session += 1;
	}
</script>

<div class="playground">
	<div class="browser-chrome">
		<div class="tab-strip">
			<div class="browser-tab">
				<PixelIcon name="code" size={16} /><span>Proof playground</span><span class="tab-close"
					><PixelIcon name="close" size={12} /></span
				>
			</div>
			<span class="new-tab" aria-hidden="true"><PixelIcon name="plus" size={14} /></span>
		</div>
		<div class="browser-toolbar">
			<span class="browser-arrows" aria-hidden="true"
				><PixelIcon name="arrow-left" size={16} /><PixelIcon
					name="arrow-right"
					size={16}
				/><PixelIcon name="refresh" size={16} /></span
			>
			<div class="address">
				<PixelIcon name="lock" size={12} /><span>distill / playground</span>
			</div>
		</div>
	</div>
	<div class="example-bar">
		<label for={`${id}-example`}>Explore a proof</label>
		<select
			id={`${id}-example`}
			value={selected}
			onchange={(event) => choose(Number(event.currentTarget.value))}
		>
			{#each examples as example, index (example.file)}<option value={index}>{example.name}</option
				>{/each}
		</select>
		<button class="reset" type="button" onclick={() => choose(selected)}
			>Reset proof <PixelIcon name="refresh" size={14} /></button
		>
	</div>
	<div class="panes">
		<div class="code-pane">
			{#key session}
				<LeanEditor
					bind:this={editor}
					bind:value={code}
					onstatus={(next) => {
						status = next;
						if (next === 'Checking…') lines = [];
					}}
					ondiagnostics={(next) => (diagnostics = next)}
					ontranslation={(next) => (lines = next)}
				>
					{#snippet titleBar()}<span class="file-name">{examples[selected].file}</span>{/snippet}
				</LeanEditor>
			{/key}
		</div>
		<section class="english-pane" aria-labelledby={`${id}-english`}>
			<div class="pane-heading"><h2 id={`${id}-english`}>English translation</h2></div>
			<div class="english-content" aria-busy={status !== 'Done' && !offline}>
				{#if offline}
					<p class="empty">The live translator couldn’t connect. Your proof is still here.</p>
					<button type="button" class="retry" onclick={reconnect}>Reconnect</button>
				{:else if lines === null}
					<p class="empty">
						Check the Lean feedback below and keep <code>import Distill</code> at the top of your proof.
					</p>
				{:else if lines.length}
					<ol>
						{#each lines as { line, english }, index (index)}<li>
								<button
									class="line-link"
									type="button"
									onclick={() => editor?.goTo(line)}
									aria-label={`Go to Lean line ${line + 1}`}>{line + 1}</button
								>
								<span><RichText parts={english} /></span>
							</li>{/each}
					</ol>
				{:else}
					<p class="empty">
						{status === 'Done'
							? 'Write a proof to see its English translation.'
							: 'Reading your proof…'}
					</p>
				{/if}
			</div>
		</section>
	</div>
	<!-- svelte-ignore a11y_no_noninteractive_tabindex (Keyboard access to the scrollable diagnostics panel.) -->
	<div class="feedback" role="region" aria-label="Lean feedback" tabindex="0">
		{#if !offline}<LeanResults
				{status}
				{diagnostics}
				onselect={(line, character) => editor?.goTo(line, character)}
			/>{:else}<p class="empty">Live connection unavailable.</p>{/if}
	</div>
</div>

<style>
	.playground {
		container: playground / inline-size;
		border: 1px solid var(--color-border-subtle);
		border-radius: 16px;
		background: var(--color-surface);
		box-shadow: 0 24px 70px color-mix(in srgb, var(--color-ink) 9%, transparent);
	}
	.example-bar,
	.pane-heading {
		display: flex;
		align-items: center;
		flex-wrap: wrap;
		gap: 0.75rem;
	}
	.browser-chrome {
		border-radius: 16px 16px 0 0;
		background: var(--color-surface-sunken);
	}
	.tab-strip {
		display: flex;
		align-items: center;
		gap: 1rem;
		padding: 0.65rem 0.75rem 0;
		border-bottom: 1px solid var(--color-border-subtle);
	}
	.browser-tab {
		display: flex;
		align-items: center;
		gap: 0.65rem;
		flex: 0 1 16rem;
		min-inline-size: 0;
		padding: 0.7rem 0.9rem;
		margin-block-end: -1px;
		border: 1px solid var(--color-border-subtle);
		border-bottom-color: var(--color-surface);
		border-radius: 9px 9px 0 0;
		background: var(--color-surface);
		font-size: 0.75rem;
	}
	.browser-tab > span:not(.tab-close) {
		overflow: clip;
		white-space: nowrap;
	}
	.browser-tab > :global(svg) {
		color: var(--color-brand);
	}
	.tab-close {
		margin-inline-start: auto;
		color: var(--color-text-muted);
	}
	.new-tab {
		color: var(--color-text-muted);
	}
	.browser-toolbar {
		display: flex;
		align-items: center;
		gap: 1.1rem;
		padding: 0.65rem 1rem;
		background: var(--color-surface);
		border-bottom: 1px solid var(--color-border-subtle);
	}
	.browser-arrows {
		display: flex;
		align-items: center;
		gap: 1rem;
		color: var(--color-text-subtle);
	}
	.address {
		display: flex;
		align-items: center;
		gap: 0.65rem;
		flex: 1;
		min-inline-size: 0;
		padding: 0.45rem 0.75rem;
		border: 1px solid var(--color-border-subtle);
		border-radius: 6px;
		background: var(--color-surface-sunken);
		font: 0.7rem var(--font-mono);
		color: var(--color-text-muted);
	}
	.file-name {
		font-size: 0.7rem;
		color: var(--color-text-muted);
	}

	.example-bar {
		padding: 0.9rem 1.25rem;
		border-bottom: 1px solid var(--color-border-subtle);
	}
	label {
		font-size: 0.75rem;
		font-weight: 650;
	}
	select {
		max-inline-size: 100%;
		padding: 0.4rem 1.8rem 0.4rem 0.6rem;
		border: 1px solid var(--color-border-subtle);
		border-radius: 6px;
		background: var(--color-surface);
		font-size: 0.8rem;
	}
	.reset {
		display: inline-flex;
		align-items: center;
		gap: 0.5rem;
		margin-inline-start: auto;
		padding: 0.5rem;
		border: 0;
		background: transparent;
		cursor: pointer;
		font-size: 0.75rem;
		color: var(--color-text-muted);
	}
	.panes {
		display: grid;
		grid-template-columns: minmax(0, 1.1fr) minmax(0, 1fr);
	}
	.code-pane,
	.english-pane {
		min-inline-size: 0;
		block-size: 25rem;
	}
	.code-pane {
		display: flex;
		flex-direction: column;
		--lean-editor-height: 0px;
	}
	.code-pane :global(.lean-editor) {
		border: 0;
		border-radius: 0;
		block-size: 100%;
		min-block-size: 0;
	}
	.code-pane :global(.title-bar) {
		min-block-size: 49px;
		border-bottom-width: 1px;
		background: var(--color-surface);
		padding-inline: 1.25rem;
	}
	.code-pane :global(.cm-scroller) {
		font-size: 0.875rem !important;
		overscroll-behavior: contain;
	}
	.pane-heading {
		min-block-size: 49px;
		padding: 0.85rem 1.25rem;
		border-bottom: 1px solid var(--color-border-subtle);
		font-size: 0.875rem;
		font-weight: 650;
	}
	.file-name {
		margin-inline-start: auto;
		font-weight: 400;
	}
	.retry {
		padding: 0.6rem 0.9rem;
		background: var(--color-ink);
		color: var(--color-page);
		border: 1px solid var(--color-ink);
		border-radius: 6px;
		cursor: pointer;
		font-size: 0.875rem;
	}
	.english-pane {
		display: flex;
		flex-direction: column;
		border-inline-start: 1px solid var(--color-border-subtle);
	}
	h2 {
		margin: 0;
		font: inherit;
	}
	.english-content {
		flex: 1;
		min-block-size: 0;
		padding: 1.5rem;
		overflow: auto;
		overscroll-behavior: contain;
		scrollbar-gutter: stable;
	}
	ol {
		display: grid;
		gap: 1rem;
		margin: 0;
		padding: 0;
		list-style: none;
		font-family: var(--font-reading);
		font-size: 1.12rem;
		line-height: 1.6;
	}
	li {
		display: flex;
		gap: 0.75rem;
		align-items: baseline;
	}
	.line-link {
		flex: none;
		min-inline-size: 1.5rem;
		padding: 0.25rem;
		border: 0;
		color: var(--color-brand);
		background: transparent;
		font: 0.75rem var(--font-mono);
		cursor: pointer;
	}
	.empty {
		margin: 0 0 1rem;
		color: var(--color-text-muted);
		font-family: var(--font-reading);
	}
	.feedback {
		max-block-size: 12rem;
		padding: 1rem 1.25rem;
		border-top: 1px solid var(--color-border-subtle);
		overflow: auto;
		overscroll-behavior: contain;
		scrollbar-gutter: stable;
		border-radius: 0 0 16px 16px;
	}
	.feedback > .empty {
		margin: 0;
	}
	@container playground (max-width: 42rem) {
		.panes {
			grid-template-columns: minmax(0, 1fr);
		}
		.english-pane {
			border-inline-start: 0;
			border-top: 1px solid var(--color-border-subtle);
			block-size: 22rem;
		}
		.browser-arrows {
			gap: 0.65rem;
		}
		.browser-toolbar {
			gap: 0.75rem;
		}
		.reset {
			margin-inline-start: 0;
		}
	}
</style>
