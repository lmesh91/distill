<script lang="ts">
	import { tick } from 'svelte';
	import PixelIcon from './PixelIcon.svelte';
	import LeanEditor from './LeanEditor.svelte';
	import LeanResults from './LeanResults.svelte';
	import RichCode from './RichCode.svelte';
	import RichText from './RichText.svelte';
	import type { Diagnostic, LineTranslation } from '$lib/lean/client';

	const examples = [
		{
			name: 'A simple implication',
			file: 'implication.lean',
			code: 'import Distill\n\nexample (p : Prop) : p → p := by\n  intro hp\n  exact hp\n',
			english: ['Suppose p holds, and call this assumption hp.', 'The result follows from hp.']
		},
		{
			name: 'Build a conjunction',
			file: 'conjunction.lean',
			code: 'import Distill\n\nexample (p q : Prop) (hp : p) (hq : q) : p ∧ q := by\n  constructor\n  · exact hp\n  · exact hq\n',
			english: [
				'To prove p ∧ q, prove each part separately.',
				'The first part follows from hp.',
				'The second part follows from hq.'
			]
		},
		{
			name: 'Swap the order',
			file: 'and_swap.lean',
			code: 'import Distill\n\nexample (p q : Prop) : p ∧ q → q ∧ p := by\n  intro h\n  cases h with\n  | intro hp hq =>\n    constructor\n    · exact hq\n    · exact hp\n',
			english: [
				'Suppose p ∧ q holds, and call this assumption h.',
				'Split h into a proof hp of p and a proof hq of q.',
				'To prove q ∧ p, prove each part separately.',
				'Use hq for q, then hp for p.'
			]
		}
	];
	const id = $props.id();
	let selected = $state(0);
	let code = $state(examples[0].code);
	let active = $state(false);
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
	async function start() {
		status = 'Connecting…';
		lines = [];
		diagnostics = [];
		active = true;
		session += 1;
		await tick();
		editor?.goTo(3);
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
			{#if active}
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
			{:else}
				<div class="pane-heading">
					<span>Lean proof</span><span class="file-name">{examples[selected].file}</span>
				</div>
				<div class="code-preview"><RichCode {code} lang="lean" block={true} /></div>
				<div class="activate">
					<button type="button" onclick={start}
						>Edit this proof <PixelIcon name="arrow-up-right" size={16} /></button
					><span>Make a change. See what it means.</span>
				</div>
			{/if}
		</div>
		<section class="english-pane" aria-labelledby={`${id}-english`}>
			<div class="pane-heading">
				<h3 id={`${id}-english`}>In plain English</h3>
				<span class="output-kind">{active ? 'Live translation' : 'Example translation'}</span>
			</div>
			<div class="english-content" aria-busy={active && status !== 'Done' && !offline}>
				{#if !active}
					<ol>
						{#each examples[selected].english as line (line)}<li>{line}</li>{/each}
					</ol>
				{:else if offline}
					<p class="empty">The live translator couldn’t connect. Your proof is still here.</p>
					<button type="button" class="retry" onclick={start}>Reconnect</button>
				{:else if lines === null}
					<p class="empty">
						We couldn’t translate this proof yet. Check the Lean feedback below and keep <code
							>import Distill</code
						> at the top.
					</p>
				{:else if lines.length}
					<ol>
						{#each lines as { line, english }, index (index)}<li>
								<button
									class="line-link"
									type="button"
									onclick={() => editor?.goTo(line)}
									aria-label={`Go to Lean line ${line + 1}`}>{line + 1}</button
								><span><RichText parts={english} /></span>
							</li>{/each}
					</ol>
				{:else}
					<p class="empty">
						{status === 'Done'
							? 'Write a proof to see its English translation here.'
							: 'Reading your proof…'}
					</p>
				{/if}
			</div>
			<div class="feedback">
				{#if active && !offline}<LeanResults
						{status}
						{diagnostics}
						onselect={(line, character) => editor?.goTo(line, character)}
					/>{:else}<span class="preview-note"
						>{offline ? 'Live connection unavailable' : 'A little logic goes a long way.'}</span
					>{/if}
			</div>
		</section>
	</div>
	<div class="workspace-footer">
		<span><span aria-hidden="true">↔</span> Lean on the left. Understanding on the right.</span
		><span>Free to explore · Nothing saved or scored</span>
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
	.pane-heading,
	.workspace-footer {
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
	.output-kind,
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
	.code-pane {
		min-inline-size: 0;
		--lean-editor-height: 280px;
	}
	.code-pane :global(.lean-editor) {
		border: 0;
		border-radius: 0;
		min-block-size: 330px;
	}
	.code-pane :global(.title-bar) {
		min-block-size: 49px;
		border-bottom-width: 1px;
		background: var(--color-surface);
		padding-inline: 1.25rem;
	}
	.code-pane :global(.cm-scroller) {
		font-size: 0.82rem !important;
	}
	.pane-heading {
		min-block-size: 49px;
		padding: 0.85rem 1.25rem;
		border-bottom: 1px solid var(--color-border-subtle);
		font-size: 0.8rem;
		font-weight: 650;
	}
	.file-name,
	.output-kind {
		margin-inline-start: auto;
		font-weight: 400;
	}
	.code-preview {
		min-block-size: 208px;
		padding: 1rem 0.5rem;
		font-size: 0.82rem;
	}
	.code-preview :global(pre) {
		background: transparent;
	}
	.activate {
		display: flex;
		flex-wrap: wrap;
		align-items: center;
		gap: 0.75rem;
		padding: 0.75rem 1.25rem 1.25rem;
	}
	.activate button,
	.retry {
		padding: 0.6rem 0.9rem;
		background: var(--color-ink);
		color: var(--color-page);
		border: 1px solid var(--color-ink);
		border-radius: 6px;
		cursor: pointer;
		font-size: 0.8rem;
	}
	.activate > span {
		color: var(--color-text-muted);
		font-size: 0.7rem;
	}
	.english-pane {
		min-inline-size: 0;
		display: flex;
		flex-direction: column;
		border-inline-start: 1px solid var(--color-border-subtle);
	}
	h3 {
		margin: 0;
		font: inherit;
	}
	.english-content {
		flex: 1;
		padding: 1.5rem;
		min-block-size: 235px;
	}
	ol {
		display: grid;
		gap: 1rem;
		margin: 0;
		padding-inline-start: 1.2rem;
		font-family: var(--font-reading);
		font-size: 1.12rem;
		line-height: 1.6;
	}
	li {
		padding-inline-start: 0.25rem;
	}
	li::marker {
		color: var(--color-brand);
		font: 0.75rem var(--font-mono);
	}
	li:has(.line-link) {
		display: flex;
		gap: 0.75rem;
		align-items: baseline;
		margin-inline-start: -1.2rem;
	}
	.line-link {
		flex: none;
		padding: 0;
		border: 0;
		color: var(--color-brand);
		background: transparent;
		font: 0.7rem var(--font-mono);
		cursor: pointer;
	}
	.empty {
		color: var(--color-text-muted);
		font-family: var(--font-reading);
	}
	.feedback {
		padding: 1rem 1.5rem;
		border-top: 1px solid var(--color-border-subtle);
	}
	.preview-note {
		font-size: 0.75rem;
		color: var(--color-text-muted);
	}
	.workspace-footer {
		justify-content: space-between;
		padding: 0.85rem 1.25rem;
		border-top: 1px solid var(--color-border-subtle);
		color: var(--color-text-muted);
		font-size: 0.65rem;
	}
	@container playground (max-width: 42rem) {
		.panes {
			grid-template-columns: minmax(0, 1fr);
		}
		.english-pane {
			border-inline-start: 0;
			border-top: 1px solid var(--color-border-subtle);
		}
		.browser-arrows {
			gap: 0.65rem;
		}
		.browser-toolbar {
			gap: 0.75rem;
		}
		.reset {
			display: inline-flex;
			align-items: center;
			gap: 0.5rem;
			margin-inline-start: 0;
		}
	}
</style>
