<script lang="ts">
	// How to write a proof. `lean/Tests/Guide.lean` checks that every example here is verified.
	import guide from '$lib/guide.json';

	let {
		onopenexamples,
		onuse,
		onclose
	}: {
		/** Show the document with an example of everything. */
		onopenexamples: () => void;
		/** Write this example at the end of the document. */
		onuse: (example: string) => void;
		onclose: () => void;
	} = $props();
</script>

<div class="guide" role="dialog" aria-label="How to write a proof">
	<div class="head">
		<strong>How to write a proof</strong>
		<button type="button" class="examples" onclick={onopenexamples}>
			Open live examples document →
		</button>
		<button type="button" class="close" onclick={onclose} aria-label="Close guide">×</button>
	</div>
	<div class="guide-grid">
		{#each guide as part (part.title)}
			<section>
				<h4>{part.title}</h4>
				<p>{part.about}</p>
				<pre>{part.example}</pre>
				<button type="button" class="use" onclick={() => onuse(part.example)}>
					Add this to my document
				</button>
			</section>
		{/each}
	</div>
</div>

<style>
	.guide {
		position: relative;
		z-index: 20;
		max-height: 62vh;
		overflow-y: auto;
		background: var(--color-surface);
		border-bottom: 1px solid var(--color-border-subtle);
		padding: 12px 20px 14px;
		box-shadow: 0 6px 18px rgba(0, 0, 0, 0.06);
		font-size: var(--text-sm);
	}
	.head {
		display: flex;
		align-items: center;
		flex-wrap: wrap;
		gap: 12px;
		margin-bottom: 10px;
	}
	.close {
		margin-left: auto;
		border: none;
		background: transparent;
		font-size: 1.3rem;
		line-height: 1;
		cursor: pointer;
		color: var(--color-text-muted);
		padding: 4px 8px;
	}
	.examples,
	.use {
		border: 1px solid var(--color-accent, #1d4ed8);
		background: transparent;
		color: var(--color-accent, #1d4ed8);
		border-radius: 5px;
		padding: 4px 10px;
		font-size: 0.78rem;
		font-weight: 600;
		cursor: pointer;
	}
	.examples:hover,
	.use:hover {
		background: var(--color-accent, #1d4ed8);
		color: #fff;
	}
	:global([data-theme='dark']) .examples,
	:global([data-theme='dark']) .use {
		color: #93c5fd;
		border-color: #60a5fa;
	}
	.guide-grid {
		display: grid;
		grid-template-columns: repeat(3, minmax(0, 1fr));
		gap: 16px 24px;
	}
	section {
		display: flex;
		flex-direction: column;
		align-items: flex-start;
	}
	h4 {
		margin: 0 0 4px;
		font-size: var(--text-sm);
	}
	p {
		margin: 0 0 6px;
		color: var(--color-text-muted);
	}
	pre {
		align-self: stretch;
		margin: 0 0 8px;
		padding: 8px 10px;
		white-space: pre-wrap;
		font-family: var(--font-mono);
		font-size: 0.74rem;
		line-height: 1.5;
		background: var(--color-bg, transparent);
		border: 1px solid var(--color-border-subtle);
		border-radius: 5px;
	}
	.use {
		margin-top: auto;
	}
	@media (max-width: 1000px) {
		.guide-grid {
			grid-template-columns: repeat(2, minmax(0, 1fr));
		}
	}
	@media (max-width: 640px) {
		.guide-grid {
			grid-template-columns: minmax(0, 1fr);
		}
	}
</style>
