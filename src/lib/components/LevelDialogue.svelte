<script lang="ts">
	import { onMount } from 'svelte';
	import RichText from '$lib/components/RichText.svelte';
	import { parseRichText } from '$lib/richText/parse';
	import { dialogueTimeline } from '$lib/richText/dialogue';

	let { text, label }: { text: string; label: string } = $props();
	const timeline = $derived(dialogueTimeline(parseRichText(text)));
	let shown = $state(false);
	let playing = $state(false);

	onMount(() => {
		const preference = window.matchMedia('(prefers-reduced-motion: no-preference)');
		playing = preference.matches && timeline.units.length > 0;
		const finish = () => {
			shown = true;
			playing = false;
		};
		const onPreferenceChange = () => {
			if (!preference.matches) finish();
		};
		if (!playing) finish();
		const timer = window.setTimeout(finish, timeline.duration + 20);
		preference.addEventListener('change', onPreferenceChange);
		return () => {
			window.clearTimeout(timer);
			preference.removeEventListener('change', onPreferenceChange);
		};
	});

	function showAll() {
		shown = true;
		playing = false;
	}
</script>

<div class="dialogue" class:typing={!shown}>
	<div class="dialogue-line">
		<span class="speaker" aria-hidden="true">✦</span>
		<!-- Screen readers get complete rich text once, rather than separate letters. -->
		<div class="reader-text"><RichText {text} /></div>
		<div class="dialogue-text" aria-hidden="true">
			<!-- prettier-ignore -->
			{#each timeline.units as unit, index (index)}{#if unit.kind === 'character'}<span class="reveal" style:--reveal-delay={`${unit.delay}ms`}>{unit.text}</span>{:else if (unit.segment.kind === 'code' && unit.segment.block) || (unit.segment.kind === 'math' && unit.segment.display)}<div class="reveal" style:--reveal-delay={`${unit.delay}ms`}><RichText segments={[unit.segment]} /></div>{:else}<span class="reveal" style:--reveal-delay={`${unit.delay}ms`}><RichText segments={[unit.segment]} /></span>{/if}{/each}
		</div>
	</div>
	<div class="dialogue-footer">
		<button
			type="button"
			aria-label={`Show full ${label}`}
			aria-disabled={!playing}
			onclick={showAll}
		>
			{playing ? 'Show all' : 'Text shown'} <span aria-hidden="true">▾</span>
		</button>
	</div>
</div>

<style>
	.dialogue {
		margin: var(--space-3) 0 var(--space-5);
		padding: var(--space-3);
		border: var(--border-width) solid var(--color-border);
		border-radius: 0;
		background: var(--color-surface);
		color: var(--color-text);
		box-shadow: var(--shadow-pixel-sm);
	}

	.dialogue-line {
		display: grid;
		grid-template-columns: auto minmax(0, 1fr);
		gap: var(--space-2);
	}

	.speaker {
		color: var(--color-brand);
		font-family: var(--font-mono);
		line-height: var(--leading-normal);
	}

	.reader-text {
		position: absolute;
		width: 1px;
		height: 1px;
		padding: 0;
		margin: -1px;
		overflow: hidden;
		clip-path: inset(50%);
		white-space: pre-wrap;
	}

	.dialogue-text {
		min-width: 0;
		white-space: pre-wrap;
		overflow-wrap: anywhere;
	}

	.dialogue-footer {
		display: flex;
		justify-content: flex-end;
		margin-top: var(--space-2);
	}

	button {
		padding: var(--space-1) var(--space-2);
		border: 1px solid var(--color-border-subtle);
		border-radius: var(--radius-sm);
		background: var(--color-surface-sunken);
		color: var(--color-text-muted);
		font: inherit;
		font-family: var(--font-body);
		font-size: var(--text-xs);
		cursor: pointer;
	}

	button[aria-disabled='true'] {
		cursor: default;
	}

	button:not([aria-disabled='true']):hover {
		border-color: var(--color-border);
		color: var(--color-text);
	}

	button:focus-visible {
		outline: var(--border-width) solid var(--color-focus);
		outline-offset: 3px;
	}

	@media (prefers-reduced-motion: no-preference) {
		.typing .reveal {
			animation: dialogue-letter 1ms step-end var(--reveal-delay) both;
		}
	}

	@keyframes dialogue-letter {
		from {
			opacity: 0;
		}
		to {
			opacity: 1;
		}
	}
</style>
