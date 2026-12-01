<script lang="ts">
	import { onMount } from 'svelte';
	import RichText from '$lib/components/RichText.svelte';
	import { parseRichText } from '$lib/richText/parse';
	import { dialogueLines } from '$lib/richText/dialogue';
	import { createDialogueSequence, type DialogueState } from '$lib/levels/dialogueSequence';
	import { initializeMotion, motion } from '$lib/motion';

	let {
		goal,
		description,
		presenting = $bindable(false),
		onfinish
	}: {
		goal: string;
		description: string;
		presenting?: boolean;
		onfinish?: () => void;
	} = $props();
	const lines = $derived(dialogueLines(parseRichText(goal), parseRichText(description)));
	let playback = $state<DialogueState>({ index: 0, phase: 'done', paused: false });
	const line = $derived(lines[playback.index]);
	let panel = $state<HTMLElement>();
	let sequence: ReturnType<typeof createDialogueSequence> | undefined;

	onMount(() => {
		initializeMotion();
		sequence = createDialogueSequence(
			lines.map((line) => line.duration),
			(next) => {
				const restoreFocus = next.phase === 'done' && panel?.contains(document.activeElement);
				playback = next;
				presenting = next.phase === 'typing' || next.phase === 'reading';
				if (restoreFocus) onfinish?.();
			}
		);
		let first = true;
		const unsubscribe = motion.subscribe(({ enabled }) => {
			if (!enabled) sequence?.finish();
			else if (first) sequence?.start();
			first = false;
		});
		return () => {
			unsubscribe();
			sequence?.destroy();
		};
	});
</script>

{#if playback.phase !== 'done' && line}
	<section
		class="dialogue"
		class:fading={playback.phase === 'fading'}
		class:paused={playback.paused}
		bind:this={panel}
		aria-label="Level introduction"
		data-presenting={presenting}
	>
		<div class="dialogue-header">
			<p class="speaker"><span aria-hidden="true">✦</span> {line.label}</p>
			<span class="position" aria-hidden="true">{playback.index + 1} / {lines.length}</span>
		</div>
		<!-- Full accessible rich text stays in the left panel. This copy is visual only. -->
		<div class="dialogue-text" aria-hidden="true">
			{#key playback.index}
				<div class:typing={playback.phase === 'typing'}>
					<!-- prettier-ignore -->
					{#each line.units as unit, index (index)}{#if unit.kind === 'character'}<span class="reveal" style:--reveal-delay={`${unit.delay}ms`}>{unit.text}</span>{:else if (unit.segment.kind === 'code' && unit.segment.block) || (unit.segment.kind === 'math' && unit.segment.display)}<div class="reveal" style:--reveal-delay={`${unit.delay}ms`}><RichText segments={[unit.segment]} /></div>{:else}<span class="reveal" style:--reveal-delay={`${unit.delay}ms`}><RichText segments={[unit.segment]} /></span>{/if}{/each}
				</div>
			{/key}
		</div>
		<div class="dialogue-footer">
			<p class="hint">{playback.paused ? 'Paused' : 'Goal first. Description next.'}</p>
			<div class="controls">
				<button
					class="button small ghost"
					type="button"
					onclick={() => sequence?.togglePause()}
					aria-disabled={playback.phase === 'fading'}>{playback.paused ? 'Resume' : 'Pause'}</button
				>
				<button
					class="button small"
					type="button"
					onclick={() => sequence?.advance()}
					aria-disabled={playback.phase === 'fading'}
					>{playback.phase === 'typing' ? 'Show line' : 'Next'}
					<span aria-hidden="true">▾</span></button
				>
				<button
					class="button small ghost"
					type="button"
					onclick={() => sequence?.skip()}
					aria-disabled={playback.phase === 'fading'}>Skip intro</button
				>
			</div>
		</div>
	</section>
{/if}

<style>
	.dialogue {
		position: fixed;
		z-index: 30;
		inset-inline: var(--page-gutter);
		bottom: max(var(--space-4), env(safe-area-inset-bottom));
		width: auto;
		max-width: calc(var(--page-width) - 2 * var(--page-gutter));
		margin-inline: auto;
		padding: var(--space-4) var(--space-5);
		border: var(--border-width) solid var(--color-border);
		background: var(--color-surface);
		color: var(--color-text);
		box-shadow: var(--shadow-pixel);
	}
	.dialogue-header,
	.dialogue-footer,
	.controls {
		display: flex;
		align-items: center;
		gap: var(--space-2);
	}
	.dialogue-header,
	.dialogue-footer {
		justify-content: space-between;
	}
	.speaker {
		margin: 0;
		font-weight: var(--weight-bold);
	}
	.speaker span {
		color: var(--color-brand);
		margin-right: var(--space-2);
	}
	.position,
	.hint {
		font-size: var(--text-xs);
		color: var(--color-text-muted);
	}
	.hint {
		margin: 0;
	}
	.dialogue-text {
		min-height: 4.5rem;
		max-height: 30dvh;
		overflow: auto;
		margin-block: var(--space-3);
		white-space: pre-wrap;
		overflow-wrap: anywhere;
		font-family: var(--font-reading);
		font-size: var(--text-lg);
	}
	.controls {
		flex-wrap: wrap;
	}
	@media (prefers-reduced-motion: no-preference) {
		.typing .reveal {
			animation: dialogue-letter 1ms step-end var(--reveal-delay) both;
		}
		.paused .reveal {
			animation-play-state: paused;
		}
		.fading {
			animation: dialogue-away 260ms ease-out both;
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
	@keyframes dialogue-away {
		from {
			opacity: 1;
			transform: translateY(0);
		}
		to {
			opacity: 0;
			transform: translateY(8px);
		}
	}
	@media (max-width: 40rem) {
		.dialogue {
			padding: var(--space-3);
		}
		.dialogue-footer {
			align-items: flex-start;
			flex-direction: column;
		}
	}
</style>
