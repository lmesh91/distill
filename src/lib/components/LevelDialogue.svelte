<script lang="ts">
	import { onMount } from 'svelte';
	import RichText from '$lib/components/RichText.svelte';
	import type { DialogueLine } from '$lib/richText/dialogue';
	import { createDialogueSequence, type DialogueState } from '$lib/levels/dialogueSequence';
	import { initializeMotion, motion } from '$lib/motion';

	let {
		lines,
		presenting = $bindable(false),
		onfinish
	}: {
		lines: DialogueLine[];
		presenting?: boolean;
		onfinish?: () => void;
	} = $props();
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
	<div
		class="dialogue-backdrop"
		class:fading={playback.phase === 'fading'}
		aria-hidden="true"
	></div>
	<section
		class="dialogue"
		class:fading={playback.phase === 'fading'}
		class:paused={playback.paused}
		bind:this={panel}
		aria-label="Level introduction"
		data-presenting={presenting}
	>
		<span class="rune-crest" aria-hidden="true">◇ ✧ ◇</span>
		<div class="dialogue-header">
			<p class="speaker"><span aria-hidden="true">✦</span> {line.label}</p>
			<span class="position" aria-hidden="true">{playback.index + 1} / {lines.length}</span>
		</div>
		<!-- Full accessible rich text stays in the left panel. This copy is visual only. -->
		<div class="dialogue-text" aria-hidden="true">
			{#key playback.index}
				<div
					class="spoken-line"
					class:numbered={line.number !== undefined}
					class:typing={playback.phase === 'typing'}
				>
					{#if line.number !== undefined}<span class="line-number">{line.number}.</span>{/if}
					<div>
						<!-- prettier-ignore -->
						{#each line.units as unit, index (index)}{#if unit.kind === 'character'}<span class="reveal" style:--reveal-delay={`${unit.delay}ms`}>{unit.text}</span>{:else if (unit.segment.kind === 'code' && unit.segment.block) || (unit.segment.kind === 'math' && unit.segment.display)}<div class="reveal" style:--reveal-delay={`${unit.delay}ms`}><RichText segments={[unit.segment]} /></div>{:else}<span class="reveal" style:--reveal-delay={`${unit.delay}ms`}><RichText segments={[unit.segment]} /></span>{/if}{/each}
					</div>
				</div>
			{/key}
		</div>
		<div class="dialogue-footer">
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
	.dialogue-backdrop {
		position: fixed;
		inset: 0;
		z-index: 29;
		pointer-events: none;
		background: var(--color-dialogue-backdrop);
		/* The translucent shade remains useful when backdrop blur is unsupported. */
		backdrop-filter: blur(1.5px);
		-webkit-backdrop-filter: blur(1.5px);
	}
	.dialogue {
		position: fixed;
		z-index: 30;
		inset-inline: var(--page-gutter);
		bottom: max(var(--space-4), env(safe-area-inset-bottom));
		width: auto;
		max-width: 50rem;
		margin-inline: auto;
		padding: var(--space-3) var(--space-4);
		border: 3px solid var(--color-border);
		background: var(--color-dialogue-surface);
		color: var(--color-text);
		box-shadow:
			0 0 0 2px var(--color-dialogue-surface),
			4px 4px 0 var(--color-shadow),
			0 0 24px var(--color-dialogue-glow);
	}
	.dialogue::before {
		content: '';
		position: absolute;
		inset: 5px;
		border: 1px solid var(--color-code-keyword);
		pointer-events: none;
	}
	.rune-crest {
		position: absolute;
		top: -13px;
		left: 50%;
		transform: translateX(-50%);
		padding-inline: var(--space-3);
		background: var(--color-dialogue-surface);
		color: var(--color-code-number);
		font-family: var(--font-mono);
		font-size: var(--text-sm);
		line-height: 1;
		pointer-events: none;
	}
	.spoken-line {
		white-space: normal;
	}
	.spoken-line > div {
		white-space: pre-wrap;
	}
	.spoken-line.numbered {
		display: grid;
		grid-template-columns: max-content minmax(0, 1fr);
		gap: var(--space-3);
	}
	.line-number {
		color: var(--color-code-number);
		font-variant-numeric: tabular-nums;
	}
	.dialogue-header,
	.dialogue-footer,
	.controls {
		display: flex;
		align-items: center;
		gap: var(--space-2);
	}
	.dialogue-header {
		justify-content: space-between;
	}
	.dialogue-footer {
		justify-content: flex-end;
	}
	.speaker {
		margin: 0;
		font-family: var(--font-mono);
		font-size: var(--text-xs);
		font-weight: var(--weight-regular);
		letter-spacing: 0.08em;
		text-transform: uppercase;
		color: var(--color-code-keyword);
	}
	.speaker span {
		color: var(--color-code-number);
		margin-right: var(--space-2);
	}
	.position {
		font-size: var(--text-xs);
		color: var(--color-text-muted);
	}
	.dialogue-text {
		min-height: 3rem;
		max-height: 24dvh;
		overflow: auto;
		margin-block: var(--space-2);
		white-space: pre-wrap;
		overflow-wrap: anywhere;
		font-family: var(--font-mono);
		font-size: var(--text-code);
		line-height: var(--leading-code);
	}
	.controls {
		flex-wrap: wrap;
	}
	.controls :global(.button) {
		padding: var(--space-1) var(--space-2);
		font-size: var(--text-xs);
		font-family: var(--font-mono);
		border: 1px solid var(--color-code-keyword);
		border-radius: 0;
		background: var(--color-surface-sunken);
		color: var(--color-text);
		box-shadow: var(--shadow-pixel-sm);
	}
	.controls :global(.button:hover) {
		border-color: var(--color-border);
		background: var(--color-brand-soft);
		color: var(--color-text);
	}
	@media (prefers-reduced-motion: no-preference) {
		.dialogue-backdrop {
			animation: backdrop-appear 160ms ease-out both;
		}
		.dialogue-backdrop.fading {
			animation: backdrop-away 260ms ease-out both;
		}
		.spoken-line {
			animation: dialogue-breathe 2.8s ease-in-out infinite;
		}
		.paused .spoken-line {
			animation-play-state: paused;
		}
		.typing .reveal {
			animation: dialogue-letter 1ms step-end var(--reveal-delay) both;
		}
		.paused .reveal {
			animation-play-state: paused;
		}
		.dialogue.fading {
			animation: dialogue-away 260ms ease-out both;
		}
	}
	@keyframes backdrop-appear {
		from {
			opacity: 0;
		}
		to {
			opacity: 1;
		}
	}
	@keyframes backdrop-away {
		from {
			opacity: 1;
		}
		to {
			opacity: 0;
		}
	}
	/* A tiny, slow tremble in the words; the box and controls stay still. */
	@keyframes dialogue-breathe {
		0%,
		100% {
			transform: translate(0, 0);
		}
		20% {
			transform: translate(-0.4px, -0.7px);
		}
		42% {
			transform: translate(0.4px, -1px);
		}
		62% {
			transform: translate(-0.3px, -0.4px);
		}
		80% {
			transform: translate(0.35px, 0.2px);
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
		.controls {
			justify-content: flex-end;
		}
	}
</style>
