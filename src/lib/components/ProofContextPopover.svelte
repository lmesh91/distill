<script module lang="ts">
	export interface ContextHoverRequest {
		line: number;
		character: number;
		phase: 'before' | 'after';
		anchorRect: { top: number; bottom: number; left: number; right: number };
	}
</script>

<script lang="ts">
	import ProofContext from '$lib/components/ProofContext.svelte';
	import type { AtomInfo, AtomKind, GoalAtResult } from '$lib/lean/client';
	import type { TheoremLevelRef } from '$lib/server/levelTheorems';

	let {
		open = false,
		anchorRect = null,
		goalAt = null,
		loading = false,
		initialPhase = 'after',
		onenter,
		onleave,
		onclose,
		resolveAtom,
		theoremLevels
	}: {
		open?: boolean;
		anchorRect?: { top: number; bottom: number; left: number; right: number } | null;
		goalAt?: GoalAtResult | null;
		loading?: boolean;
		initialPhase?: 'before' | 'after';
		onenter?: () => void;
		onleave?: () => void;
		onclose?: () => void;
		resolveAtom?: (kind: AtomKind, leanName: string, title: string) => Promise<AtomInfo | null>;
		theoremLevels?: Record<string, TheoremLevelRef>;
	} = $props();

	const position = $derived.by(() => {
		if (!anchorRect || typeof window === 'undefined') {
			return { top: 0, left: 0 };
		}
		const popWidth = Math.min(520, window.innerWidth - 24);
		const estimatedHeight = 240;
		const spaceBelow = window.innerHeight - anchorRect.bottom - 12;
		const top =
			spaceBelow >= estimatedHeight || spaceBelow >= anchorRect.top
				? Math.min(anchorRect.bottom + 6, window.innerHeight - 80)
				: Math.max(12, anchorRect.top - estimatedHeight - 6);
		const center = (anchorRect.left + anchorRect.right) / 2;
		const left = Math.max(12, Math.min(center - popWidth / 2, window.innerWidth - popWidth - 12));
		return { top, left };
	});
</script>

<svelte:window
	onkeydown={(e) => {
		if (open && e.key === 'Escape') onclose?.();
	}}
/>

{#if open && anchorRect}
	<div
		class="context-popover"
		role="dialog"
		aria-label="Proof context"
		style:top={`${position.top}px`}
		style:left={`${position.left}px`}
		onmouseenter={() => onenter?.()}
		onmouseleave={() => onleave?.()}
	>
		<ProofContext
			{goalAt}
			{loading}
			{initialPhase}
			compact={true}
			showHeader={false}
			{resolveAtom}
			{theoremLevels}
		/>
	</div>
{/if}

<style>
	.context-popover {
		position: fixed;
		z-index: 950;
		width: min(32.5rem, calc(100vw - 24px));
		max-height: min(24rem, calc(100vh - 24px));
		display: flex;
		flex-direction: column;
		overflow: hidden;
		border: var(--border-width, 2px) solid var(--color-border);
		border-radius: var(--radius);
		background: var(--color-surface);
		color: var(--color-text);
		box-shadow: 0 12px 32px rgba(0, 0, 0, 0.16);
	}
</style>
