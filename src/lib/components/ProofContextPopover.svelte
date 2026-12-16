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
	import type { AtomInfo, AtomKind, Diagnostic, GoalAtResult } from '$lib/lean/client';
	import type { TheoremLevelRef } from '$lib/server/levelTheorems';

	let {
		open = false,
		anchorRect = null,
		goalAt = null,
		loading = false,
		initialPhase = 'after',
		diagnostics = [],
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
		diagnostics?: Diagnostic[];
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
		const estimatedHeight = 280;
		const spaceBelow = window.innerHeight - anchorRect.bottom - 12;
		const top =
			spaceBelow >= estimatedHeight || spaceBelow >= anchorRect.top
				? Math.min(anchorRect.bottom + 6, window.innerHeight - 80)
				: Math.max(12, anchorRect.top - estimatedHeight - 6);
		const center = (anchorRect.left + anchorRect.right) / 2;
		const left = Math.max(12, Math.min(center - popWidth / 2, window.innerWidth - popWidth - 12));
		return { top, left };
	});

	function severityLabel(severity: number): { label: string; kind: string } {
		if (severity === 1) return { label: 'Error', kind: 'error' };
		if (severity === 2) return { label: 'Warning', kind: 'warning' };
		return { label: 'Info', kind: 'info' };
	}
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
		aria-label="Proof context and diagnostics"
		style:top={`${position.top}px`}
		style:left={`${position.left}px`}
		onmouseenter={() => onenter?.()}
		onmouseleave={() => onleave?.()}
	>
		{#if diagnostics.length > 0}
			<div class="popover-diagnostics" role="region" aria-label="Line diagnostics">
				{#each diagnostics as diag, i (i)}
					{@const sev = severityLabel(diag.severity)}
					<div class="diag-row diag-{sev.kind}">
						<span class="diag-badge">{sev.label}</span>
						<span class="diag-msg">{diag.message}</span>
					</div>
				{/each}
			</div>
		{/if}

		<ProofContext
			{goalAt}
			{loading}
			{initialPhase}
			compact={true}
			heading="Proof context"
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

	.popover-diagnostics {
		flex: none;
		max-height: 7rem;
		overflow-y: auto;
		padding: 6px 10px;
		border-bottom: 1px solid var(--color-border-subtle);
		background: var(--color-surface-sunken);
		display: flex;
		flex-direction: column;
		gap: 4px;
	}

	.diag-row {
		display: flex;
		align-items: baseline;
		gap: 6px;
		font-family: var(--font-body);
		font-size: var(--text-xs);
		line-height: 1.4;
	}

	.diag-badge {
		flex: none;
		padding: 1px 6px;
		border-radius: 999px;
		font-size: 0.66rem;
		font-weight: var(--weight-bold);
		text-transform: uppercase;
		letter-spacing: 0.04em;
	}

	.diag-error .diag-badge {
		background: var(--color-error-soft);
		color: var(--color-error);
	}

	.diag-warning .diag-badge {
		background: var(--color-warning-soft);
		color: var(--color-warning);
	}

	.diag-info .diag-badge {
		background: var(--color-brand-soft);
		color: var(--color-brand);
	}

	.diag-msg {
		min-width: 0;
		font-family: var(--font-mono);
		font-size: 0.74rem;
		white-space: pre-wrap;
		overflow-wrap: anywhere;
	}
</style>
