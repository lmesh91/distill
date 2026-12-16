<script lang="ts">
	import { onDestroy, type Snippet } from 'svelte';
	import { resolve } from '$app/paths';
	import RichText from '$lib/components/RichText.svelte';
	import type { AtomInfo, AtomKind } from '$lib/lean/client';
	import type { TheoremLevelRef } from '$lib/server/levelTheorems';

	let {
		atom,
		children,
		resolveAtom,
		theoremLevels
	}: {
		atom: AtomInfo;
		children: Snippet;
		resolveAtom?: (kind: AtomKind, leanName: string, title: string) => Promise<AtomInfo | null>;
		theoremLevels?: Record<string, TheoremLevelRef>;
	} = $props();

	let trigger = $state<HTMLSpanElement>();
	let open = $state(false);
	let loading = $state(false);
	let resolved = $state<AtomInfo | null>(null);
	let closeTimer: ReturnType<typeof setTimeout> | undefined;
	let pos = $state<{ top: number; left: number; above: boolean }>({
		top: 0,
		left: 0,
		above: false
	});

	$effect(() => {
		void atom;
		resolved = null;
		loading = false;
	});

	onDestroy(() => clearTimeout(closeTimer));

	const info = $derived(resolved ?? atom);

	const levelRef = $derived.by((): TheoremLevelRef | null => {
		if (!theoremLevels || !info.leanName) return null;
		if (theoremLevels[info.leanName]) return theoremLevels[info.leanName];
		const suffix = info.leanName.split('.').pop();
		if (suffix) {
			for (const [key, ref] of Object.entries(theoremLevels)) {
				if (key === suffix || key.endsWith(`.${suffix}`)) return ref;
			}
		}
		return null;
	});

	const kindLabel: Record<AtomKind, string> = {
		definition: 'Definition',
		theorem: 'Theorem',
		tactic: 'Tactic',
		hypothesis: 'Hypothesis',
		variable: 'Variable'
	};

	function updatePosition() {
		if (!trigger) return;
		const rect = trigger.getBoundingClientRect();
		const cardWidth = 340;
		const margin = 12;
		const left = Math.max(margin, Math.min(rect.left, window.innerWidth - cardWidth - margin));
		const spaceBelow = window.innerHeight - rect.bottom;
		const above = spaceBelow < 220 && rect.top > spaceBelow;
		const top = above ? rect.top - 8 : rect.bottom + 6;
		pos = { top, left, above };
	}

	async function ensureResolved() {
		if (resolved || loading || !resolveAtom || !atom.leanName) return;
		if (atom.summary && atom.leanSignature && atom.module) return;
		loading = true;
		try {
			const fresh = await resolveAtom(atom.kind, atom.leanName, atom.title);
			if (fresh) {
				resolved = {
					...atom,
					...fresh,
					title: fresh.title || atom.title,
					summary: fresh.summary ?? atom.summary,
					leanSignature: fresh.leanSignature ?? atom.leanSignature,
					module: fresh.module ?? atom.module,
					sourceLine: fresh.sourceLine ?? atom.sourceLine,
					doc: fresh.doc ?? atom.doc
				};
			}
		} finally {
			loading = false;
		}
	}

	function openPopover() {
		clearTimeout(closeTimer);
		updatePosition();
		open = true;
		void ensureResolved();
	}

	function scheduleClose() {
		clearTimeout(closeTimer);
		closeTimer = setTimeout(() => {
			open = false;
		}, 140);
	}

	function cancelClose() {
		clearTimeout(closeTimer);
	}

	function toggle() {
		if (open) {
			open = false;
		} else {
			openPopover();
		}
	}

	function onkeydown(event: KeyboardEvent) {
		if (event.key === 'Escape' && open) {
			open = false;
			event.stopPropagation();
		} else if (event.key === 'Enter' || event.key === ' ') {
			event.preventDefault();
			toggle();
		}
	}
</script>

<!-- prettier-ignore -->
<span
	bind:this={trigger}
	class="atom atom-{atom.kind}"
	role="button"
	tabindex="0"
	aria-expanded={open}
	onmouseenter={openPopover}
	onmouseleave={scheduleClose}
	onfocus={openPopover}
	onblur={scheduleClose}
	onclick={(event) => {
		event.stopPropagation();
		toggle();
	}}
	{onkeydown}
>{@render children()}</span>{#if open}
	<div
		class="atom-popover"
		class:above={pos.above}
		role="tooltip"
		style:top={`${pos.top}px`}
		style:left={`${pos.left}px`}
		onmouseenter={cancelClose}
		onmouseleave={scheduleClose}
	>
		<div class="atom-header">
			<span class="atom-badge atom-badge-{info.kind}">{kindLabel[info.kind] ?? info.kind}</span>
			<span class="atom-title">{info.title || info.leanName}</span>
		</div>

		{#if info.summary}
			<div class="atom-summary">
				<RichText text={info.summary} />
			</div>
		{/if}

		{#if info.leanSignature}
			<pre class="atom-sig"><code>{info.leanSignature}</code></pre>
		{/if}

		{#if info.doc}
			<div class="atom-doc">
				<RichText text={info.doc} />
			</div>
		{/if}

		{#if loading}
			<p class="atom-loading">Loading details…</p>
		{/if}

		{#if info.module || levelRef}
			<div class="atom-footer">
				{#if info.module}
					<span class="atom-source">
						<code>{info.module}{info.sourceLine ? `:${info.sourceLine}` : ''}</code>
					</span>
				{/if}
				{#if levelRef}
					<a class="atom-level-link" href={resolve('/app/levels/[slug]', { slug: levelRef.slug })}>
						Proved in {levelRef.title} →
					</a>
				{/if}
			</div>
		{/if}
	</div>
{/if}

<style>
	.atom {
		cursor: help;
		border-bottom: 1.5px dotted var(--color-border);
		border-radius: 2px;
		padding: 0;
		transition:
			background-color 120ms ease,
			border-color 120ms ease;
	}

	.atom:has(:global(.katex)) {
		padding: 0 0.2em;
		border-bottom: none;
	}

	.atom:hover,
	.atom:focus-visible {
		background: var(--color-brand-soft);
		border-bottom-color: var(--color-brand);
		outline: none;
	}

	.atom-definition {
		border-bottom-color: var(--color-code-type, #2563eb);
	}

	.atom-theorem {
		border-bottom-color: var(--color-brand);
	}

	.atom-tactic {
		border-bottom-color: var(--color-code-keyword, #7c3aed);
	}

	.atom-hypothesis,
	.atom-variable {
		border-bottom-color: var(--color-text-muted);
	}

	.atom-popover {
		position: fixed;
		z-index: 80;
		width: min(340px, calc(100vw - 24px));
		padding: var(--space-3);
		border: var(--border-width) solid var(--color-border);
		border-radius: var(--radius);
		background: var(--color-surface);
		color: var(--color-text);
		box-shadow: var(--shadow-popover, 0 8px 24px rgba(0, 0, 0, 0.16));
		font-family: var(--font-body);
		font-size: var(--text-sm);
		line-height: 1.45;
		text-align: left;
	}

	.atom-popover.above {
		transform: translateY(-100%);
	}

	.atom-header {
		display: flex;
		align-items: baseline;
		gap: var(--space-2);
		margin-bottom: var(--space-2);
	}

	.atom-badge {
		flex: none;
		padding: 1px 6px;
		border-radius: 999px;
		font-size: 0.7rem;
		font-weight: var(--weight-bold);
		letter-spacing: 0.04em;
		text-transform: uppercase;
		background: var(--color-surface-sunken);
		color: var(--color-text-muted);
		border: 1px solid var(--color-border-subtle);
	}

	.atom-badge-theorem {
		background: var(--color-brand-soft);
		color: var(--color-brand);
		border-color: transparent;
	}

	.atom-badge-definition {
		background: var(--color-highlight, var(--color-brand-soft));
		color: var(--color-on-highlight, #1b1b1f);
		border-color: transparent;
	}

	.atom-title {
		font-weight: var(--weight-bold);
		font-family: var(--font-mono);
		font-size: var(--text-xs);
		overflow-wrap: anywhere;
	}

	.atom-summary {
		margin-bottom: var(--space-2);
		font-family: var(--font-reading);
		font-size: var(--text-sm);
	}

	.atom-sig {
		margin: 0 0 var(--space-2);
		padding: var(--space-2);
		border-radius: calc(var(--radius) - 2px);
		background: var(--color-surface-sunken);
		font-family: var(--font-mono);
		font-size: var(--text-xs);
		white-space: pre-wrap;
		overflow-wrap: anywhere;
		max-height: 8rem;
		overflow-y: auto;
	}

	.atom-doc {
		margin: 0 0 var(--space-2);
		color: var(--color-text-muted);
		font-size: var(--text-xs);
		white-space: pre-wrap;
	}

	.atom-loading {
		margin: 0;
		color: var(--color-text-subtle);
		font-size: var(--text-xs);
		font-style: italic;
	}

	.atom-footer {
		display: flex;
		flex-direction: column;
		gap: var(--space-1);
		padding-top: var(--space-2);
		border-top: 1px solid var(--color-border-subtle);
		font-size: var(--text-xs);
	}

	.atom-source {
		color: var(--color-text-subtle);
		font-family: var(--font-mono);
		overflow-wrap: anywhere;
	}

	.atom-level-link {
		color: var(--color-brand);
		font-weight: var(--weight-bold);
		text-decoration: none;
	}

	.atom-level-link:hover {
		text-decoration: underline;
	}
</style>
