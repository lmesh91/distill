<script lang="ts">
	import { tick } from 'svelte';
	import RichText from '$lib/components/RichText.svelte';
	import { parseRichTextParts } from '$lib/richText/parse';

	/**
	 * Lightweight Desmos-inspired single-box inline English + LaTeX math input.
	 * Styled to match a normal English proof step with zero toolbar or suggestion clutter.
	 * Typing common LaTeX commands followed by Space outside `$...$` (e.g. `\in `, `\cap `)
	 * converts them into crisp Unicode math symbols on the fly, while `$...$` renders live via KaTeX.
	 */
	let {
		value = $bindable(''),
		placeholder = 'Write a proof step in English (e.g. If $x \\in A \\cap B$, then $x \\in A$.)',
		disabled = false,
		autofocus = false,
		ariaLabel = 'English proof step',
		onsubmit,
		oncancel
	}: {
		value?: string;
		placeholder?: string;
		disabled?: boolean;
		autofocus?: boolean;
		ariaLabel?: string;
		onsubmit?: (value: string) => void;
		oncancel?: () => void;
	} = $props();

	let inputEl = $state<HTMLInputElement>();

	const MATH_SHORTCUTS: Record<string, string> = {
		'\\in': '∈',
		'\\notin': '∉',
		'\\subseteq': '⊆',
		'\\subset': '⊂',
		'\\cap': '∩',
		'\\cup': '∪',
		'\\inter': '∩',
		'\\union': '∪',
		'\\forall': '∀',
		'\\exists': '∃',
		'\\land': '∧',
		'\\and': '∧',
		'\\lor': '∨',
		'\\or': '∨',
		'\\neg': '¬',
		'\\not': '¬',
		'\\to': '→',
		'\\implies': '→',
		'\\iff': '↔',
		'\\perp': '⊥',
		'\\emptyset': '∅',
		'\\neq': '≠',
		'\\le': '≤',
		'\\ge': '≥',
		'\\alpha': 'α',
		'\\beta': 'β'
	};

	const previewParts = $derived.by(() => {
		const trimmed = value.trim();
		if (!trimmed) return [];
		if (!trimmed.includes('$') && !trimmed.includes('`')) return [];
		return parseRichTextParts(trimmed);
	});

	$effect(() => {
		if (autofocus && inputEl) {
			inputEl.focus();
		}
	});

	/** Returns true when `before` has an unclosed `$` or `$$` math delimiter. */
	function isInsideMathSpan(before: string): boolean {
		let inSingle = false;
		let inDouble = false;
		for (let i = 0; i < before.length; i++) {
			if (before[i] === '\\') {
				i++;
				continue;
			}
			if (before[i] === '$') {
				if (!inSingle && before[i + 1] === '$') {
					inDouble = !inDouble;
					i++;
				} else if (!inDouble) {
					inSingle = !inSingle;
				}
			}
		}
		return inSingle || inDouble;
	}

	async function expandShortcutAtCaret(
		el: HTMLInputElement,
		event: KeyboardEvent
	): Promise<boolean> {
		const pos = el.selectionStart ?? value.length;
		const endPos = el.selectionEnd ?? pos;
		if (pos !== endPos) return false;
		const before = value.slice(0, pos);
		// Inside `$...$` / `$$...$$`, keep native LaTeX commands intact so KaTeX renders them cleanly
		if (isInsideMathSpan(before)) return false;
		const after = value.slice(pos);
		const match = before.match(/(\\[a-zA-Z]+)$/);
		if (!match) return false;
		const replacement = MATH_SHORTCUTS[match[1]];
		if (!replacement) return false;
		event.preventDefault();
		const nextBefore = before.slice(0, before.length - match[1].length) + replacement + ' ';
		value = nextBefore + after;
		const nextPos = nextBefore.length;
		await tick();
		el.setSelectionRange(nextPos, nextPos);
		return true;
	}

	function handleKeydown(event: KeyboardEvent) {
		event.stopPropagation();
		if (event.key === ' ' && inputEl) {
			void expandShortcutAtCaret(inputEl, event);
			return;
		}
		if (event.key === 'Enter' && !event.shiftKey) {
			event.preventDefault();
			const trimmed = value.trim();
			if (trimmed && !disabled) {
				onsubmit?.(trimmed);
			}
		} else if (event.key === 'Escape') {
			event.preventDefault();
			oncancel?.();
		}
	}
</script>

<div class="math-text-input-wrap">
	<input
		bind:this={inputEl}
		type="text"
		class="math-text-input"
		bind:value
		{placeholder}
		{disabled}
		aria-label={ariaLabel}
		onclick={(e) => e.stopPropagation()}
		onkeydown={handleKeydown}
	/>
	{#if previewParts.length > 0}
		<div class="math-live-preview" aria-live="polite">
			<RichText parts={previewParts} />
		</div>
	{/if}
</div>

<style>
	.math-text-input-wrap {
		display: flex;
		flex-direction: column;
		gap: 0.25rem;
		flex: 1;
		min-width: 0;
	}

	.math-text-input {
		width: 100%;
		padding: 0.3rem 0.45rem;
		border: 1px solid transparent;
		border-bottom-color: var(--color-border);
		border-radius: var(--radius-sm);
		background: transparent;
		color: var(--color-text);
		font-family: var(--font-prose);
		font-size: var(--text-md);
		line-height: 1.5;
		transition:
			border-color 120ms ease,
			background-color 120ms ease;
	}

	.math-text-input:hover {
		border-color: var(--color-border);
		background: var(--color-surface);
	}

	.math-text-input:focus {
		outline: none;
		border-color: var(--color-accent);
		background: var(--color-surface);
		box-shadow: 0 0 0 2px color-mix(in srgb, var(--color-accent) 14%, transparent);
	}

	.math-text-input::placeholder {
		color: var(--color-text-muted);
		font-style: italic;
	}

	.math-live-preview {
		padding: 0.15rem 0.45rem;
		font-family: var(--font-prose);
		font-size: 0.94rem;
		line-height: 1.45;
		color: var(--color-text);
		opacity: 0.9;
	}
</style>
