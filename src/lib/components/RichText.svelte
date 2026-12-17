<script lang="ts">
	import katex from 'katex';
	import 'katex/dist/katex.min.css';
	import AtomHover from '$lib/components/AtomHover.svelte';
	import RichCode from '$lib/components/RichCode.svelte';
	import RichText from '$lib/components/RichText.svelte';
	import type { AtomInfo, AtomKind, TextPart } from '$lib/lean/client';
	import { parseRichText, segmentsFromParts, type Segment } from '$lib/richText/parse';
	import type { TheoremLevelRef } from '$lib/server/levelTheorems';

	/**
	 * Either level text with `$…$` / `$$…$$` LaTeX and Markdown-style code (see
	 * `parseRichText`), Lean's structured `TextPart[]`, or pre-parsed `Segment[]`.
	 */
	let {
		text,
		parts,
		segments: inputSegments,
		resolveAtom,
		theoremLevels
	}: {
		text?: string;
		parts?: TextPart[];
		segments?: Segment[];
		resolveAtom?: (kind: AtomKind, leanName: string, title: string) => Promise<AtomInfo | null>;
		theoremLevels?: Record<string, TheoremLevelRef>;
	} = $props();

	const segments = $derived(
		inputSegments ?? (parts ? segmentsFromParts(parts) : parseRichText(text ?? ''))
	);

	function renderMath(tex: string, displayMode: boolean) {
		const normalized = tex.replace(/⊥/g, '\\perp ').replace(/∅/g, '\\emptyset ');
		return katex.renderToString(normalized, { displayMode, throwOnError: false });
	}
</script>

<!-- eslint-disable svelte/no-at-html-tags -- KaTeX escapes its input -->
<!-- prettier-ignore -->
{#each segments as segment, index (index)}{#if segment.kind === 'text'}{segment.text}{:else if segment.kind === 'math'}{@html renderMath(segment.tex, segment.display)}{:else if segment.kind === 'atom'}<AtomHover atom={segment.atom} {resolveAtom} {theoremLevels}><RichText segments={segment.children} {resolveAtom} {theoremLevels} /></AtomHover>{:else}<RichCode code={segment.code} lang={segment.lang} block={segment.block} />{/if}{/each}
