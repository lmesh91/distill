import type { AtomInfo, SpanAtom, TextPart } from '$lib/lean/client';

export type Segment =
	| { kind: 'text'; text: string }
	| { kind: 'math'; tex: string; display: boolean }
	| { kind: 'code'; code: string; lang: string; block: boolean }
	| { kind: 'atom'; atom: AtomInfo; children: Segment[] };

export const defaultCodeLang = 'lean4';

// order matters: fenced blocks before inline code, `$$` before `$`
const token =
	/```([\w-]*)[^\S\n]*\n([\s\S]*?)\n?```|(`+)([\s\S]*?[^`])\3(?!`)|\$\$([\s\S]+?)\$\$|\$((?:\\.|[^$\\\n])+?)\$|\\\$/g;

/**
 * Splits level text into prose, LaTeX, and code.
 * `$…$` is inline math and `$$…$$` display math; `\$` is a literal dollar sign.
 * `` `…` `` is inline code and ```` ```lang ```` fences a code block; code without a
 * language is Lean.
 */
export function parseRichText(source: string): Segment[] {
	const segments: Segment[] = [];
	let text = '';
	let last = 0;

	const flushText = () => {
		if (text) segments.push({ kind: 'text', text });
		text = '';
	};

	for (const match of source.matchAll(token)) {
		const [whole, fenceLang, fenceCode, , inlineCode, displayTex, inlineTex] = match;
		text += source.slice(last, match.index);
		last = match.index + whole.length;

		if (whole === '\\$') {
			text += '$';
			continue;
		}
		flushText();
		if (fenceCode !== undefined) {
			segments.push({
				kind: 'code',
				code: fenceCode,
				lang: fenceLang || defaultCodeLang,
				block: true
			});
		} else if (inlineCode !== undefined) {
			segments.push({
				kind: 'code',
				code: trimInlineCode(inlineCode),
				lang: defaultCodeLang,
				block: false
			});
		} else if (displayTex !== undefined) {
			segments.push({ kind: 'math', tex: displayTex.trim(), display: true });
		} else {
			segments.push({ kind: 'math', tex: inlineTex.trim(), display: false });
		}
	}

	text += source.slice(last);
	flushText();
	return segments;
}

/** like Markdown, one space of padding lets inline code start or end with a backtick */
function trimInlineCode(code: string) {
	return /^ .*[^ ].* $/s.test(code) ? code.slice(1, -1) : code;
}

/** segments for Lean's translated text, which already marks its math, code, and semantic atoms */
export function segmentsFromParts(parts: TextPart[]): Segment[] {
	return parts.map((part): Segment => {
		switch (part.kind) {
			case 'math':
				return { kind: 'math', tex: part.text, display: false };
			case 'code':
				return { kind: 'code', code: part.text, lang: defaultCodeLang, block: false };
			case 'atom':
				return { kind: 'atom', atom: part.atom, children: segmentsFromParts(part.children) };
			default:
				return { kind: 'text', text: part.text };
		}
	});
}

/** Converts parsed `Segment[]` into `RichText` `TextPart[]` (for inline math/code rendering). */
export function parseRichTextParts(text: string): TextPart[] {
	return parseRichText(text).map((seg): TextPart => {
		if (seg.kind === 'math') return { kind: 'math', text: seg.tex };
		if (seg.kind === 'code') return { kind: 'code', text: seg.code };
		if (seg.kind === 'text') return { kind: 'text', text: seg.text };
		return { kind: 'text', text: seg.atom.title };
	});
}

function flattenPartText(parts: TextPart[]): string {
	return parts
		.map((p) => (p.kind === 'atom' ? flattenPartText(p.children) : p.text))
		.join('')
		.replace(/\s+/g, ' ')
		.trim();
}

function collectAtomsFromParts(parts: TextPart[], map: Map<string, AtomInfo>): void {
	for (const part of parts) {
		if (part.kind === 'atom') {
			const childKey = flattenPartText(part.children);
			if (childKey && !map.has(childKey)) map.set(childKey, part.atom);
			const titleKey = part.atom.title.trim();
			if (titleKey && !map.has(titleKey)) map.set(titleKey, part.atom);
			if (part.atom.leanName) {
				const leanKey = part.atom.leanName.trim();
				if (leanKey && !map.has(leanKey)) map.set(leanKey, part.atom);
				const shortName = leanKey.split('.').pop();
				if (shortName && !map.has(shortName)) map.set(shortName, part.atom);
			}
			collectAtomsFromParts(part.children, map);
		}
	}
}

/**
 * Enriches user-authored `customParts` with hover/interactive `AtomInfo` overlays from
 * `referenceParts` (typically the Lean-verified `step.text`), preserving interactive
 * tooltips on math spans and named definitions/theorems.
 */
export function enrichPartsWithAtoms(
	customParts: TextPart[],
	referenceParts: TextPart[]
): TextPart[] {
	const atomMap = new Map<string, AtomInfo>();
	collectAtomsFromParts(referenceParts, atomMap);
	if (atomMap.size === 0) return customParts;

	return customParts.map((part): TextPart => {
		if (part.kind === 'atom') {
			return {
				...part,
				children: enrichPartsWithAtoms(part.children, referenceParts)
			};
		}
		if (part.kind === 'math' || part.kind === 'code') {
			const key = part.text.replace(/\s+/g, ' ').trim();
			const exact = atomMap.get(key);
			if (exact) {
				return { kind: 'atom', atom: exact, children: [part] };
			}
			// Also match if a single identifier/symbol inside the math span matches an atom
			for (const [k, atom] of atomMap.entries()) {
				if (k.length >= 2 && key === k) {
					return { kind: 'atom', atom, children: [part] };
				}
			}
		}
		return part;
	});
}

function hasAnyAtom(parts: TextPart[]): boolean {
	for (const part of parts) {
		if (part.kind === 'atom') return true;
	}
	return false;
}

/**
 * Fallback client-side enrichment using live InfoTree `spanAtoms` when `step.text`
 * does not already carry inline `.atom` nodes. Matches both prose phrases/identifiers
 * and math/code tokens against `SpanAtom.triggers`.
 */
export function enrichPartsWithSpanAtoms(parts: TextPart[], spanAtoms?: SpanAtom[]): TextPart[] {
	if (!spanAtoms || spanAtoms.length === 0 || hasAnyAtom(parts)) return parts;

	const exactMap = new Map<string, AtomInfo>();
	const phrasePairs: Array<{ trigger: string; atom: AtomInfo }> = [];
	for (const sa of spanAtoms) {
		for (const rawTrig of sa.triggers) {
			const trig = rawTrig.trim();
			if (!trig) continue;
			if (!exactMap.has(trig)) exactMap.set(trig, sa.atom);
			if (trig.length >= 2 && /[A-Za-z]/.test(trig)) {
				phrasePairs.push({ trigger: trig, atom: sa.atom });
			}
		}
	}
	phrasePairs.sort((a, b) => b.trigger.length - a.trigger.length);

	const out: TextPart[] = [];
	for (const part of parts) {
		if (part.kind === 'atom') {
			out.push(part);
			continue;
		}
		if (part.kind === 'math' || part.kind === 'code') {
			const key = part.text.replace(/\s+/g, ' ').trim();
			const exact = exactMap.get(key);
			if (exact) {
				out.push({ kind: 'atom', atom: exact, children: [part] });
				continue;
			}
			// Match first operator or identifier trigger contained inside the math span
			let matched: AtomInfo | null = null;
			for (const sa of spanAtoms) {
				for (const trig of sa.triggers) {
					const t = trig.trim();
					if (t.length >= 2 && key.includes(t)) {
						matched = sa.atom;
						break;
					}
				}
				if (matched) break;
			}
			out.push(matched ? { kind: 'atom', atom: matched, children: [part] } : part);
			continue;
		}
		// Plain prose text: wrap whole-word concept/theorem phrases
		if (phrasePairs.length === 0 || !part.text.trim()) {
			out.push(part);
			continue;
		}
		let remaining = part.text;
		let cursor = 0;
		const segments: TextPart[] = [];
		while (cursor < remaining.length) {
			let bestIdx = -1;
			let bestLen = 0;
			let bestAtom: AtomInfo | null = null;
			for (const { trigger, atom } of phrasePairs) {
				const escaped = trigger.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
				const re = new RegExp(`(?<![A-Za-z0-9_'])${escaped}(?![A-Za-z0-9_'])`, 'i');
				const m = re.exec(remaining.slice(cursor));
				if (m) {
					const absIdx = cursor + m.index;
					if (bestIdx === -1 || absIdx < bestIdx || (absIdx === bestIdx && m[0].length > bestLen)) {
						bestIdx = absIdx;
						bestLen = m[0].length;
						bestAtom = atom;
					}
				}
			}
			if (bestIdx === -1 || !bestAtom) {
				segments.push({ kind: 'text', text: remaining.slice(cursor) });
				break;
			}
			if (bestIdx > cursor) {
				segments.push({ kind: 'text', text: remaining.slice(cursor, bestIdx) });
			}
			segments.push({
				kind: 'atom',
				atom: bestAtom,
				children: [{ kind: 'text', text: remaining.slice(bestIdx, bestIdx + bestLen) }]
			});
			cursor = bestIdx + bestLen;
		}
		out.push(...segments);
	}
	return out;
}

function sanitizeEnglishText(text: string): string {
	return text
		.replace(
			/unexpected token\s+['`]([^'`]+)['`](?:;\s*expected\s+(?:['`][^'`]+['`]|[^\n.;]+))?/gi,
			'the mathematical expression could not be parsed cleanly near "$1"'
		)
		.replace(/expected token\s+(?:['`][^'`]+['`]|[^\n.;]+)/gi, 'incomplete mathematical notation')
		.replace(/\band the theorem\s+Or\.inl\b/g, 'from the left case')
		.replace(/\band the theorem\s+Or\.inr\b/g, 'from the right case')
		.replace(/\bthe theorem\s+Or\.inl\b/g, 'the left case rule')
		.replace(/\bthe theorem\s+Or\.inr\b/g, 'the right case rule')
		.replace(/\bOr\.inl\b/g, 'left case introduction')
		.replace(/\bOr\.inr\b/g, 'right case introduction')
		.replace(/\bexact\s+False\.elim(?:\s+[A-Za-z0-9_']+)?\b/g, 'from a contradiction')
		.replace(/\bFalse\.elim\b/g, 'from a contradiction')
		.replace(/\bsorry\b/gi, 'unfinished step');
}

function isNamedLeanIdent(part: TextPart, target: string): boolean {
	if (part.kind === 'atom') {
		return (
			part.atom.leanName === target ||
			part.atom.title.trim() === target ||
			flattenPartText(part.children) === target
		);
	}
	if (part.kind === 'code' || part.kind === 'text') {
		return part.text.trim() === target;
	}
	return false;
}

function replaceOrIntroWithPrev(out: TextPart[], side: 'left' | 'right'): void {
	const prev = out[out.length - 1];
	if (prev && prev.kind === 'text') {
		if (/\band the theorem\s*$/i.test(prev.text)) {
			out[out.length - 1] = {
				kind: 'text',
				text: prev.text.replace(/\band the theorem\s*$/i, `from the ${side} case`)
			};
			return;
		}
		if (/\bthe theorem\s*$/i.test(prev.text)) {
			out[out.length - 1] = {
				kind: 'text',
				text: prev.text.replace(/\bthe theorem\s*$/i, `the ${side} case rule`)
			};
			return;
		}
	}
	out.push({ kind: 'text', text: `${side} case introduction` });
}

/**
 * Strips all Lean `sorry` pills/tokens, constructor/eliminator names (`Or.inl`, `Or.inr`,
 * `False.elim`), and raw parser jargon (`unexpected token ...; expected ...`) from `TextPart[]`
 * when rendering in English-only mode, replacing them with plain mathematical terminology.
 */
export function sanitizeEnglishOnlyParts(parts: TextPart[]): TextPart[] {
	const out: TextPart[] = [];
	let droppedLeanNote = false;
	const hasFalseElimStep = parts.some(
		(p) =>
			(p.kind === 'code' && /\bFalse\.elim\b/.test(p.text)) ||
			(p.kind === 'atom' && /\bFalse\.elim\b/.test(p.atom.leanName ?? p.atom.title))
	);

	for (let i = 0; i < parts.length; i++) {
		const part = parts[i];

		// Handle untranslated `Lean proves <goal> here with the step exact False.elim ..., which is not translated into English yet.`
		if (hasFalseElimStep && part.kind === 'text' && /^Lean proves\s*$/i.test(part.text)) {
			out.push({ kind: 'text', text: 'This establishes ' });
			continue;
		}
		if (
			part.kind === 'text' &&
			/^\s*here with the step\s*$/i.test(part.text) &&
			i + 1 < parts.length &&
			parts[i + 1].kind === 'code' &&
			/\bFalse\.elim\b/.test((parts[i + 1] as { kind: 'code'; text: string }).text)
		) {
			out.push({ kind: 'text', text: ' from a contradiction' });
			i += 1;
			if (
				i + 1 < parts.length &&
				parts[i + 1].kind === 'text' &&
				/^,\s*which is not translated into English yet\.?\s*$/i.test(
					(parts[i + 1] as { kind: 'text'; text: string }).text
				)
			) {
				out.push({ kind: 'text', text: '.' });
				i += 1;
			}
			continue;
		}

		if (isNamedLeanIdent(part, 'Or.inl')) {
			replaceOrIntroWithPrev(out, 'left');
			continue;
		}
		if (isNamedLeanIdent(part, 'Or.inr')) {
			replaceOrIntroWithPrev(out, 'right');
			continue;
		}
		if (isNamedLeanIdent(part, 'False.elim')) {
			out.push({ kind: 'text', text: 'from a contradiction' });
			continue;
		}

		if (part.kind === 'atom') {
			const cleanedChildren = sanitizeEnglishOnlyParts(part.children);
			if (
				part.atom.leanName === 'sorry' ||
				part.atom.leanName === 'sorryAx' ||
				/^sorry$/i.test(part.atom.title.trim())
			) {
				out.push({ kind: 'text', text: 'unfinished step' });
			} else {
				out.push({ kind: 'atom', atom: part.atom, children: cleanedChildren });
			}
			continue;
		}
		if (part.kind === 'text' && /the Lean proof leaves this out with/i.test(part.text)) {
			const trimmed = part.text.trim();
			if (/^the Lean proof leaves this out with\s*$/i.test(trimmed)) {
				out.push({ kind: 'text', text: 'Unfinished proof step.' });
			} else {
				const cleaned = sanitizeEnglishText(
					part.text.replace(/:\s*the Lean proof leaves this out with\s*$/i, '.')
				);
				if (cleaned.trim()) out.push({ kind: 'text', text: cleaned });
			}
			droppedLeanNote = true;
			continue;
		}
		if (droppedLeanNote && part.kind === 'code' && /^sorry$/i.test(part.text.trim())) {
			continue;
		}
		if (droppedLeanNote && part.kind === 'text' && part.text.trim() === '.') {
			droppedLeanNote = false;
			continue;
		}
		if (part.kind === 'code') {
			if (/^sorry$/i.test(part.text.trim())) {
				out.push({ kind: 'text', text: 'unfinished step' });
				continue;
			}
			if (/\bFalse\.elim\b/.test(part.text)) {
				out.push({ kind: 'text', text: 'from a contradiction' });
				continue;
			}
			if (/\b(?:sorry|Or\.inl|Or\.inr)\b/i.test(part.text)) {
				out.push({
					kind: 'code',
					text: part.text
						.replace(/\bsorry\b/gi, 'unfinished expression')
						.replace(/\bOr\.inl\b/g, 'left case')
						.replace(/\bOr\.inr\b/g, 'right case')
				});
				continue;
			}
			out.push(part);
			continue;
		}
		if (part.kind === 'math') {
			if (/\b(?:sorry|Or\.inl|Or\.inr|False\.elim)\b/i.test(part.text)) {
				out.push({
					kind: 'math',
					text: part.text
						.replace(/\bsorry\b/gi, '\\text{unfinished step}')
						.replace(/\bOr\.inl\b/g, '\\text{left case}')
						.replace(/\bOr\.inr\b/g, '\\text{right case}')
						.replace(/\bFalse\.elim\b/g, '\\text{contradiction}')
				});
				continue;
			}
			out.push(part);
			continue;
		}
		if (part.kind === 'text') {
			const cleaned = sanitizeEnglishText(part.text);
			out.push(cleaned === part.text ? part : { kind: 'text', text: cleaned });
			continue;
		}
		out.push(part);
	}
	return out;
}
