export type RichMathSegment = {
	id: string;
	kind: 'text' | 'math';
	value: string;
};

let nextSegId = 1;
export function makeSegmentId(kind: 'text' | 'math'): string {
	return `${kind}-${nextSegId++}`;
}

/** Map of LaTeX commands recognized as prose-to-math triggers when followed by Space. */
export const PROSE_LATEX_TRIGGERS: Record<string, string> = {
	'\\in': '\\in ',
	'\\notin': '\\notin ',
	'\\subseteq': '\\subseteq ',
	'\\subset': '\\subseteq ',
	'\\cap': '\\cap ',
	'\\cup': '\\cup ',
	'\\inter': '\\cap ',
	'\\union': '\\cup ',
	'\\forall': '\\forall ',
	'\\exists': '\\exists ',
	'\\land': '\\land ',
	'\\and': '\\land ',
	'\\lor': '\\lor ',
	'\\or': '\\lor ',
	'\\neg': '\\neg ',
	'\\not': '\\neg ',
	'\\to': '\\to ',
	'\\implies': '\\to ',
	'\\iff': '\\iff ',
	'\\perp': '\\perp ',
	'\\emptyset': '\\emptyset ',
	'\\neq': '\\neq ',
	'\\le': '\\le ',
	'\\ge': '\\ge ',
	'\\alpha': '\\alpha ',
	'\\beta': '\\beta ',
	'\\gamma': '\\gamma ',
	'\\frac': '\\frac{#0}{#?}',
	'\\setminus': '\\setminus '
};

/**
 * Clean up MathLive LaTeX quirks (e.g. `\placeholder{}`, `\left`/`\right` bloat on simple parens,
 * `A^{\prime}` / `\prime` superscript primes, `\coloneq`, and stray whitespace `\text{ }`)
 * while preserving genuine nested math structure losslessly.
 */
export function cleanMathLiveLatex(latex: string): string {
	return latex
		.replace(/\\placeholder\{[^}]*\}/g, '')
		.replace(/\\left\(/g, '(')
		.replace(/\\right\)/g, ')')
		.replace(/\\left\\\{/g, '\\{')
		.replace(/\\right\\\}/g, '\\}')
		.replace(/\\left\[/g, '[')
		.replace(/\\right\]/g, ']')
		.replace(/\^\{\s*((?:\\prime\s*)+)\}/g, (_m, primes: string) =>
			"'".repeat((primes.match(/\\prime/g) ?? []).length)
		)
		.replace(/\^\s*\\prime\b/g, "'")
		.replace(/\\prime\b/g, "'")
		.replace(/\\coloneq\b/g, ':=')
		.replace(/\\colon\s*=/g, ':=')
		.replace(/(\\[a-zA-Z]+)(?=\\(?:mathrm|text|operatorname)\{)/g, '$1 ')
		.replace(/\\text\{\s+\}/g, ' ')
		.replace(/\\[;,]/g, ' ')
		.replace(/\s{2,}/g, ' ')
		.trim();
}

/**
 * Normalizes a segment list so it always starts and ends with a `'text'` segment
 * and strictly alternates `'text'`, `'math'`, `'text'`, ..., preserving existing IDs.
 */
export function normalizeSegments(segments: RichMathSegment[]): RichMathSegment[] {
	const merged: RichMathSegment[] = [];
	for (const seg of segments) {
		if (seg.kind === 'text') {
			const prev = merged[merged.length - 1];
			if (prev && prev.kind === 'text') {
				merged[merged.length - 1] = { ...prev, value: prev.value + seg.value };
			} else {
				merged.push(seg);
			}
		} else {
			if (merged.length === 0 || merged[merged.length - 1].kind !== 'text') {
				merged.push({ id: makeSegmentId('text'), kind: 'text', value: '' });
			}
			merged.push(seg);
		}
	}
	if (merged.length === 0 || merged[merged.length - 1].kind !== 'text') {
		merged.push({ id: makeSegmentId('text'), kind: 'text', value: '' });
	}
	return merged;
}

/**
 * Parses a mixed English + `$latex$` string into normalized alternating text/math segments.
 * Escaped `\$` stays literal text. Unclosed trailing `$` stays literal text.
 */
export function parseToSegments(source: string): RichMathSegment[] {
	if (!source) {
		return [{ id: makeSegmentId('text'), kind: 'text', value: '' }];
	}
	const raw: RichMathSegment[] = [];
	let buf = '';
	let i = 0;

	while (i < source.length) {
		if (source[i] === '\\' && source[i + 1] === '$') {
			buf += '$';
			i += 2;
			continue;
		}
		if (source[i] === '$') {
			// Find matching unescaped closing `$`
			let j = i + 1;
			let found = -1;
			while (j < source.length) {
				if (source[j] === '\\' && j + 1 < source.length) {
					j += 2;
					continue;
				}
				if (source[j] === '$') {
					found = j;
					break;
				}
				j++;
			}
			if (found > i + 1) {
				if (buf.length > 0 || raw.length === 0) {
					raw.push({ id: makeSegmentId('text'), kind: 'text', value: buf });
					buf = '';
				}
				const mathContent = source.slice(i + 1, found);
				raw.push({ id: makeSegmentId('math'), kind: 'math', value: mathContent });
				i = found + 1;
				continue;
			}
		}
		buf += source[i];
		i++;
	}

	if (buf.length > 0 || raw.length === 0) {
		raw.push({ id: makeSegmentId('text'), kind: 'text', value: buf });
	}

	return normalizeSegments(raw);
}

/**
 * Losslessly serializes segments back into mixed English + `$latex$` string form.
 */
export function serializeSegments(segments: RichMathSegment[]): string {
	let out = '';
	for (const seg of segments) {
		if (seg.kind === 'text') {
			out += seg.value;
		} else {
			const cleaned = cleanMathLiveLatex(seg.value);
			if (cleaned.length > 0) {
				out += `$${cleaned}$`;
			}
		}
	}
	return out;
}

/**
 * Checks whether the prose immediately before the caret ends with a recognized LaTeX command
 * (optionally preceded by a single short math identifier like `x ` or `A `).
 * If so, returns `{ textBefore, initialLatex }` to spawn an inline `<math-field>` right there.
 */
export function extractTrailingMathTrigger(
	textBeforeCaret: string
): { textBefore: string; initialLatex: string } | null {
	const cmdMatch = textBeforeCaret.match(/(\\[a-zA-Z]+)$/);
	if (!cmdMatch) return null;
	const cmd = cmdMatch[1];
	const replacement = PROSE_LATEX_TRIGGERS[cmd];
	if (!replacement) return null;

	const prefixBeforeCmd = textBeforeCaret.slice(0, textBeforeCaret.length - cmd.length);
	// If preceded by a single short variable token (like `Let x ` -> keep `Let `, pull `x ` into math),
	// only pull it if it's a single letter/subscripted symbol preceded by whitespace or start of string.
	const varMatch = prefixBeforeCmd.match(/(^|[\s(,;:])([a-zA-Z](?:_[a-zA-Z0-9]+|'?)?)\s*$/);
	if (varMatch && varMatch[2].length <= 3) {
		const token = varMatch[2];
		// Avoid pulling common 1-letter English words like "a" or "I" unless clearly math-cased
		const isEnglishWord = token === 'a' || token === 'I';
		if (!isEnglishWord) {
			const cutIdx = prefixBeforeCmd.length - varMatch[0].length + varMatch[1].length;
			return {
				textBefore: prefixBeforeCmd.slice(0, cutIdx),
				initialLatex: `${token} ${replacement}`
			};
		}
	}

	return {
		textBefore: prefixBeforeCmd,
		initialLatex: replacement
	};
}
