import type { AtomInfo, TextPart } from '../lean/client.ts';
import { unicodeToLatex } from '../math/notationRegistry.ts';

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

/** segments for Lean's translated text, which marks its math, code, and semantic atoms; the rest is words */
export function segmentsFromParts(parts: TextPart[]): Segment[] {
	const out: Segment[] = [];
	for (const part of parts) {
		switch (part.kind) {
			case 'math':
				out.push({ kind: 'math', tex: part.latex ?? unicodeToLatex(part.text), display: false });
				break;
			case 'code':
				out.push({ kind: 'code', code: part.text, lang: defaultCodeLang, block: false });
				break;
			case 'atom':
				out.push({ kind: 'atom', atom: part.atom, children: segmentsFromParts(part.children) });
				break;
			default:
				out.push({ kind: 'text', text: part.text });
		}
	}
	return out;
}

const withoutAtoms = (parts: TextPart[]): TextPart[] =>
	parts.flatMap((p) => (p.kind === 'atom' ? withoutAtoms(p.children) : [p]));

/** Text that Lean wrote for a hover card: `$…$` is a formula in Lean's notation. */
function parseLeanText(source: string): Segment[] {
	const formula = (raw: string): Segment => ({
		kind: 'math',
		tex: /\\[a-zA-Z]+/.test(raw) ? raw : unicodeToLatex(raw),
		display: false
	});
	return parseRichText(source).map((s) => {
		if (s.kind === 'math') return formula(s.tex);
		const quoted = s.kind === 'code' && !s.block ? /^\$(.+)\$$/s.exec(s.code) : null;
		return quoted ? formula(quoted[1]) : s;
	});
}

/** What a hover card says about an atom: what it means, and then what its author wrote about it. */
export function explanationOf(atom: AtomInfo): Segment[][] {
	const meaning = atom.meaning?.length ? segmentsFromParts(withoutAtoms(atom.meaning)) : null;
	const note = meaning ? atom.doc : (atom.summary ?? atom.doc);
	return [...(meaning ? [meaning] : []), ...(note ? [parseLeanText(note)] : [])];
}
