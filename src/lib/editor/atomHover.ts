/**
 * Document-view hover sections for cited definitions and theorems, and for the symbols and
 * variables inside formulas.
 */
import type { EditorView } from '@codemirror/view';
import katex from 'katex';
import type { AtomInfo } from '../lean/client.ts';
import {
	getActiveNotations,
	getMathSpansForLine,
	symbolMeanings,
	unicodeToLatex
} from '../math/notationRegistry.ts';
import { symbolAtGlyph, symbolInText } from '../math/symbolHover.ts';
import { hoverProvider, type HoverSection } from './hoverCard.ts';
import { previewMetaField, type LivePreviewMeta } from './livePreview.ts';

const DEFINITION_RANK = 3;

/** Render markdown inline code (`...`) and inline KaTeX ($...$) into a DOM fragment. */
function renderRichText(text: string): DocumentFragment {
	const frag = document.createDocumentFragment();
	const tokenRe = /(\$[^$]+\$|`[^`]+`)/g;
	let lastIdx = 0;
	let m: RegExpExecArray | null;
	while ((m = tokenRe.exec(text)) !== null) {
		if (m.index > lastIdx) {
			frag.appendChild(document.createTextNode(text.slice(lastIdx, m.index)));
		}
		const tok = m[0];
		const isMath = tok.startsWith('$') && tok.endsWith('$');
		const inner = tok.slice(1, -1);
		const isQuotedMath =
			!isMath && inner.startsWith('$') && inner.endsWith('$') && inner.length > 2;
		if (isMath || isQuotedMath) {
			const span = document.createElement('span');
			span.className = 'cm-distill-katex';
			const rawMath = isMath ? inner : inner.slice(1, -1);
			const tex = /\\[a-zA-Z]+/.test(rawMath) ? rawMath : unicodeToLatex(rawMath);
			try {
				katex.render(tex, span, { throwOnError: false, displayMode: false, strict: false });
			} catch {
				span.textContent = rawMath;
			}
			frag.appendChild(span);
		} else if (tok.startsWith('`') && tok.endsWith('`')) {
			const code = document.createElement('code');
			code.className = 'cm-distill-hover-inline-code';
			code.textContent = inner;
			frag.appendChild(code);
		}
		lastIdx = m.index + tok.length;
	}
	if (lastIdx < text.length) {
		frag.appendChild(document.createTextNode(text.slice(lastIdx)));
	}
	return frag;
}

function renderAtom(atom: AtomInfo): HTMLElement {
	const body = document.createElement('div');
	body.className = 'cm-distill-hover-atom-body';
	const header = document.createElement('div');
	header.className = 'cm-distill-hover-header';
	const badge = document.createElement('span');
	badge.className = `cm-distill-hover-kind kind-${atom.kind}`;
	badge.textContent = atom.kind;
	const title = document.createElement('strong');
	title.textContent = atom.title;
	header.append(badge, title);
	body.appendChild(header);
	if (atom.leanSignature) {
		const sig = document.createElement('pre');
		sig.className = 'cm-distill-hover-sig';
		sig.textContent = atom.leanSignature;
		body.appendChild(sig);
	}
	if (atom.summary) {
		const summary = document.createElement('div');
		summary.className = 'cm-distill-hover-summary';
		summary.appendChild(renderRichText(atom.summary));
		body.appendChild(summary);
	}
	return body;
}

function atomSection(
	atom: AtomInfo,
	from: number,
	to: number,
	resolve: LivePreviewMeta['onResolveAtom'],
	anchor?: Element
): HoverSection {
	return {
		from,
		to,
		anchor,
		rank: DEFINITION_RANK,
		key: `atom:${atom.leanName ?? `${atom.title}:${atom.leanSignature ?? ''}`}`,
		render() {
			let body = renderAtom(atom);
			if (atom.leanName && !atom.leanSignature && !atom.summary && resolve) {
				void resolve(atom).then((full) => {
					if (!full || !body.isConnected) return;
					const next = renderAtom(full);
					body.replaceWith(next);
					body = next;
				});
			}
			return body;
		}
	};
}

/** Cited definitions and theorems whose phrase appears in the text at `offset`. */
function phraseAt(
	text: string,
	offset: number,
	atoms: AtomInfo[]
): { atom: AtomInfo; from: number; to: number } | null {
	const lower = text.toLowerCase();
	const isWordChar = (c: string | undefined) => c !== undefined && /[a-z0-9_]/i.test(c);
	let best: { atom: AtomInfo; from: number; to: number } | null = null;
	for (const atom of atoms) {
		if (atom.kind === 'variable' || atom.kind === 'hypothesis') continue;
		for (const name of [atom.title, atom.leanName?.split('.').pop() ?? '']) {
			const phrase = name.trim().toLowerCase();
			if (!phrase || (best && phrase.length <= best.to - best.from)) continue;
			for (let from = lower.indexOf(phrase); from >= 0; from = lower.indexOf(phrase, from + 1)) {
				const to = from + phrase.length;
				const wholeWord = !isWordChar(text[from - 1]) && !isWordChar(text[to]);
				if (wholeWord && offset >= from && offset <= to) best = { atom, from, to };
			}
		}
	}
	return best;
}

/** What `symbol` means here, falling back to its notation when Lean has not said. */
function meaningOf(symbol: string, meanings: Map<string, AtomInfo>): AtomInfo | null {
	const known = meanings.get(symbol);
	if (known) return known;
	const entry = getActiveNotations().find((n) => n.symbol === symbol && n.headConst);
	return entry ? { kind: 'definition', title: entry.headConst!, leanName: entry.headConst } : null;
}

function atomSectionsAt(view: EditorView, pos: number, target: Element | null): HoverSection[] {
	const line = view.state.doc.lineAt(pos);
	const viewLine = line.number - 1;
	const meta = view.state.field(previewMetaField);
	const step = meta.lineSteps.get(viewLine);
	const statementAtoms = meta.statementAtoms.get(viewLine) ?? [];
	const hybridLine = (meta.viewToHybridLine?.[viewLine] ?? viewLine) + 1;
	const offset = pos - line.from;
	const widget = target?.closest('.cm-distill-katex') ?? null;

	const formula = getMathSpansForLine(
		line.number,
		line.text,
		hybridLine,
		step?.richText ?? meta.lineRichText?.get(viewLine)
	).find((sp) => offset >= sp.from && offset < sp.to);
	if (formula) {
		const [first, last] = meta.blockLines?.get(viewLine) ?? [viewLine, viewLine];
		const meanings = symbolMeanings(hybridLine, first + 1, last + 1);
		for (const atom of statementAtoms)
			if (atom.kind === 'variable' && !meanings.has(atom.title)) meanings.set(atom.title, atom);
		const glyph = widget && target ? symbolAtGlyph(target, meanings.keys()) : null;
		const typed = widget ? null : symbolInText(line.text, offset, meanings.keys());
		const symbol = glyph?.symbol ?? typed?.symbol;
		const atom = symbol ? meaningOf(symbol, meanings) : null;
		if (!atom) return [];
		const from = line.from + (typed?.from ?? formula.from);
		const to = line.from + (typed?.to ?? formula.to);
		return [atomSection(atom, from, to, meta.onResolveAtom, glyph?.element)];
	}

	const phrase = phraseAt(line.text, offset, [...(step?.atoms ?? []), ...statementAtoms]);
	if (!phrase) return [];
	const { atom, from, to } = phrase;
	return [atomSection(atom, line.from + from, line.from + to, meta.onResolveAtom)];
}

export const atomHover = hoverProvider.of(atomSectionsAt);
