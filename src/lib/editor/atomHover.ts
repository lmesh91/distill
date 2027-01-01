/**
 * Document-view hover sections for cited definitions and theorems, and for the symbols and
 * variables inside formulas.
 */
import type { EditorView } from '@codemirror/view';
import type { AtomInfo } from '../lean/client.ts';
import {
	getActiveNotations,
	getMathSpansForLine,
	getWordsForLine,
	symbolMeanings
} from '../math/notationRegistry.ts';
import { symbolAtGlyph, symbolInText } from '../math/symbolHover.ts';
import { explanationAt } from '../math/typeset.ts';
import { generatedAt, generatedAtom } from './levels.ts';
import { hoverProvider, type HoverSection } from './hoverCard.ts';
import {
	extractAtomsFromRichText,
	previewMetaField,
	type LivePreviewMeta,
	namedAtoms
} from './livePreview.ts';
import { explanationOf } from '../richText/parse.ts';
import { renderSegments } from '../richText/render.ts';

const DEFINITION_RANK = 3;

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
	for (const segments of explanationOf(atom)) {
		const summary = document.createElement('div');
		summary.className = 'cm-distill-hover-summary';
		summary.appendChild(renderSegments(segments));
		body.appendChild(summary);
	}
	if (atom.leanSignature) {
		const sig = document.createElement('pre');
		sig.className = 'cm-distill-hover-sig';
		sig.textContent = atom.leanSignature;
		body.appendChild(sig);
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
			if (atom.leanName && resolve) {
				void resolve(atom).then((full) => {
					if (!full || !body.isConnected) return;
					const next = renderAtom({ ...atom, ...full });
					body.replaceWith(next);
					body = next;
				});
			}
			return body;
		}
	};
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
	const own = generatedAt(target);
	const word = generatedAtom(target);
	if (word) return [atomSection(word.atom, line.from, line.to, meta.onResolveAtom, word.at)];
	const richText = own ?? meta.lineRichText?.get(viewLine);
	const hybridLine = (meta.viewToHybridLine?.[viewLine] ?? viewLine) + 1;
	const offset = pos - line.from;
	const role = meta.lineRoles?.get(viewLine);
	const named = target?.closest('[data-atom]');
	const isIntro = Boolean(named?.closest('.cm-distill-said-intro'));
	const said = role?.kind === 'callout_body' ? (isIntro ? role.intro : role.said) : undefined;
	if (named && said) {
		const atom = namedAtoms(said)[Number(named.getAttribute('data-atom'))];
		return atom ? [atomSection(atom, line.from, line.to, meta.onResolveAtom, named)] : [];
	}
	const widget = target?.closest('.cm-distill-katex') ?? null;

	// What stands in place of a whole line has its formulas in it, and not at places in the text of the line.
	const formula = widget?.closest('.cm-distill-said, .cm-distill-generated')
		? { from: 0, to: line.text.length }
		: getMathSpansForLine(line.number, line.text, hybridLine, richText).find(
				(sp) => offset >= sp.from && offset < sp.to
			);
	if (formula) {
		const [first, last] = meta.blockLines?.get(viewLine) ?? [viewLine, viewLine];
		const meanings = symbolMeanings(hybridLine, first + 1, last + 1);
		for (const atom of extractAtomsFromRichText(richText))
			if (atom.kind === 'variable' && !meanings.has(atom.title)) meanings.set(atom.title, atom);
		const glyph = widget && target ? symbolAtGlyph(target, meanings.keys()) : null;
		const typed = widget ? null : symbolInText(line.text, offset, meanings.keys());
		const symbol = glyph?.symbol ?? typed?.symbol;
		const bySymbol = symbol ? meaningOf(symbol, meanings) : null;
		// A part of the formula can say more than the symbol: which subtraction it is, or what a number is taken for.
		const key = widget && target ? explanationAt(target) : null;
		const explanation = key ? meanings.get(`says:${key}`) : undefined;
		const atom = bySymbol?.kind === 'variable' ? bySymbol : (explanation ?? bySymbol);
		if (!atom) return [];
		const from = line.from + (typed?.from ?? formula.from);
		const to = line.from + (typed?.to ?? formula.to);
		return [atomSection(atom, from, to, meta.onResolveAtom, glyph?.element)];
	}

	if (own) return [];
	const words = getWordsForLine(line.text, hybridLine, richText).find(
		(w) => offset >= w.from && offset <= w.to
	);
	if (!words) return [];
	const { atom, from, to } = words;
	return [atomSection(atom, line.from + from, line.from + to, meta.onResolveAtom)];
}

export const atomHover = hoverProvider.of(atomSectionsAt);
