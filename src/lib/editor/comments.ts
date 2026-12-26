/**
 * Comments between the declarations as rich text in Document view. The text stays the text of the editor: what Markdown needs signs for is
 * only shown in place of the signs, until the cursor is there.
 */
import { highlightTree } from '@lezer/highlight';
import {
	StateEffect,
	StateField,
	type EditorState,
	type Extension,
	type Range,
	type Text
} from '@codemirror/state';
import { Decoration, EditorView, WidgetType, type DecorationSet } from '@codemirror/view';
import { leanHighlightStyle, leanLanguage } from '../lean/language.ts';
import { isLatexAt } from '../lean/unicode.ts';
import { typeset } from '../math/typeset.ts';
import { marksOf } from '../richText/markdown.ts';

/** Where the text of one comment is in the editor, in whole lines */
export interface ShownComment {
	from: number;
	to: number;
}

class FormulaWidget extends WidgetType {
	readonly tex: string;
	readonly isDisplay: boolean;
	constructor(tex: string, isDisplay: boolean) {
		super();
		this.tex = tex;
		this.isDisplay = isDisplay;
	}
	eq(other: FormulaWidget): boolean {
		return other.tex === this.tex && other.isDisplay === this.isDisplay;
	}
	toDOM(): HTMLElement {
		const element = document.createElement(this.isDisplay ? 'div' : 'span');
		element.className = this.isDisplay ? 'cm-distill-prose-display' : 'cm-distill-katex';
		typeset(this.isDisplay ? `\\displaystyle ${this.tex}` : this.tex, element);
		return element;
	}
	ignoreEvent(): boolean {
		return false;
	}
}

class SignWidget extends WidgetType {
	readonly shown: string;
	constructor(shown: string) {
		super();
		this.shown = shown;
	}
	eq(other: SignWidget): boolean {
		return other.shown === this.shown;
	}
	toDOM(): HTMLElement {
		const element = document.createElement('span');
		element.className = 'cm-distill-prose-sign';
		element.textContent = this.shown;
		return element;
	}
	ignoreEvent(): boolean {
		return false;
	}
}

/** The decorations of one comment. `isNear` says whether the cursor is at a place. */
function decorate(
	comment: ShownComment,
	doc: Text,
	isNear: (from: number, to: number) => boolean
): Range<Decoration>[] {
	const text = doc.sliceString(comment.from, comment.to);
	const out: Range<Decoration>[] = [];
	const lineClass = (from: number, cls: string, style?: string) =>
		out.push(
			Decoration.line({ class: cls, attributes: style ? { style } : undefined }).range(from)
		);
	const mark = (from: number, to: number, cls: string, attributes?: Record<string, string>) => {
		if (from < to) out.push(Decoration.mark({ class: cls, attributes }).range(from, to));
	};

	const marks = marksOf(text);
	const headings = new Set(
		marks.flatMap((m) => (m.kind === 'line' && /^h\d$/.test(m.look) ? [m.from] : []))
	);
	for (let at = 0; at <= text.length; at = text.indexOf('\n', at) + 1 || text.length + 1)
		lineClass(
			comment.from + at,
			`cm-distill-prose${headings.has(at) ? '' : ' cm-distill-prose-body'}`
		);

	for (const m of marks) {
		const from = comment.from + m.from;
		if (m.kind === 'line') {
			lineClass(from, `cm-distill-prose-${m.look}`, m.depth ? `--depth: ${m.depth}` : undefined);
			continue;
		}
		const to = comment.from + m.to;
		if (m.kind === 'words')
			mark(
				from,
				to,
				`cm-distill-prose-${m.look}`,
				m.href ? { title: `${m.href}\nCtrl+click opens it`, 'data-href': m.href } : undefined
			);
		else if (m.kind === 'sign') {
			if (isNear(comment.from + m.near[0], comment.from + m.near[1]))
				mark(from, to, 'cm-distill-prose-mark');
			else
				out.push(
					Decoration.replace(m.shown ? { widget: new SignWidget(m.shown) } : {}).range(from, to)
				);
		} else if (m.kind === 'formula') {
			const isAlone = m.isDisplay && doc.lineAt(from).from === from && doc.lineAt(to).to === to;
			const canBeShown = isAlone || !text.slice(m.from, m.to).includes('\n');
			if (isNear(from, to) || !canBeShown) mark(from, to, 'cm-distill-prose-code');
			else {
				const widget = new FormulaWidget(m.tex, m.isDisplay);
				out.push(Decoration.replace({ widget, block: isAlone }).range(from, to));
			}
		} else if (['', 'lean', 'lean4'].includes(m.lang.toLowerCase())) {
			const tree = leanLanguage.parser.parse(text.slice(m.from, m.to));
			highlightTree(tree, leanHighlightStyle, (a, b, cls) => mark(from + a, from + b, cls));
		}
	}
	// What is replaced as a whole hides everything else that is there.
	const blocks = out.filter((r) => r.value.spec.block);
	return out.filter((r) => blocks.every((b) => r === b || r.to < b.from || r.from > b.to));
}

/** Whether `pos` is in a formula, also while it is not closed */
function isInFormula(comments: ShownComment[], { doc }: EditorState, pos: number): boolean {
	const comment = comments.find((c) => c.from <= pos && pos <= c.to);
	if (!comment) return false;
	const paragraph = doc
		.sliceString(comment.from, pos)
		.split(/\n\s*\n/)
		.at(-1)!;
	let open = '';
	for (const [sign] of paragraph.matchAll(
		/\\.|`[^`\n]*`|\$\$?(?:\d+(?:[.,]\d+)*(?=[\s.,;:!?]|$))?/g
	))
		// "$5" is a price.
		if (sign[0] === '$' && (open !== '' || !/\d/.test(sign))) open = open === '' ? sign : '';
	return open !== '';
}

const setFocus = StateEffect.define<boolean>();
const focusField = StateField.define<boolean>({
	create: () => false,
	update: (value, tr) => tr.effects.reduce((v, e) => (e.is(setFocus) ? e.value : v), value)
});

/**
 * Shows comments as rich text. `commentsOf` finds them, and gives the same list for as long as nothing about them has changed.
 */
export function richComments(commentsOf: (state: EditorState) => ShownComment[]): Extension {
	const build = (state: EditorState): DecorationSet => {
		const isFocused = state.field(focusField);
		const isNear = (from: number, to: number) =>
			isFocused && state.selection.ranges.some((r) => r.from <= to && r.to >= from);
		const ranges = commentsOf(state).flatMap((c) => decorate(c, state.doc, isNear));
		return Decoration.set(ranges, true);
	};
	const field = StateField.define<{ comments: ShownComment[]; decorations: DecorationSet }>({
		create: (state) => ({ comments: commentsOf(state), decorations: build(state) }),
		update(value, tr) {
			const comments = commentsOf(tr.state);
			const isSame =
				comments === value.comments &&
				!tr.docChanged &&
				!tr.selection &&
				tr.state.field(focusField) === tr.startState.field(focusField);
			return isSame ? value : { comments, decorations: build(tr.state) };
		},
		provide: (f) => EditorView.decorations.from(f, (value) => value.decorations)
	});
	const openLink = EditorView.domEventHandlers({
		click(event) {
			const link = (event.target as HTMLElement).closest?.('[data-href]');
			if (!link || !(event.ctrlKey || event.metaKey)) return false;
			window.open(link.getAttribute('data-href')!, '_blank', 'noopener,noreferrer');
			return true;
		}
	});
	return [
		EditorView.styleModule.of(leanHighlightStyle.module!),
		isLatexAt.of((state, pos) => isInFormula(commentsOf(state), state, pos)),
		focusField,
		EditorView.focusChangeEffect.of((_, focusing) => setFocus.of(focusing)),
		field,
		openLink
	];
}
