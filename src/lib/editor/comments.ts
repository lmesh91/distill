/**
 * Comments between the declarations as rich text, in both views. The text stays the text of the editor: what Markdown needs signs for is
 * only shown in place of the signs, until the cursor is there. Where the comments of a document are, each view says itself.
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
import { commentAt, linesOfComment } from '../document/comments.ts';
import { leanInTextStyle, leanLanguage } from '../lean/language.ts';
import { isLatexAt } from '../lean/unicode.ts';
import { typeset } from '../math/typeset.ts';
import { marksOf, type Mark } from '../richText/markdown.ts';

/** The text of one comment, line by line, with the signs of Lean around it. All places are in the document of the editor. */
interface ShownComment {
	from: number;
	to: number;
	lines: { start: number; text: string }[];
	signs: { from: number; to: number }[];
}

/** The comments in the text of a file. `/-- … -/` is one here, too: it is about a declaration, and no part of a proof. */
export function commentsInLean(doc: Text): ShownComment[] {
	const lines = doc.toString().split('\n');
	const found: ShownComment[] = [];
	const starts: number[] = [];
	let at = 0;
	for (const line of lines) {
		starts.push(at);
		at += line.length + 1;
	}
	for (let i = 0; i < lines.length;) {
		const isDoc = lines[i].startsWith('/--') && !lines[i].startsWith('/--/');
		// A declaration can start on the last line of its text, as in `/-- … -/ theorem`.
		const comment = commentAt(isDoc ? lines.with(i, `/-!${lines[i].slice(3)}`) : lines, i);
		if (!comment || /^\s/.test(lines[i])) {
			i++;
			continue;
		}
		const raw = lines.slice(i, comment.end);
		const shown: ShownComment = {
			from: starts[i],
			to: starts[comment.end - 1] + lines[comment.end - 1].length,
			lines: [],
			signs: []
		};
		linesOfComment(isDoc ? raw.with(0, `/-!${raw[0].slice(3)}`) : raw).forEach(
			({ before, text, after }, k) => {
				const start = starts[i + k] + before.length;
				shown.lines.push({ start, text });
				if (before) shown.signs.push({ from: starts[i + k], to: start });
				if (after)
					shown.signs.push({ from: start + text.length, to: start + text.length + after.length });
			}
		);
		found.push(shown);
		i = comment.end;
	}
	return found;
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

const hidden = Decoration.replace({});

/** The decorations of one comment. `isNear` says whether the cursor is at a place of the document. */
function decorate(
	comment: ShownComment,
	doc: Text,
	isNear: (from: number, to: number) => boolean
): Range<Decoration>[] {
	const out: Range<Decoration>[] = [];
	const { lines } = comment;
	const offsets: number[] = [];
	let length = 0;
	for (const line of lines) {
		offsets.push(length);
		length += line.text.length + 1;
	}
	/** Where something in the text of the comment is in the document. The end of a line stays on it. */
	const place = (at: number): number => {
		let i = offsets.length - 1;
		while (offsets[i] > at) i--;
		return lines[i].start + at - offsets[i];
	};
	const lineClass = (at: number, cls: string, attributes?: Record<string, string>) =>
		out.push(Decoration.line({ class: cls, attributes }).range(doc.lineAt(at).from));
	/** Words can go over several lines, and in Code view there are signs between these. */
	const mark = (from: number, to: number, decoration: Decoration) =>
		lines.forEach((line, i) => {
			const [a, b] = [Math.max(from, offsets[i]), Math.min(to, offsets[i] + line.text.length)];
			if (a < b) out.push(decoration.range(place(a), place(b)));
		});

	const marks = marksOf(lines.map((l) => l.text).join('\n'));
	const isStyled = new Set<number>();
	for (const m of marks)
		if (m.kind === 'line' && /^h\d$/.test(m.look)) isStyled.add(doc.lineAt(place(m.from)).from);
	for (const line of lines) {
		const { from } = doc.lineAt(line.start);
		lineClass(
			from,
			isStyled.has(from) ? 'cm-distill-prose' : 'cm-distill-prose cm-distill-prose-body'
		);
	}
	const isEdited = isNear(comment.from, comment.to);
	for (const { from, to } of comment.signs)
		out.push(
			(isEdited ? Decoration.mark({ class: 'cm-distill-prose-mark' }) : hidden).range(from, to)
		);

	for (const m of marks as Mark[]) {
		const from = place(m.from);
		if (m.kind === 'line') {
			lineClass(
				from,
				`cm-distill-prose-${m.look}`,
				m.depth ? { style: `--depth: ${m.depth}` } : undefined
			);
			continue;
		}
		const to = place(m.to);
		if (m.kind === 'words') {
			const attributes = m.href ? { title: m.href, 'data-href': m.href } : undefined;
			mark(m.from, m.to, Decoration.mark({ class: `cm-distill-prose-${m.look}`, attributes }));
		} else if (m.kind === 'sign') {
			if (isNear(place(m.near[0]), place(m.near[1])))
				mark(m.from, m.to, Decoration.mark({ class: 'cm-distill-prose-mark' }));
			else
				out.push(
					(m.shown ? Decoration.replace({ widget: new SignWidget(m.shown) }) : hidden).range(
						from,
						to
					)
				);
		} else if (m.kind === 'formula') {
			const [first, last] = [doc.lineAt(from), doc.lineAt(to)];
			// In Code view, the signs of the comment can be on its lines, too.
			const isOnlySigns = (a: number, b: number) =>
				a === b || comment.signs.some((s) => s.from === a && s.to === b);
			const isAlone = m.isDisplay && isOnlySigns(first.from, from) && isOnlySigns(to, last.to);
			if (isAlone && !isNear(first.from, last.to)) {
				const widget = new FormulaWidget(m.tex, true);
				out.push(Decoration.replace({ widget, block: true }).range(first.from, last.to));
			} else if (first.number === last.number && !isNear(from, to)) {
				const widget = new FormulaWidget(m.tex, m.isDisplay);
				out.push(Decoration.replace({ widget }).range(from, to));
			} else mark(m.from, m.to, Decoration.mark({ class: 'cm-distill-prose-code' }));
		} else if (['', 'lean', 'lean4'].includes(m.lang.toLowerCase())) {
			const code = lines
				.map((l) => l.text)
				.join('\n')
				.slice(m.from, m.to);
			highlightTree(leanLanguage.parser.parse(code), leanInTextStyle, (a, b, cls) =>
				mark(m.from + a, m.from + b, Decoration.mark({ class: cls }))
			);
		}
	}
	return out;
}

/** What is replaced as a whole hides everything else that is there. */
function withoutHidden(ranges: Range<Decoration>[]): Range<Decoration>[] {
	const blocks = ranges.filter((r) => r.value.spec.block);
	return blocks.length === 0
		? ranges
		: ranges.filter((r) => blocks.every((b) => r === b || r.to < b.from || r.from > b.to));
}

/** Whether `pos` is in a formula, also while it is not closed */
function isInFormula(comments: ShownComment[], pos: number): boolean {
	const comment = comments.find((c) => c.from <= pos && pos <= c.to);
	const before = comment?.lines
		.filter((l) => l.start <= pos)
		.map((l) => l.text.slice(0, pos - l.start));
	const paragraph =
		before
			?.join('\n')
			.split(/\n\s*\n/)
			.at(-1) ?? '';
	let open = '';
	for (const [sign] of paragraph.matchAll(/\\.|`[^`\n]*`|\$\$?/g))
		if (sign[0] === '$') open = open === '' ? sign : '';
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
		const ranges = commentsOf(state).flatMap((c) => withoutHidden(decorate(c, state.doc, isNear)));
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
		EditorView.styleModule.of(leanInTextStyle.module!),
		isLatexAt.of((state, pos) => isInFormula(commentsOf(state), pos)),
		focusField,
		EditorView.focusChangeEffect.of((_, focusing) => setFocus.of(focusing)),
		field,
		openLink
	];
}

const found = new WeakMap<Text, ShownComment[]>();

/** The comments of a file that is shown as it is written */
export const richCommentsInLean = richComments((state) => {
	let comments = found.get(state.doc);
	if (!comments) found.set(state.doc, (comments = commentsInLean(state.doc)));
	return comments;
});
