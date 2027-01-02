/**
 * The levels of detail of a proof in the Document view: a mark in the text, "−" for what can be closed and "+" for what can
 * be opened. What is on the page, and what is open, is decided in `document/levels.ts`. Here it is drawn.
 *
 * The text of the author stays in the editor as it is. What is closed is hidden in it, and what Distill writes stands between
 * it and is not in it. So the cursor, undo and an edit know nothing of all this.
 */
import {
	Annotation,
	StateEffect,
	StateField,
	type ChangeSet,
	type EditorState,
	type Extension,
	type Range,
	type Text,
	type Transaction
} from '@codemirror/state';
import { Decoration, EditorView, keymap, WidgetType, type DecorationSet } from '@codemirror/view';
import type { AtomInfo, TextPart } from '../lean/client.ts';
import {
	canCloseProof,
	isProofClosed,
	mainParts,
	type Fold,
	type Part,
	type PartStatus,
	type ProofTree,
	type Said
} from '../document/levels.ts';
import { segmentsFromParts } from '../richText/parse.ts';
import { renderSegments } from '../richText/render.ts';

/** Marks a change that the author did not make: the same document, shown again. */
export const shownAgain = Annotation.define<boolean>();

export const setTrees = StateEffect.define<ProofTree[]>();

type OnFold = (fold: Fold) => void;

interface TreeState {
	trees: ProofTree[];
	/** The parts that something has just gone into. The page hears of it, and then they are open in `trees`. */
	entered: ReadonlySet<string>;
	/** Where the author has just begun a line. While the cursor is in it, it stays a line of its own. */
	newLine?: number;
	decorations: DecorationSet;
}

/** What is open or wrong is never in a closed part. */
const BADGES: Partial<Record<PartStatus, { label: string; tip: string }>> = {
	given: {
		label: 'Builds on a step not shown yet',
		tip: 'This follows, but from an earlier step that has not been shown yet.'
	},
	unexplained: { label: 'In Lean', tip: 'A step in this part has no explanation in English.' }
};

function button(className: string, name: string, label: string, onclick: () => void) {
	const element = document.createElement('button');
	element.type = 'button';
	element.className = className;
	element.textContent = label;
	element.setAttribute('aria-label', name);
	// The cursor stays where it is.
	element.addEventListener('mousedown', (e) => e.preventDefault());
	element.addEventListener('click', onclick);
	return element;
}

/** "+" or "−", which belongs to the text after it and stands in the line. */
function mark(what: string, id: string, isOpen: boolean, toggle: () => void): HTMLButtonElement {
	const element = button(
		'cm-distill-mark',
		`${isOpen ? 'Close' : 'Open'} ${what}`,
		isOpen ? '−' : '+',
		() => {
			const root = element.closest('.cm-content');
			const hadFocus = document.activeElement === element;
			toggle();
			// It is drawn again, and who came with the keyboard goes on from there.
			if (hadFocus)
				requestAnimationFrame(() => {
					const marks = [...(root?.querySelectorAll<HTMLElement>('.cm-distill-mark') ?? [])];
					marks.find((m) => m.dataset.of === id)?.focus({ preventScroll: true });
				});
		}
	);
	element.dataset.of = id;
	element.setAttribute('aria-expanded', String(isOpen));
	return element;
}

/** What the words of Distill on the page say, and what each explained word in them is, for the cards of `atomHover.ts` */
const SAID = new WeakMap<Element, TextPart[]>();
const ATOMS = new WeakMap<Element, AtomInfo>();
export const generatedAt = (target: Element | null): TextPart[] | undefined => {
	const element = target?.closest('.cm-distill-generated');
	return element ? SAID.get(element) : undefined;
};
export const generatedAtom = (
	target: Element | null
): { atom: AtomInfo; at: Element } | undefined => {
	const at = target?.closest('.cm-distill-generated .cm-distill-hoverable');
	const atom = at ? ATOMS.get(at) : undefined;
	return at && atom ? { atom, at } : undefined;
};

/** Words of Distill, which are in another color than those of the author. */
function generated(text: TextPart[]): HTMLElement {
	const element = document.createElement('span');
	element.className = 'cm-distill-generated';
	element.append(
		renderSegments(segmentsFromParts(text), (word, atom) => {
			if (atom.kind === 'variable' || atom.kind === 'hypothesis') return;
			word.className = 'cm-distill-hoverable';
			ATOMS.set(word, atom);
		})
	);
	SAID.set(element, text);
	return element;
}

/** A widget is drawn again only if what it shows has changed. */
abstract class TreeWidget extends WidgetType {
	readonly key: string;
	readonly fold: OnFold;
	constructor(key: unknown, fold: OnFold) {
		super();
		this.key = JSON.stringify(key);
		this.fold = fold;
	}
	eq(other: TreeWidget): boolean {
		return other.constructor === this.constructor && other.key === this.key;
	}
	/** The cards of `hoverCard.ts` have to know where the pointer is. A click is not for the editor. */
	ignoreEvent(event: Event): boolean {
		return event.type !== 'mousemove';
	}
}

/** The mark of a part, of the explanation of a sentence, or of a proof */
export class MarkWidget extends TreeWidget {
	readonly of: Extract<Fold, { isOpen: boolean }>;
	readonly what: string;
	/** It stays open, since something in it is not shown. The mark keeps its place, so that no line moves when that changes. */
	readonly isStuck: boolean;
	constructor(of: MarkWidget['of'], what: string, fold: OnFold, isStuck = false) {
		super([of, what, isStuck], fold);
		this.isStuck = isStuck;
		this.of = of;
		this.what = what;
	}
	toggle(): void {
		this.fold({ ...this.of, isOpen: !this.of.isOpen });
	}
	toDOM(): HTMLElement {
		const id = this.of.kind === 'proof' ? this.of.declId : this.of.id;
		const element = mark(this.what, id, this.of.isOpen, () => this.toggle());
		if (this.isStuck) {
			element.disabled = true;
			element.title = `Something in ${this.what} is not shown yet, so it stays open.`;
		}
		return element;
	}
}

/** What stands in the place of a closed part, after the heading if the author has given it one */
export class ClosedWidget extends TreeWidget {
	readonly part: Part;
	constructor(part: Part, fold: OnFold) {
		super([part.id, part.closed, part.status, part.from, part.hidden.from], fold);
		this.part = part;
	}
	toDOM(): HTMLElement {
		const { closed, status } = this.part;
		const element = document.createElement('span');
		element.className = 'cm-distill-closed';
		// After the heading of the author
		const hasHeading = this.part.hidden.from.character !== this.part.from.character;
		if (closed.length) element.append(hasHeading ? ' ' : '', generated(closed));
		const badge = BADGES[status];
		if (badge) {
			const b = document.createElement('span');
			b.className = `cm-distill-admitted-badge cm-distill-badge-${status}`;
			b.textContent = badge.label;
			b.title = badge.tip;
			element.append(b);
		}
		return element;
	}
}

/** The passage of Distill after a sentence */
export class PassageWidget extends TreeWidget {
	readonly passage: Said[];
	/** Puts the passage in the place of its sentence. */
	readonly write?: (view: EditorView) => void;
	/** It is about no sentence, and stands for itself: how far the line below it is indented. */
	readonly indent?: number;
	constructor(passage: Said[], fold: OnFold, write?: PassageWidget['write'], indent?: number) {
		super([passage, Boolean(write), indent], fold);
		this.passage = passage;
		this.indent = indent;
		this.write = write;
	}
	private draw(passage: Said[]): HTMLElement {
		const element = document.createElement('span');
		element.className = 'cm-distill-passage';
		if (passage.length === 0) element.append('…');
		let isOnLine = false;
		for (const { id, text, below, lean, isOpen, isCase } of passage) {
			if (isCase && isOnLine) element.append(document.createElement('br'));
			const what = lean === undefined ? 'the explanation' : 'the Lean';
			if (below.length > 0 || lean !== undefined)
				element.append(
					mark(what, id, isOpen, () => this.fold({ kind: 'explanation', id, isOpen: !isOpen }))
				);
			element.append(generated(text), ' ');
			if (isOpen && below.length > 0) element.append(this.draw(below));
			if (isOpen && lean !== undefined) {
				const code = document.createElement('code');
				code.className = 'cm-distill-lean-below';
				code.textContent = lean;
				element.append(code);
			}
			// What is open below a sentence is a block of its own.
			isOnLine = !isOpen;
		}
		return element;
	}
	toDOM(view: EditorView): HTMLElement {
		const element = this.draw(this.passage);
		// A tap is what hovering is elsewhere.
		element.tabIndex = -1;
		const isBetween = this.indent !== undefined;
		if (isBetween) {
			element.classList.add('cm-distill-between', 'cm-distill-step-english');
			element.style.setProperty('--indent', String(this.indent));
		}
		const { write } = this;
		if (write) {
			const name = `Add this ${isBetween ? 'sentence' : 'explanation'} to the proof`;
			const add = button('cm-distill-all-btn cm-distill-write', name, 'Add to proof', () =>
				write(view)
			);
			// After the words that it adds, and not after the reason for them
			const words = isBetween && element.querySelector(':scope > .cm-distill-generated');
			if (words) words.after(add);
			else element.append(add);
		}
		return element;
	}
}

/** All that `ProofWidget` shows, and so all that it has to be drawn again for. */
const proofLine = (tree: ProofTree) => ({
	declId: tree.declId,
	lead: mainParts(tree).every((p) => p.isClosed) ? tree.lead : [],
	isAsWritten: tree.isAsWritten,
	canClose: tree.parts.some((p) => p.canClose),
	canExplain: tree.explanations.length + tree.between.length > 0
});

/** What can be done with a whole proof, and what its closed parts show together */
export class ProofWidget extends TreeWidget {
	readonly line: ReturnType<typeof proofLine>;
	constructor(tree: ProofTree, fold: OnFold) {
		const line = proofLine(tree);
		super(line, fold);
		this.line = line;
	}
	set(to: 'written' | 'open' | 'closed'): void {
		this.fold({ kind: 'all', declId: this.line.declId, to });
	}
	toDOM(): HTMLElement {
		const { lead, isAsWritten, canClose, canExplain } = this.line;
		const element = document.createElement('span');
		if (lead.length) element.append(' ', generated(lead));
		const all = document.createElement('span');
		all.className = 'cm-distill-all';
		const add = (label: string, name: string, to: 'written' | 'open' | 'closed') => {
			const b = button('cm-distill-all-btn', name, label, () => this.set(to));
			all.append(b);
			return b;
		};
		add('As written', 'Show the proof as it was written', 'written').disabled = isAsWritten;
		if (canClose) add('Close all', 'Close all parts of the proof', 'closed');
		if (canExplain) add('Open all', 'Open all explanations', 'open');
		element.append(all);
		return element;
	}
}

/** Between two lines of one paragraph */
class SpaceWidget extends WidgetType {
	eq(): boolean {
		return true;
	}
	toDOM(): HTMLElement {
		const element = document.createElement('span');
		element.className = 'cm-distill-space';
		element.textContent = ' ';
		return element;
	}
}
const SPACE = new SpaceWidget();

const KEEP = Decoration.mark({ class: 'cm-distill-keep', inclusiveStart: true });

const posOf = (doc: Text, { line, character }: Part['from']) => doc.line(line + 1).from + character;
/** Whether the editor has the text that the tree is about. */
const isShown = (doc: Text, { line, text }: ProofTree): boolean => {
	if (line >= doc.lines) return false;
	const { from } = doc.line(line + 1);
	const to = from + text.length;
	return to <= doc.length && doc.sliceString(from, to) === text;
};
const isThere = (doc: Text, { line, character }: Part['from']) =>
	line < doc.lines && character <= doc.line(line + 1).length;

const isClosed = ({ entered }: TreeState, part: Part) => part.isClosed && !entered.has(part.id);

function decorate(
	state: TreeState,
	{ doc, readOnly }: EditorState,
	fold: OnFold,
	writeIn: (view: EditorView, id: string) => void
): DecorationSet {
	const out: Range<Decoration>[] = [];
	/** What can be written into the text, where that can be changed at all */
	const writing = (id: string, written: string | undefined) =>
		written === undefined || readOnly ? undefined : (view: EditorView) => writeIn(view, id);
	const add = (pos: number, widget: WidgetType, side: number) =>
		out.push(Decoration.widget({ widget, side }).range(pos));
	for (const tree of state.trees) {
		const { declId, line, parts, explanations, between, runOn } = tree;
		if (!isShown(doc, tree)) continue;
		if (parts.length + explanations.length + between.length > 0) {
			const heading = doc.line(line + 1);
			if (mainParts(tree).length > 0) {
				const isOpen = !isProofClosed(tree);
				add(
					heading.from,
					new MarkWidget(
						{ kind: 'proof', declId, isOpen },
						'the proof',
						fold,
						!canCloseProof(tree)
					),
					-1
				);
			}
			add(heading.to, new ProofWidget(tree, fold), 1);
		}
		/** What is hidden, in order */
		const hidden: [number, number][] = [];
		for (const part of parts) {
			const from = posOf(doc, part.hidden.from);
			const to = posOf(doc, part.hidden.to);
			if (from < (hidden.at(-1)?.[1] ?? -1)) continue;
			const of = { kind: 'part', id: part.id, isOpen: !isClosed(state, part) } as const;
			add(posOf(doc, part.from), new MarkWidget(of, 'this part', fold, !part.canClose), 1);
			if (of.isOpen || from >= to) continue;
			out.push(Decoration.replace({ widget: new ClosedWidget(part, fold) }).range(from, to));
			hidden.push([from, to]);
		}
		const isHidden = (pos: number) => hidden.some(([from, to]) => pos >= from && pos < to);
		const marked = new Set(parts.map((p) => posOf(doc, p.from)).filter((at) => !isHidden(at)));
		for (const e of explanations) {
			const at = posOf(doc, e.from);
			if (isHidden(at)) continue;
			const of = { kind: 'explanation', id: e.id, isOpen: e.isOpen } as const;
			add(at, new MarkWidget(of, 'the explanation', fold), 1);
			marked.add(at);
			if (!e.isOpen) continue;
			const end = posOf(doc, e.to);
			const widget = new PassageWidget(e.passage, fold, writing(e.id, e.written));
			// The space after the sentence would be at the start of the next row.
			const space = doc.sliceString(end, doc.lineAt(end).to).search(/\S|$/);
			if (space > 0) out.push(Decoration.replace({ widget }).range(end, end + space));
			else add(end, widget, 1);
		}
		for (const b of between) {
			const at = posOf(doc, b.at);
			if (isHidden(at)) continue;
			const widget = new PassageWidget([b.said], fold, writing(b.id, b.written), b.at.character);
			const { from } = doc.lineAt(at);
			// Above a line it is one of its own. Cases can also begin within one.
			if (doc.sliceString(from, at).trim()) add(at, widget, -1);
			else out.push(Decoration.widget({ widget, side: -1, block: true }).range(from));
		}
		// A mark is never alone at the end of a row. It has a side after the cursor, which puts it into the decoration around the first word.
		for (const at of marked) {
			const length = doc.sliceString(at, doc.lineAt(at).to).search(/\s|$/);
			if (length > 0) out.push(KEEP.range(at, at + length));
		}
		for (const n of runOn) {
			const here = doc.line(n + 1);
			const from = doc.line(n).to;
			const to = here.from + here.text.search(/\S|$/);
			const isNew = state.newLine !== undefined && doc.lineAt(state.newLine).number === n + 1;
			if (!isNew && !isHidden(from) && !isHidden(to))
				out.push(Decoration.replace({ widget: SPACE }).range(from, to));
		}
	}
	return Decoration.set(out, true);
}

/** Whether an edit goes into the text from `from` to `to`, or adds a line at its start. */
function changesInside(changes: ChangeSet, from: number, to: number): boolean {
	let isInside = false;
	changes.iterChanges((a, b, _c, _d, inserted) => {
		const isNewLine = a === from && inserted.lines > 1;
		if ((b > from && a <= to) || isNewLine) isInside = true;
	});
	return isInside;
}

/** The parts that the cursor or an edit of the author goes into, of those that the reader has closed. One of them can be open, since something in it is wrong, and
it must not close around the cursor as soon as that is repaired. */
function enteredBy(state: TreeState, tr: Transaction): string[] {
	if (tr.annotation(shownAgain) || (!tr.docChanged && !tr.selection)) return [];
	const before = tr.startState.doc;
	return state.trees.flatMap(({ parts }) =>
		parts.flatMap((part) => {
			if (!part.isMeantClosed || state.entered.has(part.id) || !isThere(before, part.hidden.to))
				return [];
			const from = posOf(before, part.hidden.from);
			const to = posOf(before, part.hidden.to);
			const [start, end] = [tr.changes.mapPos(from), tr.changes.mapPos(to)];
			const { main } = tr.newSelection;
			const isIn = main.from > start && main.to < end;
			// After the heading of the author, the next word belongs to the part.
			const hasHeading = part.hidden.from.character !== part.from.character;
			const goesOn = hasHeading && tr.docChanged && tr.changes.touchesRange(from, from) !== false;
			return isIn || goesOn || changesInside(tr.changes, from, to) ? [part.id] : [];
		})
	);
}

/** The line that the author has just begun, until the cursor leaves it. */
function newLineAfter(value: TreeState, tr: Transaction): number | undefined {
	if (tr.annotation(shownAgain)) return value.newLine && tr.changes.mapPos(value.newLine);
	const { doc } = tr.state;
	const { head } = tr.newSelection.main;
	const here = doc.lineAt(head);
	let line = value.newLine === undefined ? undefined : tr.changes.mapPos(value.newLine, 1);
	tr.changes.iterChanges((_a, _b, from, to, inserted) => {
		if (inserted.lines > 1 && from <= head && to >= here.from) line = here.from;
	});
	return line !== undefined && doc.lineAt(line).number === here.number ? here.from : undefined;
}

/** The marks of the proofs, and `fold` is called with what the reader does. */
export function levels(fold: OnFold): { field: StateField<TreeState>; extension: Extension } {
	/** An edit as if the author had typed it, so that one undo takes it back. */
	const writeIn = (view: EditorView, id: string) => {
		const { doc } = view.state;
		for (const tree of view.state.field(field).trees) {
			if (!isShown(doc, tree)) continue;
			const e = tree.explanations.find((one) => one.id === id);
			const b = tree.between.find((one) => one.id === id);
			const written = e?.written ?? b?.written;
			const place = e ?? (b && { from: b.at, to: b.at });
			if (written === undefined || !place) continue;
			const [from, to] = [posOf(doc, place.from), posOf(doc, place.to)];
			const line = doc.lineAt(from);
			// What begins a line is under what comes before it, and anything else goes on in its line.
			const before = doc.sliceString(line.from, from);
			const after = e ? '' : before.trim() ? ' ' : `\n${before}`;
			view.dispatch({
				changes: { from, to, insert: written + after },
				selection: { anchor: from + written.length },
				userEvent: 'input'
			});
			view.focus();
		}
	};
	const field = StateField.define<TreeState>({
		create: () => ({ trees: [], entered: new Set(), decorations: Decoration.none }),
		update(value, tr) {
			let next = value;
			const entered = enteredBy(value, tr);
			if (entered.length) next = { ...next, entered: new Set([...next.entered, ...entered]) };
			const newLine = newLineAfter(value, tr);
			if (newLine !== value.newLine) next = { ...next, newLine };
			for (const e of tr.effects) {
				if (!e.is(setTrees)) continue;
				// Until the page has heard of it, a part that is still closed there is open here.
				const waiting = e.value.flatMap(({ parts }) =>
					parts.filter((p) => p.isMeantClosed && next.entered.has(p.id)).map((p) => p.id)
				);
				next = { ...next, trees: e.value, entered: new Set(waiting) };
			}
			if (next === value && !tr.docChanged) return value;
			if (!tr.docChanged || next.trees !== value.trees)
				return { ...next, decorations: decorate(next, tr.state, fold, writeIn) };
			// The tree of the new text comes next. Until then, only what the edit goes into changes.
			const decorations = value.decorations.map(tr.changes).update({
				filter: (_from, _to, { spec }) =>
					!(spec.widget instanceof ClosedWidget && entered.includes(spec.widget.part.id))
			});
			return { ...next, decorations };
		},
		provide: (f) => [
			EditorView.decorations.from(f, (s) => s.decorations),
			// The cursor goes over the space between two lines as over any other.
			EditorView.atomicRanges.of((view) => {
				const spaces: Range<Decoration>[] = [];
				view.state.field(f).decorations.between(0, view.state.doc.length, (from, to, value) => {
					if (value.spec.widget === SPACE && to > from) spaces.push(value.range(from, to));
				});
				return Decoration.set(spaces);
			})
		]
	});
	const tell = EditorView.updateListener.of(({ state, startState }) => {
		const [before, now] = [startState.field(field).entered, state.field(field).entered];
		const ids = [...now].filter((id) => !before.has(id));
		if (ids.length) fold({ kind: 'enter', ids });
	});
	/** Closes the proof at the cursor, or opens it again. */
	const toggle = (view: EditorView): boolean => {
		const { trees } = view.state.field(field);
		const line = view.state.doc.lineAt(view.state.selection.main.head).number - 1;
		const tree =
			trees.findLast((t) => t.line <= line) ?? (trees.length === 1 ? trees[0] : undefined);
		if (!tree || !canCloseProof(tree)) return false;
		fold({ kind: 'proof', declId: tree.declId, isOpen: isProofClosed(tree) });
		return true;
	};
	return { field, extension: [field, tell, keymap.of([{ key: 'Mod-Alt-o', run: toggle }])] };
}
