/**
 * The parts of proofs in the Document view: what is closed says what it shows, and what is open can be closed where it begins.
 *
 * What the levels are, and what is open, is decided in `document/levels.ts`. Here it is drawn. The text of the author stays in
 * the editor, so the cursor, undo and an edit know nothing of it. A part opens when the cursor or an edit goes into it.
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
import type { TextPart } from '../lean/client.ts';
import type { LevelChange, OpenSet, Part, PartStatus, ProofLevels } from '../document/levels.ts';
import { segmentsFromParts } from '../richText/parse.ts';
import { renderSegments } from '../richText/render.ts';

/** Marks a change that the author did not make: the same document, shown again. */
export const shownAgain = Annotation.define<boolean>();

export const setLevels = StateEffect.define<ProofLevels[]>();

type OnChange = (change: LevelChange) => void;

interface LevelState {
	proofs: ProofLevels[];
	/** The parts that something has just gone into. The page hears of it, and then they are open in `proofs`. */
	entered: ReadonlySet<string>;
	decorations: DecorationSet;
}

const plural = (count: number) => `${count} step${count === 1 ? '' : 's'}`;

const BADGES: Record<PartStatus, { label: string; tip: string } | undefined> = {
	shown: undefined,
	given: {
		label: 'Builds on a step not shown yet',
		tip: 'This follows, but from an earlier step that has not been shown yet.'
	},
	unexplained: { label: 'In Lean', tip: 'A step in this part has no explanation in English.' },
	open: { label: 'Not shown', tip: 'Something in this part has not been shown yet.' },
	error: { label: 'Has a mistake', tip: 'Something in this part is wrong, or cannot be read.' }
};

function button(name: string, label: string, onclick: () => void): HTMLButtonElement {
	const element = document.createElement('button');
	element.type = 'button';
	element.textContent = label;
	element.title = name;
	element.setAttribute('aria-label', name);
	// The cursor stays where it is.
	element.addEventListener('mousedown', (e) => e.preventDefault());
	element.addEventListener('click', onclick);
	return element;
}

const sentence = (className: string, text: TextPart[]): HTMLElement => {
	const element = document.createElement('span');
	element.className = className;
	element.append(renderSegments(segmentsFromParts(text)));
	return element;
};

/** A widget is drawn again only if what it shows has changed. */
abstract class LevelWidget extends WidgetType {
	readonly key: string;
	readonly change: OnChange;
	constructor(key: unknown, change: OnChange) {
		super();
		this.key = JSON.stringify(key);
		this.change = change;
	}
	eq(other: LevelWidget): boolean {
		return other.constructor === this.constructor && other.key === this.key;
	}
	ignoreEvent(): boolean {
		return true;
	}
}

/** "− Outline +" next to "Proof.", and the way back to the text of the author */
export class LevelControl extends LevelWidget {
	readonly proof: ProofLevels;
	constructor(proof: ProofLevels, change: OnChange) {
		const set = (s?: OpenSet) => s && [s.label, s.isMarked, [...s.open]];
		super([proof.declId, proof.label, proof.isMarked, set(proof.less), set(proof.more)], change);
		this.proof = proof;
	}
	/** Shows less or more, if there is such a level. */
	go(to: OpenSet | undefined): void {
		if (to) this.change({ kind: 'set', declId: this.proof.declId, to });
	}
	toDOM(): HTMLElement {
		const { less, more, label } = this.proof;
		const group = document.createElement('span');
		group.className = 'cm-distill-levels';
		group.setAttribute('role', 'group');
		group.setAttribute('aria-label', 'Level of detail');
		const step = (sign: string, name: string, to?: OpenSet) => {
			const b = button(to ? `${name}: ${to.label}` : name, sign, () => this.go(to));
			b.disabled = !to;
			return b;
		};
		const now = document.createElement('span');
		now.className = 'cm-distill-levels-now';
		now.setAttribute('aria-live', 'polite');
		now.textContent = label;
		group.append(step('−', 'Show less', less), now, step('+', 'Show more', more));
		if (!this.proof.isMarked) return group;
		const written = button('Only what the author wrote (Ctrl+Alt+O)', 'As written', () =>
			this.go(this.proof.written)
		);
		written.className = 'cm-distill-levels-written';
		const both = document.createElement('span');
		both.append(group, written);
		return both;
	}
}

/** What stands for a part, or above it: the triangle, and what the part shows. */
export class PartWidget extends LevelWidget {
	readonly part: Part;
	readonly declId: string;
	/** `mark` is only the triangle, before a heading of the author. */
	readonly place: 'closed' | 'above' | 'mark';
	constructor(declId: string, part: Part, place: PartWidget['place'], change: OnChange) {
		super([declId, part.id, part.said, part.status, part.count, part.isClosed, place], change);
		this.declId = declId;
		this.part = part;
		this.place = place;
	}
	toggle(): void {
		const { id, isClosed } = this.part;
		this.change({ kind: 'part', declId: this.declId, id, isClosed: !isClosed });
	}
	private triangle(): HTMLElement {
		const { isClosed, count } = this.part;
		const name = `${isClosed ? 'Show' : 'Hide'} ${plural(count)}`;
		const b = button(name, isClosed ? '▸' : '▾', () => this.toggle());
		b.className = 'cm-distill-fold-btn cm-distill-part-btn';
		b.setAttribute('aria-expanded', String(!isClosed));
		return b;
	}
	toDOM(): HTMLElement {
		if (this.place === 'mark') return this.triangle();
		const { said, status, count, isClosed } = this.part;
		const element = document.createElement('span');
		element.className = `cm-distill-part cm-distill-part-${this.place}`;
		if (said?.lead.length) element.append(sentence('cm-distill-part-lead', said.lead));
		const row = document.createElement('span');
		row.className = said?.hasHeading || !said ? 'cm-distill-part-rest' : 'cm-distill-part-row';
		if (said && !said.hasHeading) row.append(this.triangle());
		if (said) row.append(sentence('cm-distill-part-said', isClosed ? said.closed : said.open));
		else {
			const steps = document.createElement('span');
			steps.className = 'cm-distill-part-count';
			steps.textContent = plural(count);
			row.append(steps);
		}
		const badge = isClosed ? BADGES[status] : undefined;
		if (badge) {
			const b = document.createElement('span');
			b.className = 'cm-distill-admitted-badge';
			b.textContent = badge.label;
			b.title = badge.tip;
			row.append(b);
		}
		element.append(row);
		if (this.place === 'above') {
			// The row below the heading starts left of the ones that it wraps to.
			const start = document.createElement('span');
			start.className = 'cm-distill-row-start';
			const both = document.createElement('span');
			both.append(element, start);
			return both;
		}
		if (isClosed) {
			row.classList.add('cm-distill-part-link');
			row.addEventListener('mousedown', (e) => e.preventDefault());
			row.addEventListener('click', (e) => {
				if (!(e.target as Element).closest('button')) this.toggle();
			});
		}
		return element;
	}
}

/** What comes after a heading begins a row of its own. */
class BreakWidget extends WidgetType {
	eq(): boolean {
		return true;
	}
	toDOM(): HTMLElement {
		const element = document.createElement('span');
		element.className = 'cm-distill-part-break';
		const start = document.createElement('span');
		start.className = 'cm-distill-row-start';
		const both = document.createElement('span');
		both.append(element, start);
		return both;
	}
}

const posOf = (doc: Text, { line, character }: Part['from']) => doc.line(line + 1).from + character;
const fits = (doc: Text, { hidden: { to } }: Part) =>
	to.line < doc.lines && to.character <= doc.line(to.line + 1).length;

/** Where what is hidden begins. A line without anything before it is hidden with its indentation. */
function startOf(doc: Text, part: Part): number {
	const at = posOf(doc, part.hidden.from);
	const line = doc.lineAt(at);
	if (!line.text.slice(0, at - line.from).trim()) return line.from;
	return Math.min(line.to, at + line.text.slice(at - line.from).search(/\S|$/));
}

const isClosed = ({ entered }: LevelState, part: Part) => part.isClosed && !entered.has(part.id);

function decorate(state: LevelState, { doc }: EditorState, change: OnChange): DecorationSet {
	const out: Range<Decoration>[] = [];
	for (const proof of state.proofs) {
		if (proof.line >= doc.lines || !proof.parts.every((p) => fits(doc, p))) continue;
		if (proof.less || proof.more) {
			const widget = new LevelControl(proof, change);
			out.push(Decoration.widget({ widget, side: 1 }).range(doc.line(proof.line + 1).to));
		}
		if (!proof.isMarked) continue;
		/** How many open parts each line is in */
		const inside = new Map<number, number>();
		/** The lines that go on after the heading of a part */
		const heads = new Set<number>();
		let hiddenTo = -1;
		for (const p of proof.parts) {
			const from = startOf(doc, p);
			const to = posOf(doc, p.hidden.to);
			if (from < hiddenTo) continue;
			const part = { ...p, isClosed: isClosed(state, p) };
			const isHeadWritten = !part.said || part.said.hasHeading;
			if (isHeadWritten) {
				const line = doc.line(part.from.line + 1);
				const start = Math.max(posOf(doc, part.from), line.from + line.text.search(/\S|$/));
				const widget = new PartWidget(proof.declId, part, 'mark', change);
				out.push(Decoration.widget({ widget, side: -2 }).range(start));
			}
			if (part.isClosed) {
				const widget = new PartWidget(proof.declId, part, 'closed', change);
				out.push(Decoration.replace({ widget }).range(from, to));
				hiddenTo = to;
				continue;
			}
			if (!isHeadWritten) {
				const widget = new PartWidget(proof.declId, part, 'above', change);
				out.push(Decoration.widget({ widget, side: -2 }).range(from));
			} else if (from < doc.lineAt(from).to) {
				heads.add(p.hidden.from.line);
				out.push(Decoration.widget({ widget: new BreakWidget(), side: -2 }).range(from));
			}
			const last = lastLineOf(proof, p, doc);
			for (let n = p.hidden.from.line; n <= last; n++) {
				// A line that goes on after a heading belongs to the part, and its first row does not.
				inside.set(
					n,
					(inside.get(n) ?? 0) + (isHeadWritten && doc.line(n + 1).to === from ? 0 : 1)
				);
			}
		}
		for (const [n, count] of inside)
			if (count > 0)
				out.push(
					Decoration.line({
						class: 'cm-distill-inside',
						attributes: { style: `--inside: ${count}${heads.has(n) ? '; --head: 1' : ''}` }
					}).range(doc.line(n + 1).from)
				);
	}
	return Decoration.set(out, true);
}

/** The last line of a part, with the details below it. */
function lastLineOf(proof: ProofLevels, part: Part, doc: Text): number {
	let n = part.hidden.to.line;
	while (proof.detailLines.has(n + 1) && n + 2 <= doc.lines) n++;
	return n;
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

/** The closed parts that the cursor or an edit of the author goes into. */
function enteredBy(state: LevelState, tr: Transaction): string[] {
	if (tr.annotation(shownAgain) || (!tr.docChanged && !tr.selection)) return [];
	const before = tr.startState.doc;
	return state.proofs.flatMap(({ parts }) =>
		parts.flatMap((part) => {
			if (!isClosed(state, part) || !fits(before, part)) return [];
			const from = posOf(before, part.hidden.from);
			const to = posOf(before, part.hidden.to);
			const [start, end] = [tr.changes.mapPos(from), tr.changes.mapPos(to)];
			const { main } = tr.newSelection;
			const isIn = main.from > start && main.to <= end;
			return isIn || changesInside(tr.changes, from, to) ? [part.id] : [];
		})
	);
}

/** The parts of the proofs, and `change` is called with what the reader does. */
export function levels(change: OnChange): { field: StateField<LevelState>; extension: Extension } {
	const field = StateField.define<LevelState>({
		create: () => ({ proofs: [], entered: new Set(), decorations: Decoration.none }),
		update(value, tr) {
			let next = value;
			const entered = enteredBy(value, tr);
			if (entered.length) next = { ...next, entered: new Set([...next.entered, ...entered]) };
			for (const e of tr.effects) {
				if (!e.is(setLevels)) continue;
				// Until the page has heard of it, a part that is still closed there is open here.
				const waiting = e.value.flatMap(({ parts }) =>
					parts.filter((p) => p.isClosed && entered.includes(p.id)).map((p) => p.id)
				);
				next = { ...next, proofs: e.value, entered: new Set(waiting) };
			}
			if (next === value && !tr.docChanged) return value;
			if (!tr.docChanged || next.proofs !== value.proofs)
				return { ...next, decorations: decorate(next, tr.state, change) };
			// The parts of the new text come next. Until then, only what the edit goes into changes.
			const decorations = value.decorations.map(tr.changes).update({
				filter: (_from, _to, { spec }) => !entered.includes(spec.widget?.part?.id)
			});
			return { ...next, decorations };
		},
		provide: (f) => EditorView.decorations.from(f, (s) => s.decorations)
	});
	const tell = EditorView.updateListener.of(({ state, startState }) => {
		const [before, now] = [startState.field(field).entered, state.field(field).entered];
		const ids = [...now].filter((id) => !before.has(id));
		if (ids.length) change({ kind: 'enter', ids });
	});
	/** Closes all parts of the proof at the cursor, or shows it as it was written. */
	const toggle = (view: EditorView): boolean => {
		const { proofs } = view.state.field(field);
		const line = view.state.doc.lineAt(view.state.selection.main.head).number - 1;
		const proof =
			proofs.findLast((p) => p.line <= line) ?? (proofs.length === 1 ? proofs[0] : undefined);
		if (!proof?.top) return false;
		const to = proof.isMarked ? proof.written : proof.top;
		change({ kind: 'set', declId: proof.declId, to });
		return true;
	};
	return { field, extension: [field, tell, keymap.of([{ key: 'Mod-Alt-o', run: toggle }])] };
}
