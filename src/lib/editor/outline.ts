/**
 * The outline of a proof: only its main line, with the proofs of its claims, cases and directions
 * folded away.
 *
 * What is inside what comes from the steps that Lean returns. Folding is a matter of the view: the
 * text, the cursor and undo know nothing of it. A part opens when the cursor or an edit goes into it,
 * and when something in it is not proved.
 */
import {
	Annotation,
	StateEffect,
	StateField,
	type ChangeSet,
	type EditorState,
	type Extension,
	type Range,
	type Transaction
} from '@codemirror/state';
import { Decoration, EditorView, keymap, WidgetType, type DecorationSet } from '@codemirror/view';
import type { Diagnostic } from '../lean/client.ts';
import {
	getStepAtPath,
	isBlankStep,
	type BlockDocument,
	type DeclBlock,
	type ProjectedView,
	type StepNode
} from '../document/types.ts';
import { UNEXPLAINED } from '../document/reconcile.ts';

/** A step with steps inside it. Lines count from 0, and the inner ones are `from` to `to`. */
export interface Part {
	id: string;
	/** The line that stays, which says what is proved inside. */
	head: number;
	from: number;
	to: number;
	/** How many steps are inside. */
	count: number;
	/** Something inside is wrong, not proved, or not explained. */
	isOpen: boolean;
}

/** The parts of one proof, and the line of its "Proof." */
export interface ProofOutline {
	declId: string;
	line: number;
	parts: Part[];
}

const isOpenNode = (step: StepNode): boolean =>
	['error', 'unresolved', 'admitted'].includes(step.status) ||
	step.kind === 'gap' ||
	UNEXPLAINED.has(step.kind) ||
	Boolean(step.leanSection?.closer.length) ||
	(step.language === 'lean' && step.rawLines.length > 0 && !step.englishLines?.length);

/** A step on screen, in the order of the page. */
interface ShownStep {
	id: string;
	depth: number;
	from: number;
	to: number;
	isOpen: boolean;
}

/** The outlines of the proofs in `proj`. `problems` are the diagnostics, by lines of the view. */
export function outlinesOf(
	doc: BlockDocument,
	proj: ProjectedView,
	problems: Diagnostic[] = []
): ProofOutline[] {
	const shownIn = new Map<DeclBlock, ShownStep[]>();
	const lineOfProof = new Map<DeclBlock, number>();
	proj.owners.forEach((owner, line) => {
		const decl = doc.blocks[owner.blockIdx];
		if (decl?.kind !== 'declaration') return;
		if (owner.kind === 'header') {
			// The last line of a header is the "proof" that opens the proof.
			lineOfProof.set(decl, line);
			return;
		}
		const step = owner.stepPath && getStepAtPath(decl.steps, owner.stepPath);
		if (!step || owner.kind === 'detail' || isBlankStep(step)) return;
		const shown = shownIn.get(decl) ?? [];
		shownIn.set(decl, shown);
		const index = (step.parts ?? []).findIndex(
			(p) => owner.lineOffset >= p.from && owner.lineOffset <= p.to
		);
		const part = step.parts?.[index];
		const id = part ? `${step.id}/${index}` : step.id;
		const last = shown.at(-1);
		if (last?.id === id) last.to = line;
		else
			shown.push({
				id,
				depth: owner.stepPath!.length - 1 + (part?.depth ?? 0),
				from: line,
				to: line,
				isOpen: part ? part.isOpen : isOpenNode(step)
			});
	});
	return [...shownIn].flatMap(([decl, shown]) => {
		const line = lineOfProof.get(decl);
		const isProblem = (d: Diagnostic) => d.severity === 1 || (d.severity === 2 && !decl.isVerified);
		const lines = problems.filter(isProblem).map((d) => d.range.start.line);
		const parts = shown.flatMap((head, i): Part[] => {
			const next = shown.findIndex((s, j) => j > i && s.depth <= head.depth);
			const inside = shown.slice(i + 1, next < 0 ? undefined : next);
			if (inside.length === 0) return [];
			const [from, to] = [head.to + 1, inside.at(-1)!.to];
			const isOpen =
				head.isOpen ||
				inside.some((s) => s.isOpen) ||
				lines.some((l) => l >= head.from && l <= to) ||
				(Boolean(decl.endsUnfinished) && next < 0);
			return [{ id: head.id, head: head.to, from, to, count: inside.length, isOpen }];
		});
		return line === undefined || parts.length === 0 ? [] : [{ declId: decl.id, line, parts }];
	});
}

/** Marks a change that the author did not make: the same document, shown again. */
export const shownAgain = Annotation.define<boolean>();

export const setOutlines = StateEffect.define<ProofOutline[]>();
/** Show only the main line of a proof, or all of it. */
const setOutline = StateEffect.define<{ declId: string; on: boolean }>();
const setPart = StateEffect.define<{ id: string; isFolded: boolean }>();

interface OutlineState {
	outlines: ProofOutline[];
	/** The proofs that are shown as outlines. */
	on: ReadonlySet<string>;
	/** The parts of them that are open all the same. */
	opened: ReadonlySet<string>;
	decorations: DecorationSet;
}

const plural = (count: number) => `${count} step${count === 1 ? '' : 's'}`;

class OutlineButton extends WidgetType {
	readonly label: string;
	readonly name: string;
	readonly state: Record<string, string>;
	readonly effect: StateEffect<unknown>;
	constructor(
		label: string,
		name: string,
		state: Record<string, string>,
		effect: StateEffect<unknown>
	) {
		super();
		this.label = label;
		this.name = name;
		this.state = state;
		this.effect = effect;
	}
	eq(other: OutlineButton): boolean {
		return (
			other.label === this.label &&
			other.name === this.name &&
			JSON.stringify([other.state, other.effect.value]) ===
				JSON.stringify([this.state, this.effect.value])
		);
	}
	toDOM(view: EditorView): HTMLElement {
		const button = document.createElement('button');
		button.type = 'button';
		button.className = 'cm-distill-outline-btn';
		button.textContent = this.label;
		button.title = this.name;
		button.setAttribute('aria-label', this.name);
		for (const [name, value] of Object.entries(this.state)) button.setAttribute(name, value);
		// The cursor stays where it is.
		button.addEventListener('mousedown', (e) => e.preventDefault());
		button.addEventListener('click', () => view.dispatch({ effects: this.effect }));
		return button;
	}
	ignoreEvent(): boolean {
		return true;
	}
}

const isFolded = (state: OutlineState, outline: ProofOutline, part: Part): boolean =>
	state.on.has(outline.declId) && !part.isOpen && !state.opened.has(part.id);

function decorate(state: OutlineState, { doc }: EditorState): DecorationSet {
	const out: Range<Decoration>[] = [];
	for (const outline of state.outlines) {
		if (outline.parts.some((p) => p.to >= doc.lines)) continue;
		const isOn = state.on.has(outline.declId);
		if (isOn || outline.parts.some((p) => !p.isOpen)) {
			const widget = new OutlineButton(
				'Outline',
				isOn ? 'Show the whole proof (Ctrl+Alt+O)' : 'Show only the main line (Ctrl+Alt+O)',
				{ 'aria-pressed': String(isOn) },
				setOutline.of({ declId: outline.declId, on: !isOn })
			);
			out.push(Decoration.widget({ widget, side: 1 }).range(doc.line(outline.line + 1).to));
		}
		if (!isOn) continue;
		let hiddenTo = -1;
		for (const part of outline.parts) {
			if (part.isOpen || part.head <= hiddenTo) continue;
			const folded = isFolded(state, outline, part);
			const widget = new OutlineButton(
				`${folded ? '▸' : '▾'} ${plural(part.count)}`,
				`${folded ? 'Show' : 'Hide'} ${plural(part.count)}`,
				{ 'aria-expanded': String(!folded) },
				setPart.of({ id: part.id, isFolded: !folded })
			);
			const end = doc.line(part.head + 1).to;
			if (folded) {
				out.push(Decoration.replace({ widget }).range(end, doc.line(part.to + 1).to));
				hiddenTo = part.to;
			} else out.push(Decoration.widget({ widget, side: 1 }).range(end));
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

/** The folded parts that the cursor or an edit of the author goes into. */
function entered(state: OutlineState, tr: Transaction): string[] {
	if (tr.annotation(shownAgain) || (!tr.docChanged && !tr.selection)) return [];
	const before = tr.startState.doc;
	return state.outlines.flatMap((outline) =>
		outline.parts.flatMap((part) => {
			if (!isFolded(state, outline, part) || part.to >= before.lines) return [];
			const from = before.line(part.head + 1).to;
			const to = before.line(part.to + 1).to;
			const [start, end] = [tr.changes.mapPos(from), tr.changes.mapPos(to)];
			const { main } = tr.newSelection;
			const isIn = main.from > start && main.to <= end;
			return isIn || changesInside(tr.changes, from, to) ? [part.id] : [];
		})
	);
}

export const outlineField = StateField.define<OutlineState>({
	create: () => ({ outlines: [], on: new Set(), opened: new Set(), decorations: Decoration.none }),
	update(value, tr) {
		let next = value;
		const open = (ids: string[]) => {
			if (ids.length) next = { ...next, opened: new Set([...next.opened, ...ids]) };
		};
		open(entered(value, tr));
		for (const e of tr.effects) {
			if (e.is(setOutlines)) {
				const wasFolded = new Set(
					next.outlines.flatMap((o) => o.parts.filter((p) => isFolded(next, o, p)).map((p) => p.id))
				);
				next = { ...next, outlines: e.value };
				open(
					e.value.flatMap((o) =>
						o.parts.filter((p) => p.isOpen && wasFolded.has(p.id)).map((p) => p.id)
					)
				);
			} else if (e.is(setOutline)) {
				const { declId, on } = e.value;
				const own = next.outlines.find((o) => o.declId === declId)?.parts.map((p) => p.id) ?? [];
				const others = [...next.on].filter((id) => id !== declId);
				next = {
					...next,
					on: new Set(on ? [...others, declId] : others),
					opened: new Set([...next.opened].filter((id) => !own.includes(id)))
				};
			} else if (e.is(setPart)) {
				const { id, isFolded } = e.value;
				const others = [...next.opened].filter((o) => o !== id);
				next = { ...next, opened: new Set(isFolded ? others : [...others, id]) };
			}
		}
		if (next !== value) return { ...next, decorations: decorate(next, tr.state) };
		// The outlines for the new text come next.
		return tr.docChanged ? { ...value, decorations: value.decorations.map(tr.changes) } : value;
	},
	provide: (field) => EditorView.decorations.from(field, (s) => s.decorations)
});

/** Show the proof at the cursor as an outline, or all of it again. */
function toggleOutline(view: EditorView): boolean {
	const { outlines, on } = view.state.field(outlineField);
	const line = view.state.doc.lineAt(view.state.selection.main.head).number - 1;
	const outline =
		outlines.findLast((o) => o.line <= line) ?? (outlines.length === 1 ? outlines[0] : undefined);
	if (!outline) return false;
	view.dispatch({
		effects: setOutline.of({ declId: outline.declId, on: !on.has(outline.declId) })
	});
	return true;
}

export const outline: Extension = [
	outlineField,
	keymap.of([{ key: 'Mod-Alt-o', run: toggleOutline }])
];
