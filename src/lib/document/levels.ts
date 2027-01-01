/**
 * The levels of detail of a proof, as one tree: the parts that it falls into, the sentences of its author, what these leave
 * to the reader, and what Lean did. See docs/bidirectional/LEVELS.md.
 *
 * Lean says what the parts are and what each of them shows (`ProofPart`). A step with others indented under it is a part,
 * too, and its author has said what it shows. What is open is a matter of the view: the text knows nothing of it.
 */
import type { Diagnostic, TextPart } from '../lean/client.ts';
import {
	findStepNode,
	getStepAtPath,
	isBlankStep,
	isOpenAt,
	lineOfDetail,
	type BlockDocument,
	type DeclBlock,
	type Folds,
	type ProjectedView,
	type StepNode
} from './types.ts';
import type { ProofPart } from '../lean/client.ts';
import { UNEXPLAINED } from './reconcile.ts';
import { setStepExpanded } from './project.ts';

/** The worst that is inside of a part. */
export type PartStatus =
	/** Nothing in it is open. */
	| 'shown'
	/** It follows, but from a step above it that is not shown yet. */
	| 'given'
	/** Something in it is proved, and Distill has no words for it. */
	| 'unexplained'
	| 'open'
	| 'error';
const WORST: PartStatus[] = ['shown', 'given', 'unexplained', 'open', 'error'];
const worse = (a: PartStatus, b: PartStatus): PartStatus =>
	WORST[Math.max(WORST.indexOf(a), WORST.indexOf(b))];

/** Something wrong, not proved or not explained is only closed by a reader who has seen it. */
const isWrong = (status: PartStatus): boolean => WORST.indexOf(status) >= 2;

/** A place in the text of Document view, from 0. */
export interface Place {
	line: number;
	character: number;
}

/** A part of a proof in Document view. */
export interface Part {
	/** From the step that it begins with, so it stays the same when something else is edited. */
	id: string;
	/** How many parts are around it. */
	depth: number;
	/** Where the part begins, with its heading if that is in the text. */
	from: Place;
	/** What is hidden while it is closed. */
	hidden: { from: Place; to: Place };
	/** How many steps are hidden then. */
	count: number;
	/** What it says in place of what is hidden, if Lean has words for it. */
	said?: { lead: TextPart[]; closed: TextPart[]; open: TextPart[]; hasHeading: boolean };
	status: PartStatus;
	isClosed: boolean;
	/** The reader had closed it, and now there is something in it that has to be seen. */
	hasToOpen: boolean;
}

/** The parts of one proof, and what "less" and "more" do in it. */
export interface ProofLevels {
	declId: string;
	/** The line of its "Proof." */
	line: number;
	parts: Part[];
	/** The lines of its details, which are not in the text of the author. */
	detailLines: ReadonlySet<number>;
	/** Whether its parts have headings now. */
	isMarked: boolean;
	/** What the reader sees now. */
	label: string;
	less?: OpenSet;
	more?: OpenSet;
	/** The proof as its author wrote it. */
	written: OpenSet;
	/** With all of its parts closed */
	top?: OpenSet;
}

/** What of a proof is open. */
export interface OpenSet {
	label: string;
	open: ReadonlySet<string>;
	/** The parts have headings. */
	isMarked: boolean;
}

/** What a reader can do. */
export type LevelChange =
	| { kind: 'set'; declId: string; to: OpenSet }
	| { kind: 'part'; declId: string; id: string; isClosed: boolean }
	/** Something goes into these parts: the cursor, an edit or an error. */
	| { kind: 'enter'; ids: string[] };

const statusOf = (step: StepNode): PartStatus => {
	if (step.status === 'error' || step.status === 'unresolved') return 'error';
	if (step.status === 'admitted' || step.kind === 'gap' || step.leanSection?.closer.length)
		return 'open';
	if (
		UNEXPLAINED.has(step.kind) ||
		(step.language === 'lean' && step.rawLines.length > 0 && !step.englishLines?.length)
	)
		return 'unexplained';
	return step.status === 'verified_given_admitted' ? 'given' : 'shown';
};

/** A step on the page, in its order. */
interface ShownStep {
	id: string;
	depth: number;
	from: number;
	to: number;
	status: PartStatus;
}

/** What of a proof is on the page. */
interface ShownProof {
	decl: DeclBlock;
	line?: number;
	steps: ShownStep[];
	/** Where each line of a step is, if the page has it as it is written: by the id of the step. */
	lines: Map<string, Map<number, number>>;
	detailLines: Set<number>;
}

function proofsOn(doc: BlockDocument, proj: ProjectedView): ShownProof[] {
	const proofs = new Map<DeclBlock, ShownProof>();
	proj.owners.forEach((owner, line) => {
		const decl = doc.blocks[owner.blockIdx];
		if (decl?.kind !== 'declaration') return;
		const proof: ShownProof = proofs.get(decl) ?? {
			decl,
			steps: [],
			lines: new Map(),
			detailLines: new Set<number>()
		};
		proofs.set(decl, proof);
		if (owner.kind === 'header') {
			// The last line of a header is the "proof" that opens the proof.
			proof.line = line;
			return;
		}
		if (owner.kind === 'detail') proof.detailLines.add(line);
		const step = owner.stepPath && getStepAtPath(decl.steps, owner.stepPath);
		if (!step || owner.kind === 'detail' || isBlankStep(step)) return;
		if (owner.isRaw) {
			const own = proof.lines.get(step.id) ?? new Map<number, number>();
			proof.lines.set(step.id, own.set(owner.lineOffset, line));
		}
		const index = (step.parts ?? []).findIndex(
			(p) => owner.lineOffset >= p.from && owner.lineOffset <= p.to
		);
		const part = step.parts?.[index];
		const id = part ? `${step.id}/${index}` : step.id;
		const last = proof.steps.at(-1);
		if (last?.id === id) last.to = line;
		else
			proof.steps.push({
				id,
				depth: owner.stepPath!.length - 1 + (part?.depth ?? 0),
				from: line,
				to: line,
				status: part ? (part.isOpen ? 'open' : 'shown') : statusOf(step)
			});
	});
	return [...proofs.values()];
}

type Found = Omit<Part, 'depth' | 'status' | 'isClosed' | 'hasToOpen'> & { isUnfinished?: boolean };

/** The steps that have others indented under them. */
function indentedParts({ steps, decl }: ShownProof, proj: ProjectedView): Found[] {
	return steps.flatMap((head, i): Found[] => {
		const next = steps.findIndex((s, j) => j > i && s.depth <= head.depth);
		const inside = steps.slice(i + 1, next < 0 ? undefined : next);
		if (inside.length === 0) return [];
		const to = inside.at(-1)!.to;
		return [
			{
				id: head.id,
				from: { line: head.from, character: 0 },
				hidden: {
					from: { line: head.to, character: proj.lines[head.to].length },
					to: { line: to, character: proj.lines[to].length }
				},
				count: inside.length,
				isUnfinished: Boolean(decl.endsUnfinished) && next < 0
			}
		];
	});
}

/** The directions and cases that Lean has found, where their sentences are on the page. */
function foundParts({ decl, lines, steps }: ShownProof, proj: ProjectedView): Found[] {
	/** The end of the steps that are indented under `step`. */
	const endOfInside = (step: StepNode): Place | undefined => {
		const i = steps.findIndex((s) => s.id === step.id);
		if (i < 0) return undefined;
		const next = steps.findIndex((s, j) => j > i && s.depth <= steps[i].depth);
		const last = steps.slice(0, next < 0 ? undefined : next).at(-1)!;
		if (last === steps[i]) return undefined;
		return { line: last.to, character: proj.lines[last.to].length };
	};
	const places = new Map<string, { stepId: string; from: Place; to: Place }>();
	const collect = (nodes: StepNode[]) => {
		for (const step of nodes) {
			const end = endOfInside(step);
			for (const s of step.sentences ?? []) {
				const at = ({ line, character }: Place): Place | undefined => {
					const shown = lines.get(step.id)?.get(line);
					if (shown === undefined || character > proj.lines[shown].length) return undefined;
					return { line: shown, character };
				};
				const [from, to] = [at(s.from), at(s.to)];
				const isLast = s === step.sentences?.at(-1);
				if (from && to)
					places.set(s.leanStepId, { stepId: step.id, from, to: (isLast && end) || to });
			}
			collect(step.children);
		}
	};
	collect(decl.steps);
	/** How many parts begin in each step, to tell them apart. */
	const begun = new Map<string, number>();
	const toPart = (part: ProofPart): Found[] => {
		// While somebody types, the sentences of a changed step are not known. The others still say where the part is.
		const there = part.steps.flatMap((id) => places.get(id) ?? []);
		const inside = () => part.children.flatMap(toPart);
		if (there.length === 0) return inside();
		const [first, last] = [there[0], there.at(-1)!];
		const isHead = part.hasHeading && places.has(part.steps[0]);
		// A heading with nothing below it is a sentence, and one that is being changed is none.
		if (part.hasHeading && (!isHead || there.length === 1)) return inside();
		const nth = begun.get(first.stepId) ?? 0;
		begun.set(first.stepId, nth + 1);
		return [
			{
				id: `${first.stepId}:${nth}`,
				from: first.from,
				hidden: { from: isHead ? first.to : first.from, to: last.to },
				count: there.length - (isHead ? 1 : 0),
				said: {
					lead: part.lead,
					// A theorem above it can be unproved, and then no sentence of Distill's own says that this is shown.
					closed: decl.isVerified ? part.shown : part.announced,
					open: part.announced,
					hasHeading: isHead
				},
				isUnfinished: !part.isFinished
			},
			...inside()
		];
	};
	return (decl.parts ?? []).flatMap(toPart);
}

const isBefore = (a: Place, b: Place): boolean =>
	a.line < b.line || (a.line === b.line && a.character < b.character);
const isAround = (outer: Found, inner: Found): boolean =>
	!isBefore(inner.from, outer.hidden.from) && !isBefore(outer.hidden.to, inner.hidden.to);

/** Something in the details that can be opened. Each has a key, which has to be about the step that it is in. */
interface Openable {
	key: string;
	stepId: string;
	line: number;
	detailId?: string;
	/** How many details are around it. */
	depth: number;
	isOpen: boolean;
	opensAtFirst: boolean;
}

/** Whether there is something below a detail that says more than it does: other details, or its Lean. */
export const leanBelow = (detail: StepNode): string | undefined => {
	const lean = detail.leanLines?.join('\n') ?? '';
	const isLean = detail.kind === 'explanation_unavailable' || detail.englishLines?.[0] === lean;
	const isCode = lean.split('\n').some((l) => l.trim() && !l.trim().startsWith('--'));
	return isLean || !isCode || detail.children.length > 0 ? undefined : lean;
};

function openablesOf(steps: StepNode[]): Openable[] {
	const out: Openable[] = [];
	const inDetail = (step: StepNode, detail: StepNode, line: number, depth: number) => {
		if (detail.hasExpansion || detail.children.length > 0 || leanBelow(detail) !== undefined)
			out.push({
				key: `${step.id}>${detail.id}`,
				stepId: step.id,
				line,
				detailId: detail.id,
				depth,
				isOpen: detail.expanded,
				opensAtFirst: Boolean(detail.opensAtFirst)
			});
		for (const c of detail.children) inDetail(step, c, line, depth + 1);
	};
	for (const step of steps) {
		const details = step.children.filter((c) => c.origin === 'generated');
		const lines = new Set(details.map((d) => lineOfDetail(step, d)));
		if (step.hasExpansion && step.children.length === 0) lines.add(0);
		for (const line of lines)
			out.push({
				key: `${step.id}#${line}`,
				stepId: step.id,
				line,
				depth: 0,
				isOpen: isOpenAt(step, line),
				opensAtFirst: Boolean(step.opensAtFirst)
			});
		for (const d of details) inDetail(step, d, lineOfDetail(step, d), 1);
		out.push(...openablesOf(step.children.filter((c) => c.origin === 'authored')));
	}
	return out;
}

const isSubset = (a: ReadonlySet<string>, b: ReadonlySet<string>) => [...a].every((x) => b.has(x));

/** A level of the tree: its name, and what is open in it. */
type Level = Pick<OpenSet, 'label' | 'open'>;

/** Each level opens everything of the one above it, and the next layer of the tree. One that opens nothing new is left out. */
function levelsOf(parts: Part[], openables: Openable[], isMarked: boolean): Level[] {
	const layers = 1 + Math.max(-1, ...parts.map((p) => p.depth));
	const below = 1 + Math.max(-1, ...openables.map((o) => o.depth));
	const nameOf = (level: number): string => {
		if (level === 0 && layers > 0) return 'Outline';
		if (level < layers) return layers > 2 ? `Longer outline ${level}` : 'Longer outline';
		if (level === layers) return isMarked ? 'Whole proof' : 'As written';
		return level === layers + below ? 'All details' : 'With reasons';
	};
	const levels: Level[] = [];
	for (let level = 0; level <= layers + below; level++) {
		const open = new Set([
			...parts.filter((p) => p.depth < level || isWrong(p.status)).map((p) => p.id),
			...openables.filter((o) => o.opensAtFirst || o.depth < level - layers).map((o) => o.key)
		]);
		const next = { label: nameOf(level), open };
		const last = levels.at(-1);
		if (last?.open.size !== open.size) levels.push(next);
		// The proof itself is always one of them.
		else if (level === layers) levels[levels.length - 1] = next;
	}
	return levels;
}

/** The tree of every proof in `proj`. `problems` are the diagnostics, by lines of the view. */
export function proofLevels(
	doc: BlockDocument,
	proj: ProjectedView,
	problems: Diagnostic[] = []
): ProofLevels[] {
	const { closed = {}, marked = [] } = doc.folds ?? {};
	return proofsOn(doc, proj).flatMap((proof): ProofLevels[] => {
		const { decl, line, steps } = proof;
		if (line === undefined) return [];
		const wrong = problems
			.filter((d) => d.severity === 1 || (d.severity === 2 && !decl.isVerified))
			.map((d) => ({ line: d.range.start.line, isError: d.severity === 1 }));
		const found = [...foundParts(proof, proj), ...indentedParts(proof, proj)].sort((a, b) =>
			isBefore(a.from, b.from) ? -1 : isBefore(b.from, a.from) ? 1 : 0
		);
		const parts = found.map((part): Part => {
			const { isUnfinished, ...rest } = part;
			const [first, last] = [part.from.line, part.hidden.to.line];
			let status: PartStatus = isUnfinished ? 'open' : 'shown';
			for (const s of steps) if (s.to >= first && s.from <= last) status = worse(status, s.status);
			for (const w of wrong)
				if (w.line >= first && w.line <= last) status = worse(status, w.isError ? 'error' : 'open');
			const asked = closed[part.id];
			const hasToOpen = asked === 'closed' && isWrong(status);
			return {
				...rest,
				depth: found.filter((other) => other !== part && isAround(other, part)).length,
				status,
				isClosed: asked !== undefined && !hasToOpen,
				hasToOpen
			};
		});
		const openables = openablesOf(decl.steps);
		if (parts.length === 0 && openables.length === 0) return [];
		const isMarked =
			parts.length > 0 && (marked.includes(decl.id) || parts.some((p) => p.isClosed));
		const levels = levelsOf(parts, openables, isMarked);
		const isSeen = (p: Part) =>
			!p.isClosed && !parts.some((other) => other !== p && other.isClosed && isAround(other, p));
		const now: ReadonlySet<string> = new Set([
			...parts.filter(isSeen).map((p) => p.id),
			...openables.filter((o) => o.isOpen).map((o) => o.key)
		]);
		const at = levels.find((l) => l.open.size === now.size && isSubset(l.open, now));
		// "More" opens the next layer that is not all open, and "less" closes the last one that is open somewhere. So what a
		// reader has opened by hand stays open with "more", and nothing that they have closed opens with "less".
		const next = levels.find((l) => !isSubset(l.open, now));
		const before = levels.findLast((l) => !isSubset(now, l.open));
		/** Nothing goes with "more", so the headings stay. Only the first outline brings them. */
		const to = (level: Level | undefined, open: (l: Level) => Iterable<string>) =>
			level && {
				label: level.label,
				open: new Set(open(level)),
				isMarked: isMarked || parts.some((p) => !level.open.has(p.id))
			};
		const allParts = parts.map((p) => p.id);
		const top = parts.some((p) => !levels[0].open.has(p.id)) ? levels[0] : undefined;
		return [
			{
				declId: decl.id,
				line,
				parts,
				detailLines: proof.detailLines,
				isMarked,
				label: at?.label ?? 'Your own view',
				less: to(before, (l) => [...now].filter((id) => l.open.has(id))),
				more: to(next, (l) => [...now, ...l.open]),
				written: {
					label: 'As written',
					open: new Set([
						...allParts,
						...openables.filter((o) => o.opensAtFirst).map((o) => o.key)
					]),
					isMarked: false
				},
				top: top && { ...top, isMarked: true }
			}
		];
	});
}

/** The document after the reader has opened or closed something. Its text is the same. */
export function changeLevel(
	doc: BlockDocument,
	proofs: ProofLevels[],
	change: LevelChange
): BlockDocument {
	const folds: Folds = doc.folds ?? { closed: {}, marked: [] };
	const closed = { ...folds.closed };
	if (change.kind === 'enter') {
		for (const id of change.ids) delete closed[id];
		return { ...doc, folds: { ...folds, closed, marked: markedBy(proofs, change.ids, folds) } };
	}
	const proof = proofs.find((p) => p.declId === change.declId);
	const block = doc.blocks.find((b) => b.id === change.declId);
	if (!proof || block?.kind !== 'declaration') return doc;
	const others = folds.marked.filter((id) => id !== change.declId);
	if (change.kind === 'part') {
		const part = proof.parts.find((p) => p.id === change.id);
		if (!part) return doc;
		if (change.isClosed) closed[part.id] = isWrong(part.status) ? 'anyway' : 'closed';
		else delete closed[part.id];
		return { ...doc, folds: { closed, marked: [...others, change.declId] } };
	}
	const { open, isMarked } = change.to;
	for (const { id } of proof.parts)
		if (open.has(id)) delete closed[id];
		else closed[id] = 'closed';
	const next: BlockDocument = {
		...doc,
		folds: { closed, marked: isMarked ? [...others, change.declId] : others }
	};
	return openablesOf(block.steps)
		.filter((o) => o.isOpen !== open.has(o.key))
		.reduce((d, o) => setStepExpanded(d, o.stepId, o.line, o.detailId, open.has(o.key)), next);
}

/** A part that opens by itself keeps its heading, so that it can be closed again where it was. */
const markedBy = (proofs: ProofLevels[], ids: string[], { marked }: Folds): string[] => [
	...new Set([
		...marked,
		...proofs.filter((p) => p.parts.some((q) => ids.includes(q.id))).map((p) => p.declId)
	])
];

/** The open steps and details whose content Lean has not sent yet. */
export function toLoad(
	doc: BlockDocument
): { declName: string; stepId: string; detailId?: string; leanId: string }[] {
	return doc.blocks.flatMap((block) => {
		if (block.kind !== 'declaration') return [];
		return openablesOf(block.steps).flatMap((o) => {
			const step = findStepNode(block.steps, o.stepId);
			const node = o.detailId ? step && findStepNode(step.children, o.detailId) : step;
			if (!o.isOpen || !node?.hasExpansion || node.children.length > 0) return [];
			const leanId = o.detailId ?? step?.leanStepId;
			return leanId
				? [{ declName: block.declName, stepId: o.stepId, detailId: o.detailId, leanId }]
				: [];
		});
	});
}
