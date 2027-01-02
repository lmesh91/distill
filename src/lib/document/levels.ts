/**
 * A proof with its levels of detail, as one tree. At first it is what the author has written, and nothing else.
 * See docs/bidirectional/LEVELS.md.
 *
 * - A part is what the author has written for a direction, a case, or a claim with a proof of its own. Closing it puts one
 *   sentence in its place, which Lean has made from the part (`ProofPart`).
 * - An explanation is what a sentence leaves to the reader. Opening it puts a passage after the sentence.
 *
 * What is open is a matter of the view: the text of the author knows nothing of it, and nothing here is part of that text.
 */
import type { Diagnostic, ProofPart, TextPart } from '../lean/client.ts';
import {
	getStepAtPath,
	isBlankStep,
	leadingWhitespace,
	lineOfDetail,
	type BlockDocument,
	type DeclBlock,
	type Folds,
	type ProjectedView,
	type StepNode
} from './types.ts';
import { UNEXPLAINED } from './reconcile.ts';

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
const canClose = (status: PartStatus): boolean => status !== 'open' && status !== 'error';
const worse = (a: PartStatus, b: PartStatus): PartStatus =>
	WORST[Math.max(WORST.indexOf(a), WORST.indexOf(b))];

/** A place in the text of Document view, from 0. */
export interface Place {
	line: number;
	character: number;
}

/** What the author has written for one part of a proof. */
export interface Part {
	/** From the step that it begins with, so it stays the same when something else is edited. */
	id: string;
	/** How many parts are around it. */
	depth: number;
	/** Where the part begins. Its mark is there. */
	from: Place;
	/** What is hidden while it is closed. What the author has written before that is its heading, and stays. */
	hidden: { from: Place; to: Place };
	/** What stands in its place. All of it is from Distill, and none of it is in the text of the author. */
	closed: TextPart[];
	status: PartStatus;
	/** What is not proved, or wrong, is never hidden. So a part with that in it stays open, and so does every part around it. */
	canClose: boolean;
	/** The reader has closed it. If it has to stay open, it closes again once it can, unless somebody has gone into it since. */
	isMeantClosed: boolean;
	isClosed: boolean;
}

/** A sentence that Distill has written, in a passage below one of the author. */
export interface Said {
	id: string;
	text: TextPart[];
	/** More sentences below it. Without any, there is nothing to open: the Lean that does it is in Code view, and never on this page. */
	below: Said[];
	/** It only says what a theorem is, as "a prime that divides a power divides its base" does. */
	isFact?: true;
	isOpen: boolean;
	/** "In the case where x ∈ A:" begins a line, so that the cases are below each other. */
	isCase?: true;
}

/** What a sentence of the author leaves to the reader. */
export interface Explanation {
	id: string;
	/** Where the sentence begins, which is where the mark is. */
	from: Place;
	/** Where it ends. The passage comes after that, and never into a sentence. */
	to: Place;
	passage: Said[];
	/** The passage as the author could have written it in the place of the sentence, if it can be. */
	written?: string;
	isOpen: boolean;
	stepId: string;
	/** What Lean has not sent yet. */
	missing: { stepId: string; leanId: string }[];
}

/** A sentence of Distill's own between two of the author, which stands for itself: "Either n = 2 or n ≥ 3." What is below it is why that is so. */
export interface Between {
	id: string;
	/** What it comes before. */
	at: Place;
	said: Said;
	/** It as the author could have written it there, if it can be. */
	written?: string;
}

export interface ProofTree {
	declId: string;
	declName: string;
	/** The line of its "Proof." */
	line: number;
	/** The lines from there to its last step. The editor can have another text for a moment, and then the places are not about it. */
	text: string;
	parts: Part[];
	explanations: Explanation[];
	/** What the cases rest on, before the first of them, where the author has not said it */
	between: Between[];
	/** What the parts show together, while all of them are closed: "We show both directions." */
	lead: TextPart[];
	/** The lines that go on in the paragraph of the line above them. */
	runOn: ReadonlySet<number>;
	/** Nothing was opened or closed in it. */
	isAsWritten: boolean;
}

/** What a reader can do. */
export type Fold =
	| { kind: 'part'; id: string; isOpen: boolean }
	| { kind: 'explanation'; id: string; isOpen: boolean }
	/** The whole proof: what is left of it is its main parts, closed. */
	| { kind: 'proof'; declId: string; isOpen: boolean }
	| { kind: 'all'; declId: string; to: 'written' | 'open' | 'closed' }
	/** The cursor or an edit goes into these parts. */
	| { kind: 'enter'; ids: string[] };

const statusOf = (step: StepNode): PartStatus => {
	if (step.status === 'error' || step.status === 'unresolved') return 'error';
	if (
		// Nobody knows yet whether an edited step is right, so it is not hidden.
		step.status === 'pending' ||
		step.status === 'admitted' ||
		step.kind === 'gap' ||
		step.leanSection?.closer.some((l) => l.trim() === 'sorry')
	)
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
	step: StepNode;
	depth: number;
	/** Which step at the outer level it is, or is in */
	top: number;
	from: number;
	to: number;
	status: PartStatus;
}

/** What of a proof is on the page. */
interface ShownProof {
	decl: DeclBlock;
	line?: number;
	steps: ShownStep[];
	/** The line of each line of a step, by the id of the step. */
	lines: Map<string, number[]>;
}

function proofsOn(doc: BlockDocument, proj: ProjectedView): ShownProof[] {
	const proofs = new Map<DeclBlock, ShownProof>();
	proj.owners.forEach((owner, line) => {
		const decl = doc.blocks[owner.blockIdx];
		if (decl?.kind !== 'declaration') return;
		const proof: ShownProof = proofs.get(decl) ?? { decl, steps: [], lines: new Map() };
		proofs.set(decl, proof);
		if (owner.kind === 'header') {
			// The last line of a header is the "proof" that opens the proof.
			proof.line = line;
			return;
		}
		const step = owner.stepPath && getStepAtPath(decl.steps, owner.stepPath);
		if (!step || isBlankStep(step)) return;
		const own = proof.lines.get(step.id) ?? [];
		own[owner.lineOffset] = line;
		proof.lines.set(step.id, own);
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
				step,
				depth: owner.stepPath!.length - 1 + (part?.depth ?? 0),
				top: owner.stepPath![0],
				from: line,
				to: line,
				status: part ? (part.isOpen ? 'open' : 'shown') : statusOf(step)
			});
	});
	return [...proofs.values()];
}

/** A sentence of the author on the page, with the steps that are indented under it. */
interface ShownSentence {
	stepId: string;
	from: Place;
	to: Place;
	end: Place;
}

const startOf = (proj: ProjectedView, line: number): Place => ({
	line,
	character: leadingWhitespace(proj.lines[line]).length
});
const endOf = (proj: ProjectedView, line: number): Place => ({
	line,
	character: proj.lines[line].trimEnd().length
});

/** Where the sentences are that the author has written in English, by the ids that Lean has for them. */
function sentencesOn(
	{ steps, lines }: ShownProof,
	proj: ProjectedView
): Map<string, ShownSentence> {
	const found = new Map<string, ShownSentence>();
	steps.forEach(({ step, depth }, i) => {
		const next = steps.findIndex((s, j) => j > i && s.depth <= depth);
		const last = steps.slice(i, next < 0 ? undefined : next).at(-1)!;
		for (const s of step.sentences ?? []) {
			const at = ({ line, character }: Place): Place | undefined => {
				const shown = lines.get(step.id)?.[line];
				return shown === undefined || character > proj.lines[shown].length
					? undefined
					: { line: shown, character };
			};
			const [from, to] = [at(s.from), at(s.to)];
			if (!from || !to) continue;
			const isLast = s === step.sentences!.at(-1);
			const end = isLast && last !== steps[i] ? endOf(proj, last.to) : to;
			found.set(s.leanStepId, { stepId: step.id, from, to, end });
		}
	});
	return found;
}

type Found = Omit<Part, 'depth' | 'status' | 'canClose' | 'isMeantClosed' | 'isClosed'> & {
	isUnfinished: boolean;
	/** What is true of it in any case, for `closed` */
	announced: TextPart[];
	/** It is one of several cases, and begins with what it is about. */
	isCase: boolean;
};

/** A sentence, or a line that Distill translates from Lean, with what it leaves to the reader if it has any of that. */
interface Sentence {
	stepId: string;
	from: Place;
	to: Place;
	/** The reader has opened all that is said about it, whenever it comes. */
	isWhole?: boolean;
	explanation?: Explanation;
	/** It begins the first of several cases, and this is what they rest on. */
	allCases?: Between;
}

/** The steps that have others indented under them. Their authors have said what they show. */
function indentedParts({ steps, decl }: ShownProof, proj: ProjectedView): Found[] {
	const cases = new Map(
		(decl.parts ?? []).filter((p) => p.steps.length === 1).map((p) => [p.steps[0], p])
	);
	return steps.flatMap((head, i): Found[] => {
		const next = steps.findIndex((s, j) => j > i && s.depth <= head.depth);
		const last = steps.slice(i, next < 0 ? undefined : next).at(-1)!;
		if (last === head) return [];
		const ids = [...(head.step.sentences ?? []).map((s) => s.leanStepId), head.step.leanStepId];
		const said = ids.flatMap((id) => (id && cases.get(id)) || [])[0];
		return [
			{
				id: head.id,
				from: startOf(proj, head.from),
				hidden: { from: endOf(proj, head.to), to: endOf(proj, last.to) },
				// A claim says itself what its steps show, and a case does not.
				closed: said ? (decl.isVerified ? said.shown : said.announced) : [],
				announced: said?.announced ?? [],
				isCase: Boolean(said),
				isUnfinished: Boolean(decl.endsUnfinished) && next < 0
			}
		];
	});
}

/** The directions and cases that Lean has found, where their sentences are on the page. */
function foundParts(decl: DeclBlock, sentences: Map<string, ShownSentence>): Found[] {
	/** How many parts begin in each step, to tell them apart. */
	const begun = new Map<string, number>();
	const toPart = (part: ProofPart): Found[] => {
		// While somebody types, the sentences of a changed step are not known. The others still say where the part is.
		const there = part.steps.flatMap((id) => sentences.get(id) ?? []);
		const inside = () => part.children.flatMap(toPart);
		if (there.length === 0) return inside();
		const [first, last] = [there[0], there.at(-1)!];
		const isHead = part.hasHeading && sentences.has(part.steps[0]);
		// A heading with nothing below it is a sentence, and one that is being changed is none.
		if (part.hasHeading && (!isHead || there.length === 1)) return inside();
		const nth = begun.get(first.stepId) ?? 0;
		begun.set(first.stepId, nth + 1);
		return [
			{
				id: `${first.stepId}:${nth}`,
				from: first.from,
				hidden: { from: isHead ? first.to : first.from, to: last.end },
				// A theorem above it can be unproved, and then no sentence of Distill's own says that this is shown.
				closed: decl.isVerified ? part.shown : part.announced,
				announced: part.announced,
				isCase: isHead,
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

/** A sentence of Distill's own, by what it says: the numbers of Lean change with every edit. */
const keyOf = (around: string, text: string, taken: Set<string>): string => {
	let key = `${around}>${text}`;
	while (taken.has(key)) key += "'";
	taken.add(key);
	return key;
};

const NO_WORDS = 'Distill has no words for this yet.';

/** Whether there are no words for what Lean did. */
const isOnlyLean = ({ kind, englishLines, leanLines }: StepNode): boolean =>
	kind === 'explanation_unavailable' || (englishLines?.[0] ?? '') === (leanLines?.join('\n') ?? '');

function passageOf(
	details: StepNode[],
	around: string,
	folds: Folds,
	{ isAnnounced = false, isWhole = false } = {}
): Said[] {
	const taken = new Set<string>();
	// What has no words itself can have words below it, and then these are the explanation.
	const inWords = (all: StepNode[]): StepNode[] =>
		all.flatMap((d) => (isOnlyLean(d) && d.children.length > 0 ? inWords(d.children) : [d]));
	return inWords(details).map((detail): Said => {
		const words = detail.englishLines?.[0] ?? '';
		const id = keyOf(around, words, taken);
		// "We show that P." in a passage that is open at first leaves as much open as in the proof.
		const announces = (isAnnounced || Boolean(detail.announces)) && detail.kind === 'goal';
		const below = passageOf(detail.children, id, folds, { isAnnounced: announces, isWhole });
		return {
			id,
			text: isOnlyLean(detail)
				? [{ kind: 'text', text: NO_WORDS }]
				: detail.richText?.length
					? detail.richText
					: [{ kind: 'text', text: words }],
			below,
			...(detail.kind === 'lemma' && below.length === 0 && { isFact: true as const }),
			...(detail.kind === 'branch' && { isCase: true as const }),
			isOpen: folds.opened[id] ?? (announces || isWhole)
		};
	});
}

/** The sentences of a passage for the text of the author, each on a line of its own, if Lean has read all of them in the text as it is now. */
function writtenOf(details: StepNode[], indent: string): string | undefined {
	const lines = details.map((d) =>
		isOnlyLean(d) || !d.isRead || d.loaded === 'before'
			? undefined
			: d.englishLines?.map((l) => l.trim()).join(' ')
	);
	return lines.length > 0 && lines.every(Boolean) ? lines.join(`\n${indent}`) : undefined;
}

/** The sentences with what they leave to the reader. A step that Distill translates from Lean has one for each of its lines. */
function explained(
	{ steps, lines }: ShownProof,
	proj: ProjectedView,
	sentences: Map<string, ShownSentence>,
	{ folds = NOTHING, isAhead = false }: Pick<BlockDocument, 'folds' | 'isAhead'>
): Sentence[] {
	/** The details by the sentence that they are about, whatever step they came with */
	const about = new Map<string, StepNode[]>();
	for (const step of new Set(steps.map((s) => s.step)))
		for (const d of step.children) {
			if (d.origin !== 'generated' || !d.explains || !sentences.has(d.explains)) continue;
			// What another step has found out comes last. A case ends after what is said in it.
			const before = about.get(d.explains) ?? [];
			const isOwn = sentences.get(d.explains)!.stepId === step.id;
			const at = isOwn ? before.filter((b) => step.children.includes(b)).length : before.length;
			about.set(d.explains, before.toSpliced(at, 0, d));
		}
	const seen = new Set<StepNode>();
	return steps.flatMap(({ step }): Sentence[] => {
		if (seen.has(step)) return [];
		seen.add(step);
		const details = step.children.filter((c) => c.origin === 'generated');
		const taken = new Set<string>();
		const explain = (
			from: Place,
			to: Place,
			own: StepNode[],
			isMissing: boolean,
			leanId?: string,
			canWrite = false
		): Sentence => {
			const stepId = step.id;
			const isToLoad = isMissing && !own.some((d) => d.loaded === 'now');
			const words = proj.lines[from.line].slice(
				from.character,
				to.line === from.line ? to.character : undefined
			);
			const id = keyOf(step.id, words, taken);
			const isWhole = folds.whole?.includes(id);
			if (own.length === 0 && !isToLoad) return { stepId, from, to, isWhole };
			const explanation: Explanation = {
				id,
				from,
				to,
				passage: passageOf(own, id, folds, { isWhole }),
				written:
					canWrite && !isAhead
						? writtenOf(own, leadingWhitespace(proj.lines[from.line]))
						: undefined,
				isOpen: folds.opened[id] ?? own.some((d) => d.announces),
				stepId,
				missing: isToLoad && leanId ? [{ stepId, leanId }] : []
			};
			return { stepId, from, to, isWhole, explanation };
		};
		const shown = lines.get(step.id) ?? [];
		if (step.language === 'english' && step.sentences)
			return step.sentences.flatMap((s, i) => {
				const at = sentences.get(s.leanStepId);
				if (!at) return [];
				// What is about no sentence on the page is about the first of them.
				const others =
					i === 0 ? details.filter((d) => !d.explains || !sentences.has(d.explains)) : [];
				const own = [...(about.get(s.leanStepId) ?? []), ...others];
				const all = own.find((d) => d.kind === 'cases');
				// Nobody knows yet what a changed sentence leaves to the reader. What the cases rest on stays in its place until then, and nobody can add it.
				const why = s.isChanged ? [] : own.filter((d) => d !== all);
				// What is indented under a sentence is the proof of what it says, and needs it.
				const canWrite = why.every((d) => d.isCovering) && !isBefore(at.to, at.end);
				// Cases that came from Lean since are shown, too, though in their own place.
				const isMissing =
					Boolean(s.canExpand) && !s.isChanged && !own.some((d) => d.loaded === 'now');
				const sentence = explain(at.from, at.to, why, isMissing, s.leanStepId, canWrite);
				if (!all) return sentence;
				const indent = leadingWhitespace(proj.lines[at.from.line]);
				const [said] = passageOf([all], step.id, folds, { isWhole: sentence.isWhole });
				const written = s.isChanged || isAhead ? undefined : writtenOf([all], indent);
				return { ...sentence, allCases: { id: said.id, at: at.from, said, written } };
			});
		const isOne = step.language === 'english';
		return (isOne ? shown.slice(0, 1) : shown).map((line, i) => {
			const own = isOne ? details : details.filter((d) => lineOfDetail(step, d) === i);
			const canAsk = i === 0 && Boolean(step.hasExpansion) && step.children.length === 0;
			const last = isOne ? shown.at(-1)! : line;
			return explain(startOf(proj, line), endOf(proj, last), own, canAsk, step.leanStepId);
		});
	});
}

/**
 * Gives every place in the text one mark at most. The first sentence of a part has that of the part, so what it leaves to the reader comes with the next one.
 * Where there is none, the part is a single sentence, which need not be closed. Of two parts that begin together, the outer one has the mark. That there are
 * no other cases is about all of them, so it is a sentence before the first.
 */
function withOneMark(
	all: Found[],
	sentences: Sentence[],
	opened: Folds['opened']
): { found: Found[]; explanations: Explanation[]; between: Between[] } {
	const key = ({ line, character }: Place) => `${line}:${character}`;
	const at = new Map(all.toReversed().map((p) => [key(p.from), p]));
	const found = all.filter((p) => at.get(key(p.from)) === p);
	const isIn = ({ from, hidden }: Found, place: Place) =>
		!isBefore(place, from) && isBefore(place, hidden.to);
	const free = sentences.filter((s) => !at.has(key(s.from)));
	const added = new Map<Sentence, Explanation[]>();
	const explanations = (s: Sentence): Explanation[] => [
		...(s.explanation ? [s.explanation] : []),
		...(added.get(s) ?? [])
	];
	const kept = new Set(found);
	for (const s of sentences) {
		const part = at.get(key(s.from));
		if (!part || !s.explanation) continue;
		const next = free.find((f) => isIn(part, f.from));
		if (next) added.set(next, [...(added.get(next) ?? []), s.explanation]);
		else {
			kept.delete(part);
			free.push(s);
		}
	}
	return {
		between: sentences.flatMap((s) => (s.allCases ? [s.allCases] : [])),
		found: found.filter((p) => kept.has(p)),
		explanations: sentences.flatMap((s): Explanation[] => {
			if (!free.includes(s)) return [];
			const own = explanations(s);
			if (own.length === 0) return [];
			const [{ id, written }] = own;
			return [
				{
					id,
					from: s.from,
					to: s.to,
					passage: own.flatMap((e) => e.passage),
					// What came from another sentence is not about this one, and the button adds what is shown.
					written: own.length === 1 && s.explanation ? written : undefined,
					isOpen: opened[id] ?? own.some((e) => e.isOpen),
					stepId: s.stepId,
					missing: own.flatMap((e) => e.missing)
				}
			];
		})
	};
}

/** The lines that go on in the paragraph above them. An empty line begins another one, and so does a part, or what comes after one. */
function runOnLines(
	{ steps }: ShownProof,
	proj: ProjectedView,
	parts: Part[],
	between: Between[]
): Set<number> {
	const begins = new Set([
		...parts.flatMap((p) => [p.from.line, p.hidden.to.line + 1]),
		...between.map((b) => b.at.line)
	]);
	const isText = ({ step }: ShownStep) =>
		(step.language === 'english' || Boolean(step.englishLines?.length)) &&
		step.kind !== 'remark' &&
		!UNEXPLAINED.has(step.kind) &&
		step.status !== 'unresolved';
	const found = new Set<number>();
	const textOn = new Map<number, ShownStep>();
	for (const s of steps) if (isText(s)) for (let n = s.from; n <= s.to; n++) textOn.set(n, s);
	for (const n of textOn.keys()) {
		const [above, here] = [proj.lines[n - 1] ?? '', proj.lines[n]];
		if (!textOn.has(n - 1) || begins.has(n) || !above.trim() || !here.trim()) continue;
		// A line that a sentence goes on in can have any indentation.
		const isSame = textOn.get(n - 1) === textOn.get(n);
		const isLevel = leadingWhitespace(above).length === leadingWhitespace(here).length;
		const isComment = [above, here].some((l) =>
			['--', '⋯'].some((c) => l.trimStart().startsWith(c))
		);
		if ((isSame || isLevel) && !isComment) found.add(n);
	}
	return found;
}

/**
 * The sentences of these passages whose explanation has been read above: all that is below them are theorems that a sentence before has explained already. "Open
 * all" leaves them closed, and a reader can open each. The passages are in the order of the page.
 */
function readBefore(passages: Said[]): Set<string> {
	const seen = new Set<string>();
	const found = new Set<string>();
	const go = (said: Said[]) => {
		for (const { id, below } of said) {
			const facts = below.filter((b) => b.isFact).map((b) => JSON.stringify(b.text));
			if (facts.length > 0 && facts.length === below.length && facts.every((f) => seen.has(f)))
				found.add(id);
			facts.forEach((f) => seen.add(f));
			go(below);
		}
	};
	go(passages);
	return found;
}

/** All that Distill says in a proof, in the order of the page */
const saidIn = ({ explanations, between }: Pick<ProofTree, 'explanations' | 'between'>): Said[] =>
	[
		...explanations.map((e) => ({ at: e.from, said: e.passage })),
		...between.map((b) => ({ at: b.at, said: [b.said] }))
	]
		.sort((a, b) => a.at.line - b.at.line || a.at.character - b.at.character)
		.flatMap((p) => p.said);

const NOTHING: Folds = { closed: [], opened: {} };

/** The tree of every proof in `proj`. `problems` are the diagnostics, by lines of the view. */
export function proofTrees(
	doc: BlockDocument,
	proj: ProjectedView,
	problems: Diagnostic[] = []
): ProofTree[] {
	const folds = doc.folds ?? NOTHING;
	return proofsOn(doc, proj).flatMap((proof): ProofTree[] => {
		const { decl, line, steps } = proof;
		if (line === undefined || steps.length === 0) return [];
		const wrong = problems
			.filter((d) => d.severity === 1 || (d.severity === 2 && !decl.isVerified))
			.map((d) => ({ line: d.range.start.line, isError: d.severity === 1 }));
		const sentences = sentencesOn(proof, proj);
		const all = [...foundParts(decl, sentences), ...indentedParts(proof, proj)].sort((a, b) =>
			isBefore(a.from, b.from) || (!isBefore(b.from, a.from) && isBefore(b.hidden.to, a.hidden.to))
				? -1
				: 1
		);
		const { found, explanations, between } = withOneMark(
			all,
			explained(proof, proj, sentences, doc),
			folds.opened
		);
		// What Lean sends after "Open all" is open at once, too.
		const known = readBefore(saidIn({ explanations, between }));
		for (const s of allSaid(saidIn({ explanations, between })))
			if (known.has(s.id) && folds.opened[s.id] === undefined) s.isOpen = false;
		const parts = found.map((one): Part => {
			const { id, from, hidden, closed, isUnfinished } = one;
			const end = steps.findLast((s) => s.from <= hidden.to.line);
			// What is below the last edit, or has it inside, may not be shown any more.
			const isSure = decl.changedAt === undefined || (end && end.top < decl.changedAt);
			const part = { id, from, hidden, closed: isSure ? closed : one.announced };
			const [first, last] = [part.from.line, part.hidden.to.line];
			let status: PartStatus = isUnfinished ? 'open' : 'shown';
			for (const s of steps) if (s.to >= first && s.from <= last) status = worse(status, s.status);
			for (const w of wrong)
				if (w.line >= first && w.line <= last) status = worse(status, w.isError ? 'error' : 'open');
			const isMeantClosed = folds.closed.includes(part.id);
			return {
				...part,
				depth: found.filter((other) => other !== one && isAround(other, one)).length,
				status,
				canClose: canClose(status),
				isMeantClosed,
				isClosed: canClose(status) && isMeantClosed
			};
		});
		return [
			{
				declId: decl.id,
				declName: decl.declName,
				line,
				text: proj.lines.slice(line, steps.at(-1)!.to + 1).join('\n'),
				parts,
				explanations,
				between,
				lead: decl.parts?.[0]?.lead ?? [],
				runOn: runOnLines(proof, proj, parts, between),
				isAsWritten:
					!parts.some((p) => p.isClosed) &&
					!explanations.some((e) => folds.opened[e.id] !== undefined) &&
					!allSaid(between.map((b) => b.said)).some((s) => folds.opened[s.id] !== undefined)
			}
		];
	});
}

/** The parts of a proof that are in no other one. */
export const mainParts = ({ parts }: ProofTree): Part[] => parts.filter((p) => p.depth === 0);

/** The main parts that can be closed. */
const closable = (tree: ProofTree): Part[] => mainParts(tree).filter((p) => p.canClose);
export const canCloseProof = (tree: ProofTree): boolean => closable(tree).length > 0;

/** Whether a proof is closed: all of its main parts are, but for those that have to stay open. */
export const isProofClosed = (tree: ProofTree): boolean =>
	canCloseProof(tree) && closable(tree).every((p) => p.isClosed);

const allSaid = (said: Said[]): Said[] => said.flatMap((s) => [s, ...allSaid(s.below)]);

/** What is open and closed after the reader has done something. */
export function withFold(before: Folds | undefined, trees: ProofTree[], fold: Fold): Folds {
	const { closed, opened } = before ?? NOTHING;
	// Whatever else is opened or closed, this stays what the reader wants to see.
	const rest = before?.whole && { whole: before.whole };
	const open = (ids: string[]) => closed.filter((id) => !ids.includes(id));
	const close = (ids: string[]) => [...open(ids), ...ids];
	switch (fold.kind) {
		case 'part':
			return { ...rest, opened, closed: fold.isOpen ? open([fold.id]) : close([fold.id]) };
		case 'explanation':
			return { ...rest, closed, opened: { ...opened, [fold.id]: fold.isOpen } };
		case 'enter':
			return { ...rest, opened, closed: open(fold.ids) };
	}
	const tree = trees.find((t) => t.declId === fold.declId);
	if (!tree) return { ...rest, closed, opened };
	if (fold.kind === 'proof') {
		// What is inside of the parts stays as it was.
		const main = mainParts(tree).map((p) => p.id);
		return { ...rest, opened, closed: fold.isOpen ? open(main) : close(main) };
	}
	const parts = tree.parts.map((p) => p.id);
	const said = saidIn(tree);
	const own = [...tree.explanations, ...allSaid(said)].map((e) => e.id);
	const known = readBefore(said);
	const isNew = (id: string) => !known.has(id);
	const others = Object.fromEntries(Object.entries(opened).filter(([id]) => !own.includes(id)));
	const tops = tree.explanations.map((e) => e.id);
	const whole = (before?.whole ?? []).filter((id) => !tops.includes(id));
	if (fold.to === 'open') whole.push(...tops);
	return {
		...(whole.length > 0 && { whole }),
		closed: fold.to === 'closed' ? close(parts) : open(parts),
		opened:
			fold.to === 'open'
				? { ...others, ...Object.fromEntries(own.filter(isNew).map((id) => [id, true])) }
				: others
	};
}

/** What is open and has nothing to show, since Lean has not sent it yet. */
export const toLoad = (trees: ProofTree[]) =>
	trees.flatMap(({ declName, explanations }) =>
		explanations.filter((e) => e.isOpen).flatMap((e) => e.missing.map((m) => ({ declName, ...m })))
	);
