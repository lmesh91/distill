import {
	anyAuthoredStep,
	cloneBlock,
	cloneBlockDocument,
	findStepNode,
	findStepWithPath,
	getParentAndIndex,
	getStepAtPath,
	leadingWhitespace,
	makeBlockId,
	sameStepPath,
	serializeStepTree,
	type BlockDocument,
	type BlockOp,
	type DeclBlock,
	type DocBlock,
	type ProjectedView,
	type StepKind,
	type StepLanguage,
	type StepNode,
	type StepPath,
	type ViewChange,
	type ViewLineOwner
} from './types.ts';
import { computeBlockLineSpans, parseTopLevelBlocks, serializeProseBlock } from './serialize.ts';
import { sanitizeEnglishText } from './reconcile.ts';

export const makeAuthoredStep = (
	prefix: string,
	language: StepLanguage,
	rawLine: string,
	indent: string,
	nestingDepth = 0,
	kind: StepKind = 'step'
): StepNode => ({
	id: makeBlockId(prefix),
	origin: 'authored',
	kind,
	language,
	status: 'pending',
	rawLines: [rawLine],
	indent,
	nestingDepth,
	englishLines: null,
	leanLines: null,
	children: [],
	expanded: false
});

const linesToAuthoredSteps = (
	lines: string[],
	prefix: string,
	language: StepLanguage,
	nestingDepth = 0
): StepNode[] =>
	lines
		.filter((l) => l.trim().length > 0)
		.map((l) =>
			makeAuthoredStep(
				prefix,
				language,
				l.startsWith(' ') || l.startsWith('\t') ? l : `  ${l}`,
				leadingWhitespace(l) || '  ',
				nestingDepth
			)
		);

/** Project a `BlockDocument` into either the English (Document) or Lean (Code) view. */
export function projectView(doc: BlockDocument, view: StepLanguage): ProjectedView {
	const lines: string[] = [];
	const owners: ViewLineOwner[] = [];
	const viewToHybridLine: number[] = [];
	const hybridToViewLines = new Map<number, number[]>();

	const pushLine = (text: string, owner: ViewLineOwner) => {
		const vl = lines.length;
		lines.push(text);
		owners.push(owner);
		viewToHybridLine.push(owner.hybridLine);
		const arr = hybridToViewLines.get(owner.hybridLine) ?? [];
		arr.push(vl);
		hybridToViewLines.set(owner.hybridLine, arr);
	};

	if (!doc.structuredFromLean) {
		const rawLines = doc.blocks.flatMap((b) =>
			b.kind === 'prelude' ? b.rawLines : b.kind === 'prose' ? b.lines : []
		);
		let cursor = 0;
		const parsed = parseTopLevelBlocks(rawLines, false);
		for (let bi = 0; bi < parsed.length; bi++) {
			const b = parsed[bi];
			if (b.kind === 'prose') {
				const out = view === 'lean' ? (b.rawLeanLines ?? serializeProseBlock(b.lines)) : b.lines;
				out.forEach((l, li) =>
					pushLine(l, {
						kind: 'prose',
						blockId: b.id,
						blockIdx: bi,
						lineOffset: li,
						hybridLine: cursor + li
					})
				);
				cursor += (b.rawLeanLines ?? serializeProseBlock(b.lines)).length;
			} else if (b.kind === 'prelude') {
				b.rawLines.forEach((l, li) =>
					pushLine(l, {
						kind: 'prelude',
						blockId: b.id,
						blockIdx: bi,
						lineOffset: li,
						hybridLine: cursor + li
					})
				);
				cursor += b.rawLines.length;
			}
		}
		return { view, text: lines.join('\n'), lines, owners, viewToHybridLine, hybridToViewLines };
	}

	const spans = computeBlockLineSpans(doc);
	for (let bi = 0; bi < doc.blocks.length; bi++) {
		const b = doc.blocks[bi];
		const bSpan = spans[bi];
		if (b.kind === 'prelude' || b.kind === 'remark') {
			b.rawLines.forEach((l, li) =>
				pushLine(l, {
					kind: b.kind,
					blockId: b.id,
					blockIdx: bi,
					lineOffset: li,
					hybridLine: bSpan.start + li
				})
			);
		} else if (b.kind === 'prose') {
			const out = view === 'lean' ? (b.rawLeanLines ?? serializeProseBlock(b.lines)) : b.lines;
			out.forEach((l, li) =>
				pushLine(l, {
					kind: 'prose',
					blockId: b.id,
					blockIdx: bi,
					lineOffset: li,
					hybridLine: Math.min(bSpan.start + li, Math.max(bSpan.start, bSpan.end - 1))
				})
			);
		} else if (b.kind === 'declaration') {
			const hStart = bSpan.headerStart ?? bSpan.start;
			const hEnd = bSpan.headerEnd ?? hStart + b.rawHeaderLines.length;
			const headerLines =
				b.headerLanguage === view
					? b.rawHeaderLines
					: view === 'english'
						? (b.englishHeaderLines ?? b.rawHeaderLines)
						: (b.leanHeaderLines ?? b.rawHeaderLines);
			headerLines.forEach((l, li) =>
				pushLine(l, {
					kind: 'header',
					blockId: b.id,
					blockIdx: bi,
					lineOffset: li,
					hybridLine: Math.min(hStart + li, Math.max(hStart, hEnd - 1))
				})
			);
			if (view === 'english' && b.steps.length === 0 && b.inlineTermEnglishLines?.length) {
				const hLine = Math.max(hStart, hEnd - 1);
				b.inlineTermEnglishLines.forEach((l, li) =>
					pushLine(l, {
						kind: 'step',
						blockId: b.id,
						blockIdx: bi,
						lineOffset: li,
						hybridLine: hLine
					})
				);
			}
			const spanMap = bSpan.stepSpanById;
			const emitStep = (st: StepNode, path: StepPath) => {
				if (st.origin !== 'authored') return;
				const stSpan = spanMap?.get(st.id) ?? { start: hEnd, ownEnd: hEnd, end: hEnd };
				const authoredKids = st.children.filter((c) => c.origin === 'authored');
				const snippet = (st.rawLines[0] ?? '').trim();
				const isUnresolved = st.status === 'error' || st.status === 'unresolved';
				const ownerKind = st.kind === 'remark' ? 'remark' : 'step';

				if (
					view === 'lean' &&
					st.language === 'english' &&
					authoredKids.length > 0 &&
					!anyAuthoredStep(st.children, (c) => c.language !== 'english') &&
					st.leanLines?.length
				) {
					st.leanLines.forEach((l, li) => {
						const hLine = Math.min(stSpan.start + li, Math.max(stSpan.start, stSpan.end - 1));
						pushLine(l, {
							kind: ownerKind,
							blockId: b.id,
							blockIdx: bi,
							lineOffset: li,
							stepPath: path,
							stepId: st.id,
							coversSubtree: true,
							hybridLine: hLine
						});
					});
					return;
				}

				const stepLines =
					st.language === view
						? st.rawLines
						: isUnresolved
							? st.rawLines.length > 0 || authoredKids.length === 0
								? view === 'lean'
									? [`${st.indent}sorry -- [unresolved] ${snippet}`]
									: [`${st.indent}⋯ [unresolved] ${snippet}`]
								: []
							: view === 'english'
								? st.englishLines?.length
									? st.englishLines
									: st.rawLines.length > 0
										? [`${st.indent}⋯ ${snippet}`]
										: []
								: (st.leanLines ?? st.rawLines);

				stepLines.forEach((l, li) => {
					const hLine = Math.min(stSpan.start + li, Math.max(stSpan.start, stSpan.ownEnd - 1));
					pushLine(view === 'english' ? sanitizeEnglishText(l) : l, {
						kind: ownerKind,
						blockId: b.id,
						blockIdx: bi,
						lineOffset: li,
						stepPath: path,
						stepId: st.id,
						hybridLine: hLine
					});
				});

				if (view === 'english' && st.expanded) {
					const emitGen = (nodes: StepNode[], depth: number) => {
						const detailIndent = `${st.indent}${'  '.repeat(depth)}`;
						for (const det of nodes) {
							if (det.origin !== 'generated') continue;
							const text =
								det.kind === 'explanation_unavailable' && det.leanLines?.[0]
									? `Lean evidence: ${det.leanLines[0]}`
									: (det.englishLines?.[0] ?? '');
							pushLine(`${detailIndent}${text}`, {
								kind: 'detail',
								blockId: b.id,
								blockIdx: bi,
								lineOffset: 0,
								stepPath: path,
								stepId: st.id,
								detailId: det.id,
								detailDepth: depth,
								detailKind: det.kind,
								hybridLine: stSpan.start
							});
							if (det.expanded && det.children.length > 0) emitGen(det.children, depth + 1);
						}
					};
					emitGen(st.children, 1);
				}

				for (let ci = 0; ci < st.children.length; ci++) {
					if (st.children[ci].origin === 'authored') emitStep(st.children[ci], [...path, ci]);
				}
			};
			for (let si = 0; si < b.steps.length; si++) emitStep(b.steps[si], [si]);
		}
	}
	return { view, text: lines.join('\n'), lines, owners, viewToHybridLine, hybridToViewLines };
}

function updateStepInDoc(
	doc: BlockDocument,
	stepId: string,
	fn: (st: StepNode) => void
): BlockDocument {
	const next = cloneBlockDocument(doc);
	for (const b of next.blocks) {
		if (b.kind !== 'declaration') continue;
		const st = findStepNode(b.steps, stepId);
		if (st) {
			fn(st);
			return next;
		}
	}
	return next;
}

export const toggleStepExpanded = (doc: BlockDocument, stepId: string): BlockDocument =>
	updateStepInDoc(doc, stepId, (st) => {
		st.expanded = !st.expanded;
	});

export const toggleDetailExpanded = (
	doc: BlockDocument,
	stepId: string,
	detailId: string
): BlockDocument =>
	updateStepInDoc(doc, stepId, (st) => {
		const det = findStepNode(st.children, detailId);
		if (det) det.expanded = !det.expanded;
	});

export const setStepExpansionDetails = (
	doc: BlockDocument,
	stepId: string,
	children: StepNode[],
	detailId?: string
): BlockDocument =>
	updateStepInDoc(doc, stepId, (st) => {
		if (!detailId) {
			if (children.length > 0) {
				const authored = st.children.filter((c) => c.origin === 'authored');
				st.children = [...authored, ...children];
			}
			st.expanded = true;
		} else {
			const det = findStepNode(st.children, detailId);
			if (det) {
				det.children = children;
				det.expanded = true;
			}
		}
	});

function resolveStepList(decl: DeclBlock, parentPath?: StepPath): StepNode[] | undefined {
	if (!parentPath || parentPath.length === 0) return decl.steps;
	return getStepAtPath(decl.steps, parentPath)?.children;
}

/** Execute a single typed `BlockOp` immutably, touching ONLY its target block. */
export function applyBlockOp(doc: BlockDocument, op: BlockOp): BlockDocument {
	const mapBlock = (id: string, fn: (b: DocBlock) => DocBlock): BlockDocument => ({
		...doc,
		blocks: doc.blocks.map((b) => (b.id === id ? fn(b) : b))
	});
	switch (op.op) {
		case 'replace_unstructured':
			return {
				structuredFromLean: false,
				blocks: [{ id: makeBlockId('pre'), kind: 'prelude', rawLines: [...op.rawLines] }]
			};
		case 'insert_block': {
			const blocks = [...doc.blocks];
			blocks.splice(Math.max(0, Math.min(op.index, blocks.length)), 0, cloneBlock(op.block));
			return { ...doc, blocks };
		}
		case 'delete_block':
			return { ...doc, blocks: doc.blocks.filter((b) => b.id !== op.blockId) };
		case 'replace_block_range': {
			const blocks = [...doc.blocks];
			blocks.splice(op.startIdx, op.deleteCount, ...op.blocks.map(cloneBlock));
			return { ...doc, blocks };
		}
		case 'replace_prose':
			return mapBlock(op.blockId, (b) =>
				b.kind === 'prose' ? { ...b, lines: [...op.lines], rawLeanLines: undefined } : b
			);
		case 'replace_prelude':
			return mapBlock(op.blockId, (b) =>
				b.kind === 'prelude' ? { ...b, rawLines: [...op.rawLines] } : b
			);
		case 'replace_decl_header':
			return mapBlock(op.blockId, (b) =>
				b.kind === 'declaration'
					? {
							...b,
							headerLanguage: op.language,
							rawHeaderLines: [...op.rawHeaderLines],
							englishHeaderLines: null,
							leanHeaderLines: null
						}
					: b
			);
		case 'replace_remark':
			return mapBlock(op.blockId, (b) => {
				if (b.kind !== 'declaration') return b;
				const decl = cloneBlock(b) as DeclBlock;
				const st = findStepNode(decl.steps, op.stepId);
				if (st) {
					st.rawLines = [...op.rawLines];
					st.leanLines = null;
					st.englishLines = null;
					st.status = 'pending';
				}
				return decl;
			});
		case 'promote_detail':
			return mapBlock(op.blockId, (b) => {
				if (b.kind !== 'declaration') return b;
				const decl = cloneBlock(b) as DeclBlock;
				const found = findStepWithPath(decl.steps, op.stepId);
				const loc = found ? getParentAndIndex(decl.steps, found.path) : undefined;
				if (!found || !loc) return decl;
				const parent = found.node;
				const promoted = op.lines
					.map((l) => l.trim())
					.filter((l) => l.length > 0 && !l.startsWith('Lean evidence:'))
					.map((t) =>
						makeAuthoredStep(
							'exp',
							'english',
							`${parent.indent}${t}`,
							parent.indent,
							parent.nestingDepth
						)
					);
				if (promoted.length === 0) parent.expanded = false;
				else loc.list.splice(loc.index, 1, ...promoted);
				return decl;
			});
		case 'insert_steps':
			return mapBlock(op.blockId, (b) => {
				if (b.kind !== 'declaration') return b;
				const decl = cloneBlock(b) as DeclBlock;
				const list = resolveStepList(decl, op.parentPath);
				if (list) list.splice(Math.max(0, Math.min(op.index, list.length)), 0, ...op.steps);
				return decl;
			});
		case 'delete_steps':
			return mapBlock(op.blockId, (b) => {
				if (b.kind !== 'declaration') return b;
				const decl = cloneBlock(b) as DeclBlock;
				const list = resolveStepList(decl, op.parentPath);
				if (list) list.splice(op.startIdx, op.deleteCount);
				return decl;
			});
		case 'replace_steps': {
			const blocks = [...doc.blocks];
			const bi = blocks.findIndex((b) => b.id === op.blockId && b.kind === 'declaration');
			if (bi < 0) return doc;
			const decl = cloneBlock(blocks[bi]) as DeclBlock;
			const list = resolveStepList(decl, op.parentPath);
			if (list) list.splice(op.startIdx, op.deleteCount, ...op.steps);
			if (op.parentPath?.length && op.steps.some((st) => st.language === 'english')) {
				const parent = getStepAtPath(decl.steps, op.parentPath);
				if (
					parent?.kind === 'goal' &&
					parent.language === 'lean' &&
					parent.englishLines?.length
				) {
					parent.language = 'english';
					parent.rawLines = [...parent.englishLines];
					parent.englishLines = null;
					parent.leanLines = null;
					parent.status = 'pending';
				}
			}
			blocks[bi] = decl;
			if (op.trailingPrelude?.length) {
				const next = blocks[bi + 1];
				if (next && next.kind === 'prelude') {
					blocks[bi + 1] = { ...next, rawLines: [...op.trailingPrelude, ...next.rawLines] };
				} else {
					blocks.splice(bi + 1, 0, {
						id: makeBlockId('pre'),
						kind: 'prelude',
						rawLines: [...op.trailingPrelude]
					});
				}
			}
			return { ...doc, blocks };
		}
	}
}

interface AtomicViewUnit {
	start: number;
	end: number;
	blockIdx: number;
	kind: ViewLineOwner['kind'];
	stepPath?: StepPath;
	coversSubtree?: boolean;
}

function rawLinesForUnit(doc: BlockDocument, u: AtomicViewUnit): string[] {
	if (u.kind === 'detail') return [];
	const b = doc.blocks[u.blockIdx];
	if (!b) return [];
	if (b.kind === 'prelude' || b.kind === 'remark') return b.rawLines;
	if (b.kind === 'prose') return b.rawLeanLines ?? serializeProseBlock(b.lines);
	if (u.kind === 'header') return b.rawHeaderLines;
	if ((u.kind === 'step' || u.kind === 'remark') && u.stepPath) {
		const st = getStepAtPath(b.steps, u.stepPath);
		if (!st) return [];
		return u.coversSubtree ? serializeStepTree([st]) : st.rawLines;
	}
	return [];
}

function linesEqual(
	a: string[],
	aStart: number,
	b: string[],
	bStart: number,
	len: number
): boolean {
	if (aStart < 0 || bStart < 0 || aStart + len > a.length || bStart + len > b.length) return false;
	for (let k = 0; k < len; k++) {
		if (a[aStart + k] !== b[bStart + k]) return false;
	}
	return true;
}

/**
 * Reconstruct the `.lean` source lines for blocks `[firstBlockIdx, lastBlockIdx]`
 * while preserving the exact authored `rawLines` (`language` + source) of every
 * untouched header, step, remark, prose, or prelude unit outside `[fromLine, toLineExcl)`.
 */
function reconstructRangePreservingUntouched(
	doc: BlockDocument,
	prevProj: ProjectedView,
	newLines: string[],
	deltaLines: number,
	fromLine: number,
	toLineExcl: number,
	firstBlockIdx: number,
	lastBlockIdx: number
): string[] {
	let s = fromLine;
	while (
		s > 0 &&
		prevProj.owners[s - 1].blockIdx >= firstBlockIdx &&
		prevProj.owners[s - 1].blockIdx <= lastBlockIdx
	)
		s--;
	let e = Math.max(fromLine + 1, toLineExcl);
	while (
		e < prevProj.owners.length &&
		prevProj.owners[e].blockIdx >= firstBlockIdx &&
		prevProj.owners[e].blockIdx <= lastBlockIdx
	)
		e++;

	const units: AtomicViewUnit[] = [];
	let i = s;
	while (i < e) {
		const o = prevProj.owners[i];
		let j = i + 1;
		while (
			j < e &&
			prevProj.owners[j].blockIdx === o.blockIdx &&
			prevProj.owners[j].kind === o.kind &&
			sameStepPath(prevProj.owners[j].stepPath, o.stepPath)
		) {
			j++;
		}
		units.push({
			start: i,
			end: j,
			blockIdx: o.blockIdx,
			kind: o.kind,
			stepPath: o.stepPath,
			coversSubtree: o.coversSubtree
		});
		i = j;
	}

	const overlaps = (u: AtomicViewUnit): boolean =>
		fromLine < toLineExcl
			? u.start < toLineExcl && fromLine < u.end
			: u.start < fromLine && fromLine < u.end;

	let firstOv: AtomicViewUnit | undefined;
	let lastOv: AtomicViewUnit | undefined;
	for (const u of units) {
		if (overlaps(u)) {
			if (!firstOv) firstOv = u;
			lastOv = u;
		}
	}

	let editStart = firstOv ? Math.min(fromLine, firstOv.start) : fromLine;
	let editEnd = lastOv ? Math.max(toLineExcl, lastOv.end) : toLineExcl;

	// Tighten editStart / editEnd past any boundary unit whose projected lines were not modified
	for (const u of units) {
		if (u.start === editStart && u.end <= editEnd && u.kind !== 'detail') {
			const len = u.end - u.start;
			const newEditEnd = editEnd + deltaLines;
			if (
				u.start + len <= newEditEnd &&
				linesEqual(prevProj.lines, u.start, newLines, u.start, len)
			) {
				editStart = u.end;
			}
		}
	}
	for (let idx = units.length - 1; idx >= 0; idx--) {
		const u = units[idx];
		if (u.end === editEnd && u.start >= editStart && u.kind !== 'detail') {
			const len = u.end - u.start;
			const newUStart = u.start + deltaLines;
			if (newUStart >= editStart && linesEqual(prevProj.lines, u.start, newLines, newUStart, len)) {
				editEnd = u.start;
			}
		}
	}

	const out: string[] = [];
	for (const u of units) {
		if (u.end <= editStart) out.push(...rawLinesForUnit(doc, u));
	}
	const midEnd = Math.min(newLines.length, Math.max(editStart, editEnd + deltaLines));
	out.push(...newLines.slice(editStart, midEnd));
	for (const u of units) {
		if (u.start >= editEnd) out.push(...rawLinesForUnit(doc, u));
	}
	return out;
}

function sliceOwnedRange(
	prevProj: ProjectedView,
	newLines: string[],
	deltaLines: number,
	fromLine: number,
	toLineExcl: number,
	pred: (o: ViewLineOwner) => boolean
): { start: number; slice: string[] } {
	let s = fromLine;
	while (s > 0 && pred(prevProj.owners[s - 1])) s--;
	let e = Math.max(fromLine + 1, toLineExcl);
	while (e < prevProj.owners.length && pred(prevProj.owners[e])) e++;
	return {
		start: s,
		slice: newLines.slice(s, Math.min(newLines.length, Math.max(s, e + deltaLines)))
	};
}

/** Map a CodeMirror `ViewChange` directly through `prevProj.owners` into a single typed `BlockOp`. */
export function mapViewChangeToOp(
	doc: BlockDocument,
	view: StepLanguage,
	prevProj: ProjectedView,
	change: ViewChange
): BlockOp | null {
	if (change.fullText === prevProj.text) return null;
	if (change.fullText.trim().length === 0) return { op: 'replace_unstructured', rawLines: [''] };
	const newLines = change.fullText.split('\n');
	if (
		!doc.structuredFromLean ||
		(change.oldLineCount !== undefined && change.oldLineCount !== prevProj.lines.length)
	) {
		return { op: 'replace_unstructured', rawLines: newLines };
	}

	const fromLine = Math.max(0, Math.min(change.fromLine, prevProj.owners.length));
	const toLineExcl = Math.max(fromLine, Math.min(change.toLineExclusive, prevProj.owners.length));
	const deltaLines = newLines.length - prevProj.lines.length;

	if (fromLine >= prevProj.owners.length) {
		return {
			op: 'insert_block',
			index: doc.blocks.length,
			block: {
				id: makeBlockId('pre'),
				kind: 'prelude',
				rawLines: newLines.slice(prevProj.lines.length)
			}
		};
	}

	const touched =
		toLineExcl > fromLine
			? prevProj.owners.slice(fromLine, toLineExcl)
			: [prevProj.owners[Math.min(fromLine, prevProj.owners.length - 1)]];
	const blockIds = new Set(touched.map((o) => o.blockId));
	if (blockIds.size !== 1) {
		const firstBlockIdx = Math.min(...touched.map((o) => o.blockIdx));
		const lastBlockIdx = Math.max(...touched.map((o) => o.blockIdx));
		if (
			firstBlockIdx === 0 &&
			lastBlockIdx === doc.blocks.length - 1 &&
			fromLine === 0 &&
			toLineExcl >= prevProj.lines.length
		) {
			return { op: 'replace_unstructured', rawLines: newLines };
		}
		const slice = reconstructRangePreservingUntouched(
			doc,
			prevProj,
			newLines,
			deltaLines,
			fromLine,
			toLineExcl,
			firstBlockIdx,
			lastBlockIdx
		);
		return {
			op: 'replace_block_range',
			startIdx: firstBlockIdx,
			deleteCount: lastBlockIdx - firstBlockIdx + 1,
			blocks: parseTopLevelBlocks(slice, view === 'english')
		};
	}

	const blockId = touched[0].blockId;
	const target = doc.blocks.find((b) => b.id === blockId);
	if (!target) return { op: 'replace_unstructured', rawLines: newLines };

	if (target.kind === 'prose' && touched.every((o) => o.kind === 'prose')) {
		if (view === 'lean') return { op: 'replace_unstructured', rawLines: newLines };
		const { slice } = sliceOwnedRange(
			prevProj,
			newLines,
			deltaLines,
			fromLine,
			toLineExcl,
			(o) => o.blockId === blockId && o.kind === 'prose'
		);
		const parsed = parseTopLevelBlocks(slice, true);
		if (parsed.some((b) => b.kind === 'prelude' && b.rawLines.some((l) => l.trim().length > 0))) {
			return {
				op: 'replace_block_range',
				startIdx: touched[0].blockIdx,
				deleteCount: 1,
				blocks: parsed
			};
		}
		return { op: 'replace_prose', blockId, lines: slice };
	}
	if (target.kind === 'prelude' && touched.every((o) => o.kind === 'prelude')) {
		const { slice } = sliceOwnedRange(
			prevProj,
			newLines,
			deltaLines,
			fromLine,
			toLineExcl,
			(o) => o.blockId === blockId && o.kind === 'prelude'
		);
		if (view === 'english') {
			const parsed = parseTopLevelBlocks(slice, true);
			if (parsed.length !== 1 || parsed[0].kind !== 'prelude') {
				return {
					op: 'replace_block_range',
					startIdx: touched[0].blockIdx,
					deleteCount: 1,
					blocks: parsed
				};
			}
		}
		return { op: 'replace_prelude', blockId, rawLines: slice };
	}
	if (target.kind !== 'declaration') return { op: 'replace_unstructured', rawLines: newLines };

	if (
		touched.every((o) => o.kind === 'detail') &&
		touched[0].stepId &&
		touched.every((o) => o.stepId === touched[0].stepId)
	) {
		const stepId = touched[0].stepId;
		const { slice } = sliceOwnedRange(
			prevProj,
			newLines,
			deltaLines,
			fromLine,
			toLineExcl,
			(o) => o.blockId === blockId && o.kind === 'detail' && o.stepId === stepId
		);
		return { op: 'promote_detail', blockId, stepId, lines: slice };
	}
	if (touched.every((o) => o.kind === 'header')) {
		const { slice } = sliceOwnedRange(
			prevProj,
			newLines,
			deltaLines,
			fromLine,
			toLineExcl,
			(o) => o.blockId === blockId && o.kind === 'header'
		);
		return { op: 'replace_decl_header', blockId, language: view, rawHeaderLines: slice };
	}
	if (
		touched.every((o) => o.kind === 'remark') &&
		touched[0].stepId &&
		touched.every((o) => o.stepId === touched[0].stepId)
	) {
		const stepId = touched[0].stepId;
		const { slice } = sliceOwnedRange(
			prevProj,
			newLines,
			deltaLines,
			fromLine,
			toLineExcl,
			(o) => o.blockId === blockId && o.kind === 'remark' && o.stepId === stepId
		);
		const ind = findStepNode(target.steps, stepId)?.indent ?? '  ';
		return {
			op: 'replace_remark',
			blockId,
			stepId,
			rawLines: slice.map((l) => (l.startsWith(' ') || l.startsWith('\t') ? l : `${ind}${l}`))
		};
	}

	const stepOwners = touched.filter(
		(o) => (o.kind === 'step' || o.kind === 'remark') && o.stepPath !== undefined
	);
	const parentPath = stepOwners[0]?.stepPath?.slice(0, -1) ?? [];
	const sameParent =
		stepOwners.length > 0 &&
		stepOwners.every((o) => sameStepPath(o.stepPath!.slice(0, -1), parentPath));
	if (stepOwners.length !== touched.length || !sameParent) {
		const declIdx = touched[0].blockIdx;
		const slice = reconstructRangePreservingUntouched(
			doc,
			prevProj,
			newLines,
			deltaLines,
			fromLine,
			toLineExcl,
			declIdx,
			declIdx
		);
		return {
			op: 'replace_block_range',
			startIdx: declIdx,
			deleteCount: 1,
			blocks: parseTopLevelBlocks(slice, view === 'english')
		};
	}

	const parentList = resolveStepList(target, parentPath) ?? [];
	const depth = parentPath.length;
	const childIdxOf = (o: ViewLineOwner): number | undefined =>
		o.stepPath &&
		o.stepPath.length === depth + 1 &&
		sameStepPath(o.stepPath.slice(0, depth), parentPath)
			? o.stepPath[depth]
			: undefined;

	let minIdx = Math.min(...stepOwners.map((o) => o.stepPath![depth]));
	let maxIdx = Math.max(...stepOwners.map((o) => o.stepPath![depth]));
	let { start: sStart, slice: editedSlice } = sliceOwnedRange(
		prevProj,
		newLines,
		deltaLines,
		fromLine,
		toLineExcl,
		(o) => {
			if (o.blockId !== blockId || (o.kind !== 'step' && o.kind !== 'remark')) return false;
			const ci = childIdxOf(o);
			return ci !== undefined && ci >= minIdx && ci <= maxIdx;
		}
	);

	// Preserve untouched boundary steps when pasting/inserting lines adjacent to an unchanged step
	while (minIdx <= maxIdx) {
		let uEnd = sStart;
		while (
			uEnd < prevProj.owners.length &&
			prevProj.owners[uEnd].blockId === blockId &&
			childIdxOf(prevProj.owners[uEnd]) === minIdx &&
			(prevProj.owners[uEnd].kind === 'step' || prevProj.owners[uEnd].kind === 'remark')
		)
			uEnd++;
		const uLen = uEnd - sStart;
		if (
			uLen > 0 &&
			editedSlice.length >= uLen &&
			linesEqual(prevProj.lines, sStart, editedSlice, 0, uLen)
		) {
			if (editedSlice.length > uLen || minIdx < maxIdx) {
				editedSlice = editedSlice.slice(uLen);
				sStart = uEnd;
				minIdx++;
				continue;
			}
		}
		break;
	}
	let sEnd = sStart;
	while (
		sEnd < prevProj.owners.length &&
		prevProj.owners[sEnd].blockId === blockId &&
		(prevProj.owners[sEnd].kind === 'step' || prevProj.owners[sEnd].kind === 'remark') &&
		(() => {
			const ci = childIdxOf(prevProj.owners[sEnd]);
			return ci !== undefined && ci <= maxIdx;
		})()
	)
		sEnd++;
	while (maxIdx >= minIdx) {
		let uStart = sEnd;
		while (
			uStart > sStart &&
			prevProj.owners[uStart - 1].blockId === blockId &&
			childIdxOf(prevProj.owners[uStart - 1]) === maxIdx &&
			(prevProj.owners[uStart - 1].kind === 'step' || prevProj.owners[uStart - 1].kind === 'remark')
		)
			uStart--;
		const uLen = sEnd - uStart;
		if (
			uLen > 0 &&
			editedSlice.length >= uLen &&
			linesEqual(prevProj.lines, uStart, editedSlice, editedSlice.length - uLen, uLen)
		) {
			if (editedSlice.length > uLen || maxIdx > minIdx) {
				editedSlice = editedSlice.slice(0, editedSlice.length - uLen);
				sEnd = uStart;
				maxIdx--;
				continue;
			}
		}
		break;
	}

	const isLastInDecl =
		sEnd >= prevProj.owners.length || prevProj.owners[sEnd].blockId !== blockId;

	// If a column-0 declaration/prose line was pasted in the middle of a declaration,
	// route through replace_block_range while preserving untouched steps before and after.
	if (
		!isLastInDecl &&
		editedSlice.some((l) => l.length > 0 && leadingWhitespace(l).length === 0)
	) {
		const declIdx = touched[0].blockIdx;
		const slice = reconstructRangePreservingUntouched(
			doc,
			prevProj,
			newLines,
			deltaLines,
			fromLine,
			toLineExcl,
			declIdx,
			declIdx
		);
		return {
			op: 'replace_block_range',
			startIdx: declIdx,
			deleteCount: 1,
			blocks: parseTopLevelBlocks(slice, view === 'english')
		};
	}

	// Split trailing blank or column-0 lines after the final step into a trailing PreludeBlock
	let stepLines = editedSlice;
	let trailingPrelude: string[] | undefined;
	if (isLastInDecl) {
		const col0Idx = editedSlice.findIndex(
			(l, idx) => idx > 0 && l.length > 0 && leadingWhitespace(l).length === 0
		);
		if (col0Idx > 0) {
			stepLines = editedSlice.slice(0, col0Idx);
			trailingPrelude = editedSlice.slice(col0Idx);
			if (stepLines.length >= 1 && stepLines[0] === (prevProj.lines[sStart] ?? '')) {
				const declIdx = doc.blocks.findIndex((b) => b.id === blockId);
				const parsed = parseTopLevelBlocks(
					[...stepLines.slice(1), ...trailingPrelude],
					view === 'english'
				);
				return { op: 'replace_block_range', startIdx: declIdx + 1, deleteCount: 0, blocks: parsed };
			}
		} else {
			let trimEnd = editedSlice.length;
			while (trimEnd > 0 && editedSlice[trimEnd - 1].trim().length === 0) trimEnd--;
			if (trimEnd < editedSlice.length) {
				stepLines = editedSlice.slice(0, trimEnd);
				trailingPrelude = editedSlice.slice(trimEnd);
			}
		}
	}

	const replacementSteps = linesToAuthoredSteps(stepLines, 'ed', view, depth);
	const isHiddenInLean = (st: StepNode) =>
		view === 'lean' &&
		st.language === 'english' &&
		st.leanLines !== null &&
		st.leanLines.length === 0;
	const sliceSteps = parentList.slice(minIdx, maxIdx + 1);
	let lead = 0;
	while (lead < sliceSteps.length && isHiddenInLean(sliceSteps[lead])) lead++;
	let trail = 0;
	while (
		trail < sliceSteps.length - lead &&
		isHiddenInLean(sliceSteps[sliceSteps.length - 1 - trail])
	)
		trail++;

	// Preserve authored children when only a parent container's header line was edited
	const coversSubtree = stepOwners.some((o) => o.coversSubtree);
	let finalSteps: StepNode[];
	if (!coversSubtree && minIdx === maxIdx && lead === 0 && trail === 0) {
		const origAuthoredKids = (parentList[minIdx]?.children ?? []).filter(
			(c) => c.origin === 'authored'
		);
		if (origAuthoredKids.length > 0) {
			if (replacementSteps.length > 0) {
				replacementSteps[0] = { ...replacementSteps[0], children: origAuthoredKids };
				finalSteps = replacementSteps;
			} else {
				finalSteps = origAuthoredKids;
			}
		} else {
			finalSteps = replacementSteps;
		}
	} else {
		finalSteps = [
			...sliceSteps.slice(0, lead),
			...replacementSteps,
			...(trail > 0 ? sliceSteps.slice(sliceSteps.length - trail) : [])
		];
	}

	const opParent = parentPath.length > 0 ? parentPath : undefined;
	if (finalSteps.length === 0 && !trailingPrelude?.length) {
		return {
			op: 'delete_steps',
			blockId,
			parentPath: opParent,
			startIdx: minIdx,
			deleteCount: maxIdx - minIdx + 1
		};
	}
	return {
		op: 'replace_steps',
		blockId,
		parentPath: opParent,
		startIdx: minIdx,
		deleteCount: maxIdx - minIdx + 1,
		steps: finalSteps,
		trailingPrelude
	};
}
