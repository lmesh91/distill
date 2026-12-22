import {
	isBlankStep,
	leadingWhitespace,
	type BlockDocument,
	type ProjectedView,
	type StepLanguage,
	type StepNode,
	type StepPath,
	type ViewLineOwner
} from './types.ts';
import { computeBlockLineSpans, parseTopLevelBlocks, serializeProseBlock } from './serialize.ts';
import { sanitizeEnglishText } from './reconcile.ts';

/** A step that Code view leaves out, because no Lean corresponds to it. */
const isHiddenInLean = (st: StepNode): boolean =>
	st.language === 'english' &&
	!isBlankStep(st) &&
	st.leanLines?.length === 0 &&
	st.children.every((c) => c.origin !== 'authored' || isHiddenInLean(c));

/** Project a `BlockDocument` into either the English (Document) or Lean (Code) view. */
export function projectView(doc: BlockDocument, view: StepLanguage): ProjectedView {
	const lines: string[] = [];
	const owners: ViewLineOwner[] = [];
	const viewToHybridLine: number[] = [];
	const hybridToViewLines = new Map<number, number[]>();

	// The bullets of the sections that have just been opened go on the next line, over its indentation.
	let bullets: ViewLineOwner['bullets'];
	const pushLine = (line: string, owner: ViewLineOwner) => {
		let text = line;
		if (bullets) {
			const { text: bullet, sectionIds } = bullets;
			bullets = undefined;
			if (leadingWhitespace(line).length >= bullet.length) {
				text = bullet + line.slice(bullet.length);
				owner = { ...owner, bullets: { text: bullet, sectionIds } };
			} else {
				const sectionId = sectionIds.at(-1);
				pushLine(bullet.trimEnd(), { ...owner, stepId: sectionId, coversSubtree: true });
			}
		}
		const vl = lines.length;
		lines.push(text);
		owners.push(owner);
		viewToHybridLine.push(owner.hybridLine);
		const arr = hybridToViewLines.get(owner.hybridLine) ?? [];
		arr.push(vl);
		hybridToViewLines.set(owner.hybridLine, arr);
	};

	const pushOwned = (
		arr: string[],
		kind: ViewLineOwner['kind'],
		blockId: string,
		blockIdx: number,
		startLine: number,
		maxLine?: number
	) => {
		arr.forEach((l, li) =>
			pushLine(l, {
				kind,
				blockId,
				blockIdx,
				lineOffset: li,
				hybridLine: maxLine !== undefined ? Math.min(startLine + li, maxLine) : startLine + li
			})
		);
	};

	if (!doc.structuredFromLean) {
		const rawLines = doc.blocks.flatMap((b) =>
			b.kind === 'prelude' ? b.rawLines : b.kind === 'prose' ? b.lines : []
		);
		const authors = doc.blocks.flatMap((b) =>
			b.kind === 'prelude'
				? b.rawLines.map((_, i) => b.authors?.[i])
				: b.kind === 'prose'
					? b.lines.map(() => undefined)
					: []
		);
		let cursor = 0;
		const parsed = parseTopLevelBlocks(rawLines, false, authors);
		for (let bi = 0; bi < parsed.length; bi++) {
			const b = parsed[bi];
			if (b.kind === 'prose') {
				const lean = b.rawLeanLines ?? serializeProseBlock(b.lines);
				pushOwned(view === 'lean' ? lean : b.lines, 'prose', b.id, bi, cursor);
				cursor += lean.length;
			} else if (b.kind === 'prelude') {
				pushOwned(b.rawLines, 'prelude', b.id, bi, cursor);
				b.authors?.forEach((author, i) => {
					owners[owners.length - b.rawLines.length + i].author = author;
				});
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
			pushOwned(b.rawLines, b.kind, b.id, bi, bSpan.start);
		} else if (b.kind === 'prose') {
			const out = view === 'lean' ? (b.rawLeanLines ?? serializeProseBlock(b.lines)) : b.lines;
			pushOwned(out, 'prose', b.id, bi, bSpan.start, Math.max(bSpan.start, bSpan.end - 1));
		} else if (b.kind === 'declaration') {
			const hStart = bSpan.headerStart ?? bSpan.start;
			const hEnd = bSpan.headerEnd ?? hStart + b.rawHeaderLines.length;
			const headerLines =
				b.headerLanguage === view
					? b.rawHeaderLines
					: view === 'english'
						? (b.englishHeaderLines ?? b.rawHeaderLines)
						: (b.leanHeaderLines ?? b.rawHeaderLines);
			const hMax = Math.max(hStart, hEnd - 1);
			pushOwned(headerLines, 'header', b.id, bi, hStart, hMax);
			if (view === 'english' && b.steps.length === 0 && b.inlineTermEnglishLines?.length) {
				pushOwned(b.inlineTermEnglishLines, 'step', b.id, bi, hMax, hMax);
			}
			const spanMap = bSpan.stepSpanById;
			const emitStep = (st: StepNode, path: StepPath) => {
				if (st.origin !== 'authored') return;
				const stSpan = spanMap?.get(st.id) ?? { start: hEnd, ownEnd: hEnd, end: hEnd };
				const authoredKids = st.children.filter((c) => c.origin === 'authored');
				const snippet = (st.rawLines[0] ?? '').trim();
				const isUnresolved = st.status === 'error' || st.status === 'unresolved';
				const own = {
					kind: st.kind === 'remark' ? ('remark' as const) : ('step' as const),
					blockId: b.id,
					blockIdx: bi,
					stepPath: path,
					stepId: st.id
				};
				const hybridLineOf = (li: number, endExcl: number) =>
					Math.min(stSpan.start + li, Math.max(stSpan.start, endExcl - 1));

				const isLeanSection =
					view === 'lean' && st.language === 'english' && authoredKids.length > 0;
				const frame = view === 'lean' ? st.leanSection : undefined;
				const section =
					isLeanSection && !(frame?.bullet && authoredKids.every(isHiddenInLean))
						? frame
						: undefined;
				if (isLeanSection && !section && !isUnresolved && st.leanLines?.length) {
					st.leanLines.forEach((l, li) =>
						pushLine(l, {
							...own,
							lineOffset: li,
							coversSubtree: true,
							hybridLine: hybridLineOf(li, stSpan.end)
						})
					);
					return;
				}

				const unresLine =
					view === 'lean'
						? `${st.indent}sorry -- [unresolved] ${snippet}`
						: `${st.indent}⋯ [unresolved] ${snippet}`;
				const translated = (): string[] => {
					if (section) return section.opener;
					if (isUnresolved)
						return (
							st.lastTranslation ??
							(st.rawLines.length > 0 || authoredKids.length === 0 ? [unresLine] : [])
						);
					if (view === 'lean') return st.leanLines ?? st.rawLines;
					if (st.englishLines?.length) return st.englishLines;
					return st.rawLines.length ? [`${st.indent}⋯ ${snippet}`] : [];
				};
				const isAsWritten = st.language === view || isBlankStep(st);
				(isAsWritten ? st.rawLines : translated()).forEach((l, li) =>
					pushLine(view === 'english' && !isAsWritten ? sanitizeEnglishText(l) : l, {
						...own,
						lineOffset: li,
						hybridLine: hybridLineOf(li, stSpan.ownEnd)
					})
				);
				if (section?.bullet)
					bullets = {
						text: `${(bullets?.text ?? '').padEnd(st.indent.length)}· `,
						sectionIds: [...(bullets?.sectionIds ?? []), st.id]
					};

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
				frame?.closer?.forEach((l, li) =>
					pushLine(l, {
						kind: 'step',
						blockId: b.id,
						blockIdx: bi,
						lineOffset: li,
						stepId: st.id,
						closer: true,
						hybridLine: Math.max(stSpan.start, stSpan.end - 1)
					})
				);
			};
			for (let si = 0; si < b.steps.length; si++) emitStep(b.steps[si], [si]);
			// View-only: owned by no step, so it never reaches the stored source unless edited.
			if (view === 'lean' && b.endsUnfinished) {
				const last = Math.max(hStart, bSpan.end - 1);
				pushLine('  sorry', {
					kind: 'step',
					blockId: b.id,
					blockIdx: bi,
					lineOffset: 0,
					closer: true,
					hybridLine: last
				});
			}
		}
	}
	return { view, text: lines.join('\n'), lines, owners, viewToHybridLine, hybridToViewLines };
}
