/**
 * The source in pieces, cut at any character.
 *
 * One line can hold the end of a header, a whole proof, a comment and the next theorem. If a line belonged
 * to one of them, an edit of that one would take the others with it. So each part of the document owns a
 * piece of text, and a piece knows whether it goes on in the line where the one above it ends. The pieces
 * one after the other are the source, byte for byte.
 */
import type { InteractiveDecl, InteractiveStep, RpcSpan } from '$lib/lean/client';

/** That a piece goes on in the line of the piece above it. */
export interface Joined {
	/** The last word of the piece above. If that has changed, this piece starts a line of its own. */
	after: string;
	/** The column where it starts. Lines below can be aligned with it. */
	column: number;
}

export interface Place {
	line: number;
	character: number;
}

export interface Pieces {
	lines: string[];
	joined: (Joined | undefined)[];
	/** Where each piece starts in the source. */
	starts: Place[];
}

const lastWord = (text: string): string => {
	const end = text.trimEnd();
	let start = end.length;
	while (start > 0 && end[start - 1].trim() !== '') start--;
	return end.slice(start);
};

/** Whether a piece still goes on in the line `above`. */
export const goesOnFrom = (joined: Joined | undefined, above: string | undefined): boolean =>
	joined !== undefined && above !== undefined && lastWord(above) === joined.after;

export function cutIntoPieces(lines: string[], cuts: Place[]): Pieces {
	const pieces: Pieces = { lines: [], joined: [], starts: [] };
	lines.forEach((text, line) => {
		const at = cuts
			.filter((c) => c.line === line && c.character < text.length)
			.map((c) => c.character)
			.filter((c) => text.slice(0, c).trim() !== '');
		const columns = [0, ...new Set(at)].sort((a, b) => a - b);
		columns.forEach((column, i) => {
			pieces.lines.push(text.slice(column, columns[i + 1]));
			pieces.joined.push(
				i ? { after: lastWord(text.slice(columns[i - 1], column)), column } : undefined
			);
			pieces.starts.push({ line, character: column });
		});
	});
	return pieces;
}

/** Pieces `[from, to)` as lines: a piece that goes on in a line is put back there. */
export function linesOfPieces({ lines, joined }: Pieces, from: number, to: number): string[] {
	const out: string[] = [];
	for (let i = from; i < Math.min(to, lines.length); i++) {
		if (i > from && joined[i]) out[out.length - 1] += lines[i];
		else out.push(lines[i]);
	}
	return out;
}

/** The piece that a place in the source is in. A place between two pieces is the start of the second. */
export function pieceAt({ starts }: Pieces, { line, character }: Place): Place {
	let i = starts.findLastIndex(
		(s) => s.line < line || (s.line === line && s.character <= character)
	);
	if (i < 0) i = 0;
	const isHere = starts[i]?.line === line;
	return { line: i, character: isHere ? character - starts[i].character : character };
}

export function spanInPieces(pieces: Pieces, span: RpcSpan): RpcSpan {
	const start = pieceAt(pieces, { line: span.startLine, character: span.startChar });
	const last = pieceAt(pieces, {
		line: span.endLine,
		character: Math.max(0, span.endChar - 1)
	});
	return {
		startLine: start.line,
		startChar: start.character,
		endLine: last.line,
		endChar: span.endChar > 0 ? last.character + 1 : 0
	};
}

const stepInPieces = (pieces: Pieces, step: InteractiveStep): InteractiveStep => ({
	...step,
	leanSpans: step.leanSpans.map((s) => spanInPieces(pieces, s)),
	...(step.children && { children: step.children.map((c) => stepInPieces(pieces, c)) })
});

/** A declaration with all of its places counted in pieces. */
export const declInPieces = (pieces: Pieces, decl: InteractiveDecl): InteractiveDecl => ({
	...decl,
	span: spanInPieces(pieces, decl.span),
	...(decl.headerSpan && { headerSpan: spanInPieces(pieces, decl.headerSpan) }),
	...(decl.bodySpan && { bodySpan: spanInPieces(pieces, decl.bodySpan) }),
	...(decl.steps && { steps: decl.steps.map((s) => stepInPieces(pieces, s)) })
});

const isBefore = (a: Place, b: Place) =>
	a.line < b.line || (a.line === b.line && a.character < b.character);

export function startOf(decl: InteractiveDecl): Place {
	const [a, b] = [decl.span, decl.headerSpan ?? decl.span].map((s) => ({
		line: s.startLine,
		character: s.startChar
	}));
	return isBefore(b, a) ? b : a;
}

/**
 * The declarations in the order of the source, each once. `@[to_additive]` and `where` make more of them
 * inside another one, which has their text. Another command on the same line is not inside it.
 */
export function withoutGenerated(decls: InteractiveDecl[]): InteractiveDecl[] {
	const out: InteractiveDecl[] = [];
	const sorted = [...decls].sort((a, b) => {
		const [x, y] = [startOf(a), startOf(b)];
		return x.line - y.line || x.character - y.character;
	});
	for (const decl of sorted) {
		const last = out.at(-1);
		const start = startOf(decl);
		const isGenerated =
			last !== undefined &&
			(!isBefore(startOf(last), start) ||
				isBefore(start, { line: last.span.endLine, character: last.span.endChar }));
		if (!isGenerated) out.push(decl);
		else if (!last.steps?.length && decl.steps?.length) out[out.length - 1] = decl;
	}
	return out;
}

const isLean = (step: InteractiveStep) => step.sourceMode !== 'english';
const isWritten = (step: InteractiveStep) => step.origin !== 'generated' && !step.folded;

/**
 * Where to cut: around each declaration, between a header and its proof, and between the steps of Lean that
 * are on one line, where Lean says that they can be parted.
 */
export function cutsFor(lines: string[], decls: InteractiveDecl[]): Place[] {
	const cuts: Place[] = [];
	for (const decl of decls) {
		cuts.push(startOf(decl));
		if (decl.bodySpan && decl.headerOrigin !== 'english')
			cuts.push({ line: decl.bodySpan.startLine, character: decl.bodySpan.startChar });

		const ends: Place[] = [];
		const canStart = new Set(decl.stepStarts?.map((p) => `${p.line}:${p.character}`));
		const visit = (steps: InteractiveStep[]) => {
			for (const step of steps) {
				if (!isWritten(step)) continue;
				const [span] = step.leanSpans;
				if (span && isLean(step)) {
					ends.push({ line: span.endLine, character: span.endChar });
					if (canStart.has(`${span.startLine}:${span.startChar}`))
						cuts.push({ line: span.startLine, character: span.startChar });
				}
				visit(step.children ?? []);
			}
		};
		if (decl.bodySpan && decl.headerSpan && decl.headerOrigin !== 'english')
			ends.push({ line: decl.headerSpan.endLine, character: decl.headerSpan.endChar });
		visit(decl.steps ?? []);
		// A comment after a step is not part of it.
		for (const c of decl.comments ?? [])
			if (ends.some((e) => e.line === c.line && e.character <= c.character)) cuts.push(c);

		const last = decl.steps?.filter(isWritten).at(-1);
		if (!last || isLean(last)) {
			// What comes after a declaration on its line is a comment or another command.
			const { endLine, endChar } = decl.span;
			const rest = (lines[endLine] ?? '').slice(endChar);
			if (rest.trim() !== '')
				cuts.push({ line: endLine, character: endChar + rest.length - rest.trimStart().length });
		}
	}
	return cuts;
}
