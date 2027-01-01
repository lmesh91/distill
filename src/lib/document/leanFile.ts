import { OUTSIDE, tokensOf } from '../lean/tokens.ts';
import { projectView } from './project.ts';
import {
	cloneBlockDocument,
	isBlankStep,
	leadingWhitespace,
	type BlockDocument,
	type ProjectedView,
	type StepNode
} from './types.ts';

const spaces = (n: number) => ' '.repeat(n);

/** Lines that begin `by` columns further to the right, or to the left. What a string has on a line belongs to the string. */
function movedBy(lines: string[], by: number): string[] {
	let inside = OUTSIDE;
	return lines.map((line) => {
		const isInString = inside.string !== '';
		inside = tokensOf(line, inside).inside;
		if (!line.trim() || isInString) return line;
		return by > 0 ? spaces(by) + line : line.slice(Math.min(-by, leadingWhitespace(line).length));
	});
}

interface Place {
	line: number;
	character: number;
}

/** What begins at a place: the `·` of a case, or the words of a line */
interface Mark extends Place {
	text: string;
}

/** The Lean of Code view as Lean can read it: the same words, and some begin in another column. */
export interface LeanFile {
	text: string;
	/** In the order of the text: where the same mark is in the view and here. Nothing, if it is the same text. */
	marks: { inView: Mark; inFile: Mark }[];
}

/** A `·` is on a line of its own, if the step after it begins too far to the left. */
const marksOf = ({ lines, owners }: ProjectedView): Mark[] =>
	lines.flatMap((text, line) => {
		const { bullet, isRaw, coversSubtree } = owners[line];
		const isBullet = !isRaw && coversSubtree && [...text].every((ch) => ch === ' ' || ch === '·');
		const before = bullet ?? (isBullet ? text : '');
		const marks = [...before].flatMap((text, character) =>
			text === '·' ? [{ line, character, text }] : []
		);
		const rest = text.slice(before.length);
		if (!rest.trim() && marks.length > 0) return marks;
		const indent = leadingWhitespace(rest).length;
		return [...marks, { line, character: before.length + indent, text: rest.slice(indent) }];
	});

/** How far each step has to go to the right, so that all steps of a level begin in one column. Nothing, if they do. */
function shiftsOf(doc: BlockDocument): Map<StepNode, number> | undefined {
	const shifts = new Map<StepNode, number>();
	const align = (steps: StepNode[], parentColumn?: number, by = 0) => {
		const written = steps.filter((s) => s.origin === 'authored' && !isBlankStep(s));
		if (written.length === 0) return;
		const isInEnglish = written.every((s) => s.language === 'english' || s.kind === 'remark');
		const column = isInEnglish ? (parentColumn ?? written[0].indent.length + by) : undefined;
		for (const step of written) {
			const own = column === undefined ? by : column - step.indent.length;
			if (own !== 0) shifts.set(step, own);
			const begins = step.indent.length + own;
			align(step.children, step.language === 'english' ? begins + 2 : undefined, own);
		}
	};
	for (const b of doc.blocks) if (b.kind === 'declaration') align(b.steps);
	return shifts.size > 0 ? shifts : undefined;
}

/**
 * An author can indent one claim more than the last one, and the steps under it as far as they like. Code view keeps these columns, since what is typed there goes to
 * the same place of the document. For Lean, all steps of a level have to begin in one column, and so do the lines that it has around them.
 */
export function leanFileOf(doc: BlockDocument, view: ProjectedView): LeanFile {
	const asItIs = { text: view.text, marks: [] };
	if (!shiftsOf(doc)) return asItIs;
	const regular = cloneBlockDocument(doc);
	for (const [step, by] of shiftsOf(regular) ?? []) {
		step.indent = spaces(Math.max(0, step.indent.length + by));
		step.rawLines = movedBy(step.rawLines, by);
		step.leanLines &&= movedBy(step.leanLines, by);
		const around = step.leanSection;
		if (around) {
			const [opener, closer] = [movedBy(around.opener, by), movedBy(around.closer, by)];
			step.leanSection = { ...around, opener, closer };
		}
	}
	const file = projectView(regular, 'lean');
	const [inView, inFile] = [marksOf(view), marksOf(file)];
	// Both are made of the same steps. If they were not the same words, Lean would check something else than what is shown.
	if (inView.length !== inFile.length || inView.some((m, i) => m.text !== inFile[i].text))
		return asItIs;
	return { text: file.text, marks: inView.map((m, i) => ({ inView: m, inFile: inFile[i] })) };
}

/** The place that is as far behind its mark as `place` is, where `from` and `to` say where the marks are */
function follow(
	{ marks }: LeanFile,
	{ line, character }: Place,
	from: 'inView' | 'inFile',
	to: 'inView' | 'inFile'
): Place {
	const onLine = marks.filter((m) => m[from].line === line);
	if (onLine.length === 0) return { line, character };
	const i = onLine.findLastIndex((m) => m[from].character <= character);
	// In the spaces before all of it
	const first = onLine[0][to];
	if (i < 0) return { line: first.line, character: Math.min(character, first.character) };
	const mark = onLine[i];
	const next = onLine[i + 1]?.[to];
	const moved = mark[to].character + character - mark[from].character;
	return {
		line: mark[to].line,
		character:
			next?.line === mark[to].line ? Math.min(moved, Math.max(0, next.character - 1)) : moved
	};
}

/** A place of the view, in the text that Lean has. */
export const placeInFile = (file: LeanFile, place: Place): Place =>
	follow(file, place, 'inView', 'inFile');

/** What Lean says about a place, at the same words of the view. */
export function rangeInView(
	file: LeanFile,
	{ start, end }: { start: Place; end?: Place }
): { start: Place; end?: Place } {
	const inView = (place: Place) => follow(file, place, 'inFile', 'inView');
	return { start: inView(start), ...(end && { end: inView(end) }) };
}
