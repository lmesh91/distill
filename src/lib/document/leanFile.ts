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

/** The Lean of Code view as Lean can read it. It has the same lines as the view, and some begin in another column. */
export interface LeanFile {
	text: string;
	/** By line: how many columns further to the right it begins than in the view. */
	moved: number[];
}

/**
 * An author can indent one claim more than the last one, and the steps under it as far as they like. Code view keeps these columns, since what is typed there goes to
 * the same place of the document. For Lean, all steps of a level have to begin in one column, and so do the lines that it has around them.
 */
export function leanFileOf(doc: BlockDocument, view: ProjectedView): LeanFile {
	const regular = cloneBlockDocument(doc);
	const shift = (step: StepNode, by: number) => {
		const move = (lines: string[]) => movedBy(lines, by);
		step.indent = spaces(Math.max(0, step.indent.length + by));
		step.rawLines = move(step.rawLines);
		step.leanLines &&= move(step.leanLines);
		const around = step.leanSection;
		if (around)
			step.leanSection = { ...around, opener: move(around.opener), closer: move(around.closer) };
	};
	const align = (steps: StepNode[], parent?: StepNode, by = 0) => {
		const written = steps.filter((s) => s.origin === 'authored' && !isBlankStep(s));
		const isInEnglish = written.every((s) => s.language === 'english' || s.kind === 'remark');
		const column =
			written.length === 0 || !isInEnglish
				? undefined
				: parent?.language === 'english'
					? parent.indent.length + 2
					: written[0].indent.length + by;
		for (const step of written) {
			const own = column === undefined ? by : column - step.indent.length;
			shift(step, own);
			align(step.children, step, own);
		}
	};
	for (const b of regular.blocks) if (b.kind === 'declaration') align(b.steps);
	const file = projectView(regular, 'lean');
	// The first step of a case is on the line of its `·`.
	const begins = ({ lines, owners }: ProjectedView, i: number) => {
		const bullet = owners[i].bullet?.length ?? 0;
		return bullet + leadingWhitespace(lines[i].slice(bullet)).length;
	};
	const wordsOf = (v: ProjectedView, i: number) => v.lines[i].slice(begins(v, i));
	// Whatever the view says stays as it is, if the lines are not the same ones.
	const isSame =
		file.lines.length === view.lines.length &&
		file.lines.every((_, i) => wordsOf(file, i) === wordsOf(view, i));
	if (!isSame) return { text: view.text, moved: view.lines.map(() => 0) };
	return { text: file.text, moved: file.lines.map((_, i) => begins(file, i) - begins(view, i)) };
}

interface Place {
	line: number;
	character: number;
}

/** A place of the view, in the text that Lean has. */
export const placeInFile = (file: LeanFile, { line, character }: Place): Place => ({
	line,
	character: Math.max(0, character + (file.moved[line] ?? 0))
});

/** What Lean says about a place, at the same words of the view. */
export function rangeInView(
	file: LeanFile,
	{ start, end }: { start: Place; end?: Place }
): { start: Place; end?: Place } {
	const inView = ({ line, character }: Place) => ({
		line,
		character: Math.max(0, character - (file.moved[line] ?? 0))
	});
	return { start: inView(start), ...(end && { end: inView(end) }) };
}
