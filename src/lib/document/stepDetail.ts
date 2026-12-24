import { headerEnd, optionValue } from './serialize.ts';

/**
 * How much a step may leave to the reader. It is an option of the document (`distill.stepSize`), written into its text, so
 * it is saved and undone like everything else, and `lake` reads the file in the same way.
 */
export type StepDetail = 'learning' | 'usual';

const NAME = 'distill.stepSize';

function optionLine(lines: string[]): number {
	return lines.slice(0, headerEnd(lines)).findLastIndex((line) => optionValue(line, NAME) !== null);
}

export function stepDetail(source: string): StepDetail {
	const lines = source.split('\n');
	const at = optionLine(lines);
	return at >= 0 && optionValue(lines[at], NAME) === 'small' ? 'learning' : 'usual';
}

/** `source` with that setting. Nothing else in it changes. */
export function withStepDetail(source: string, detail: StepDetail): string {
	if (stepDetail(source) === detail) return source;
	const lines = source.split('\n');
	const at = optionLine(lines);
	const option = `set_option ${NAME} "small"`;
	if (detail === 'usual') lines.splice(at, 1);
	else if (at >= 0) lines[at] = option;
	else lines.splice(headerEnd(lines), 0, option);
	return lines.join('\n');
}
