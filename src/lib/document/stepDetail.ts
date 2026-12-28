import { isCode, textInString, tokensOf } from '../lean/tokens.ts';
import { headerOf } from '../lean/header.ts';

/**
 * How much a step may leave to the reader. It is an option of the document (`distill.stepSize`), written into its text, so
 * it is saved and undone like everything else, and `lake` reads the file in the same way.
 */
export type StepDetail = 'learning' | 'usual';

const NAME = 'distill.stepSize';

interface Setting {
	value: string;
	/** Where the command is, and the text in it that is its value */
	from: number;
	/** Somebody has written a comment into it. */
	hasComment: boolean;
	valueFrom: number;
	to: number;
}

/** What begins the first declaration. A setting below it is not one of the document. */
const DECLARES = new Set(
	'distill theorem lemma example def abbrev inductive structure class instance axiom opaque'.split(
		' '
	)
);

/** The last command above the declarations that sets the option. One in a comment is none, and `set_option … in` is about the next command only. */
function settingIn(source: string): Setting | undefined {
	const { tokens } = tokensOf(source);
	const all = tokens.filter(isCode);
	const end = all.findIndex(({ text }) => DECLARES.has(text));
	const code = end < 0 ? all : all.slice(0, end + 1);
	const at = code.findLastIndex(
		({ text }, i) =>
			text === 'set_option' &&
			code[i + 1]?.text === NAME &&
			code[i + 2]?.kind === 'string' &&
			code[i + 3]?.text !== 'in'
	);
	if (at < 0) return undefined;
	const [command, value] = [code[at], code[at + 2]];
	const to = value.from + value.text.length;
	return {
		value: textInString(value),
		from: command.from,
		hasComment: tokens.some((t) => t.kind === 'comment' && t.from > command.from && t.from < to),
		valueFrom: value.from,
		to
	};
}

export const stepDetail = (source: string): StepDetail =>
	settingIn(source)?.value === 'small' ? 'learning' : 'usual';

/** `source` with that setting. Nothing else in it changes. */
export function withStepDetail(source: string, detail: StepDetail): string {
	if (stepDetail(source) === detail) return source;
	const setting = settingIn(source);
	if (setting) {
		const { from, hasComment, valueFrom, to } = setting;
		const [before, after] = [source.slice(0, from), source.slice(to)];
		const isOwnLine = ['', '\n'].includes(before.slice(-1)) && ['', '\n'].includes(after[0] ?? '');
		const withValue = (value: string) => source.slice(0, valueFrom) + value + after;
		if (detail === 'learning') return withValue('"small"');
		if (!isOwnLine || hasComment) return withValue('"medium"');
		const without = before + after.slice(1);
		// Another one above it would count now.
		return stepDetail(without) === detail ? without : withValue('"medium"');
	}
	// Directly below the imports, where every command can stand. Whoever looks for a place further down has to know where each command ends.
	const lines = source.split('\n');
	const { end: line, code } = headerOf(source);
	// The first command begins on the line of the last import, so there is no line between them.
	if (code < line) return source;
	lines.splice(line, 0, `set_option ${NAME} "small"`);
	return lines.join('\n');
}
