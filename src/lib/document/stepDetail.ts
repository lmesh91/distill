import { isCode, textInString, tokensOf } from '../lean/tokens.ts';
import { headerOf } from '../lean/header.ts';

/**
 * How much a step may leave to the reader. It is an option of the document (`distill.stepSize`), written into its text, so
 * it is saved and undone like everything else, and `lake` reads the file in the same way.
 */
export type StepDetail = 'small' | 'medium' | 'large';

/** What Lean uses if a document says nothing */
const DEFAULT: StepDetail = 'large';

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
	const code = tokens.filter(isCode);
	/** Where the settings are that hold here, each for as long as its section */
	const sections: number[][] = [[]];
	/** Inside of brackets, a word is no command: `attribute [local instance] …` */
	let depth = 0;
	for (const [i, { kind, text }] of code.entries()) {
		if (kind !== 'name') {
			if ('([{⟨'.includes(text)) depth++;
			else if (')]}⟩'.includes(text)) depth = Math.max(0, depth - 1);
		} else if (depth === 0) {
			if (DECLARES.has(text)) break;
			if (text === 'section' || text === 'namespace') sections.push([]);
			if (text === 'end' && sections.length > 1) sections.pop();
			const isSetting = text === 'set_option' && code[i + 1]?.text === NAME;
			if (isSetting && code[i + 2]?.kind === 'string' && code[i + 3]?.text !== 'in')
				sections.at(-1)!.push(i);
		}
	}
	const at = sections.flat().at(-1) ?? -1;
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

export function stepDetail(source: string): StepDetail {
	const value = settingIn(source)?.value;
	return value === 'small' || value === 'medium' ? value : DEFAULT;
}

/** `source` with that setting. Nothing else in it changes. */
export function withStepDetail(source: string, detail: StepDetail): string {
	if (stepDetail(source) === detail) return source;
	const setting = settingIn(source);
	if (setting) {
		const { from, hasComment, valueFrom, to } = setting;
		const [before, after] = [source.slice(0, from), source.slice(to)];
		const isOwnLine = ['', '\n'].includes(before.slice(-1)) && ['', '\n'].includes(after[0] ?? '');
		const withValue = (value: string) => source.slice(0, valueFrom) + value + after;
		if (detail !== DEFAULT || !isOwnLine || hasComment) return withValue(`"${detail}"`);
		const without = before + after.slice(1);
		// Another one above it would count now.
		return stepDetail(without) === detail ? without : withValue(`"${detail}"`);
	}
	// Directly below the imports, where every command can stand. Whoever looks for a place further down has to know where each command ends.
	const lines = source.split('\n');
	const { end: line, hasRoom } = headerOf(source);
	// The first command begins on the line of the last import, so there is no line between them.
	if (!hasRoom) return source;
	lines.splice(line, 0, `set_option ${NAME} "${detail}"`);
	return lines.join('\n');
}
