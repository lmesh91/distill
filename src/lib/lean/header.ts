import { isCode, tokensOf } from './tokens.ts';

/** What stands above the first command of a file of Lean. */
export interface Header {
	/** The line below `module` and `prelude`, where a new import can stand */
	start: number;
	/** The line below the last import, and `start` if there is none */
	end: number;
	/** What is imported */
	imports: string[];
	/** Where the last name that is imported ends in the text */
	importsEnd: number;
	/** `module` stands above the imports */
	isModule: boolean;
	/** The line of the first thing that is no import and no comment */
	code: number;
	/** Whether a command can stand on a line of its own at `end`, since nothing that belongs to the first command begins above it */
	hasRoom: boolean;
}

/** Read the imports of a file as Lean does, with the comments between them. */
export function headerOf(text: string): Header {
	const { tokens } = tokensOf(text);
	const header: Header = {
		start: 0,
		end: 0,
		imports: [],
		importsEnd: 0,
		isModule: false,
		code: Infinity,
		hasRoom: true
	};
	let line = 0;
	let offset = 0;
	/** Something of the header ends on this line. */
	let isBeside = false;
	/** `import` has come, and what it imports has not. */
	let isImport = false;
	const firstAt = (code: number) => ({
		...header,
		code,
		hasRoom: header.hasRoom && code >= header.end
	});
	for (const token of tokens) {
		const above = line;
		offset += token.text.length;
		line += token.text.split('\n').length - 1;
		if (token.kind === 'space') isBeside &&= line === above;
		else if (!isCode(token)) {
			// A comment that nobody ends has all the rest in it.
			if (token.isOpen) return isBeside ? { ...header, hasRoom: false } : header;
			// Nothing can be put into a comment that begins beside the last import.
			if (isBeside) {
				// A comment that describes the first command belongs to it.
				if (token.kind === 'doc') header.hasRoom = false;
				header.end = line + 1;
				if (header.imports.length === 0) header.start = header.end;
			}
		} else if (isImport && token.text === 'all') continue;
		else if (isImport && token.kind === 'name') {
			header.imports.push(token.text);
			header.importsEnd = offset;
			isImport = false;
			isBeside = true;
			header.end = line + 1;
		} else if (!isImport && /^(module|prelude)$/.test(token.text)) {
			isBeside = true;
			header.isModule ||= token.text === 'module';
			header.start = header.end = line + 1;
		} else if (!isImport && /^(import|public|meta)$/.test(token.text)) {
			// `public theorem` is no import.
			const next = tokens
				.slice(tokens.indexOf(token) + 1)
				.find((t) => isCode(t) && !/^(public|meta)$/.test(t.text));
			if (token.text !== 'import' && next?.text !== 'import') return firstAt(above);
			isImport ||= token.text === 'import';
			header.end = line + 1;
		} else return firstAt(above);
	}
	return header;
}

/** Files of Distill that have everything in them that answers the page */
const HAS_ENGINE = /^Distill(\.(Engine|Translate|Course|Levels\..*|Mathlib.*))?$/;

/**
 * The text that Lean gets for a document. A file of a library, such as `import Mathlib.Order.Basic`, says nothing of Distill, and then nobody in Lean could say it in
 * English. So Distill is imported behind the last import, where nothing that the author has written moves. The document itself stays as it is.
 */
export function withEngine(text: string): string {
	const { imports, importsEnd, isModule } = headerOf(text);
	if (imports.length === 0 || isModule || imports.some((name) => HAS_ENGINE.test(name)))
		return text;
	return `${text.slice(0, importsEnd)} import Distill.Engine${text.slice(importsEnd)}`;
}
