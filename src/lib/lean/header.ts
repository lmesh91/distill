import { isCode, tokensOf } from './tokens.ts';

/** What stands above the first command of a file of Lean. */
export interface Header {
	/** The line below `module` and `prelude`, where a new import can stand */
	start: number;
	/** The line below the last import, and `start` if there is none */
	end: number;
	/** What is imported */
	imports: string[];
	/** The line of the first thing that is no import and no comment */
	code: number;
}

/** Read the imports of a file as Lean does, with the comments between them. */
export function headerOf(text: string): Header {
	const { tokens } = tokensOf(text);
	const header: Header = { start: 0, end: 0, imports: [], code: Infinity };
	let line = 0;
	/** Something of the header ends on this line. */
	let isBeside = false;
	/** `import` has come, and what it imports has not. */
	let isImport = false;
	for (const token of tokens) {
		const above = line;
		line += token.text.split('\n').length - 1;
		if (token.kind === 'space') isBeside &&= line === above;
		else if (!isCode(token)) {
			// A comment that nobody ends has all the rest in it.
			if (token.isOpen) return header;
			// Nothing can be put into a comment that begins beside the last import.
			if (isBeside) {
				header.end = line + 1;
				if (header.imports.length === 0) header.start = header.end;
			}
		} else if (isImport && token.text === 'all') continue;
		else if (isImport && token.kind === 'name') {
			header.imports.push(token.text);
			isImport = false;
			isBeside = true;
			header.end = line + 1;
		} else if (!isImport && /^(module|prelude)$/.test(token.text)) {
			isBeside = true;
			header.start = header.end = line + 1;
		} else if (!isImport && /^(import|public|meta)$/.test(token.text)) {
			// `public theorem` is no import.
			const next = tokens
				.slice(tokens.indexOf(token) + 1)
				.find((t) => isCode(t) && !/^(public|meta)$/.test(t.text));
			if (token.text !== 'import' && next?.text !== 'import') return { ...header, code: above };
			isImport ||= token.text === 'import';
			header.end = line + 1;
		} else return { ...header, code: above };
	}
	return header;
}
