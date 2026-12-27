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
	let at = 0;
	/** Where the last import ends */
	let last = -1;
	const lineBelow = (offset: number) => text.slice(0, offset).split('\n').length;
	const header: Header = { start: 0, end: 0, imports: [], code: Infinity };
	while (at < text.length) {
		const rest = text.slice(at);
		const space = /^(?:\s+|--.*)/.exec(rest);
		const word = /^(?:(?:public\s+|meta\s+)*(import)\s+(?:all\s+)?(\S*)|(?:module|prelude)\b)/.exec(
			rest
		);
		if (space) at += space[0].length;
		else if (word) {
			at += word[0].length;
			header.end = lineBelow(at);
			last = at;
			if (word[1]) header.imports.push(word[2]);
			else header.start = header.end;
		} else if (rest.startsWith('/-')) {
			// These comments can have others in them.
			const isBeside = last >= 0 && !text.slice(last, at).includes('\n');
			let depth = 0;
			do {
				const next = text.slice(at).search(/\/-|-\//);
				if (next < 0) return header;
				depth += text.startsWith('/-', at + next) ? 1 : -1;
				at += next + 2;
			} while (depth > 0);
			// Nothing can be put into a comment that begins beside the last import.
			if (isBeside) [header.end, last] = [lineBelow(at), at];
		} else return { ...header, code: lineBelow(at) - 1 };
	}
	return header;
}
