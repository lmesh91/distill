/** What stands above the first command of a file of Lean. */
export interface Header {
	/** The line below `module` and `prelude`, where a new import can stand */
	start: number;
	/** The line below the last import, and `start` if there is none */
	end: number;
	hasImports: boolean;
	/** The line of the first thing that is no import and no comment */
	code: number;
}

/** Read the imports of a file as Lean does, with the comments between them. */
export function headerOf(text: string): Header {
	let at = 0;
	const lineBelow = (offset: number) => text.slice(0, offset).split('\n').length;
	const header: Header = { start: 0, end: 0, hasImports: false, code: Infinity };
	while (at < text.length) {
		const rest = text.slice(at);
		const space = /^(?:\s+|--.*)/.exec(rest);
		const word = /^(?:(?:public\s+|meta\s+)*(import)\s+(?:all\s+)?\S*|(?:module|prelude)\b)/.exec(
			rest
		);
		if (space) at += space[0].length;
		else if (word) {
			at += word[0].length;
			header.end = lineBelow(at);
			if (word[1]) header.hasImports = true;
			else header.start = header.end;
		} else if (rest.startsWith('/-')) {
			// These comments can have others in them.
			let depth = 0;
			do {
				const next = text.slice(at).search(/\/-|-\//);
				if (next < 0) return header;
				depth += text.startsWith('/-', at + next) ? 1 : -1;
				at += next + 2;
			} while (depth > 0);
		} else return { ...header, code: lineBelow(at) - 1 };
	}
	return header;
}
