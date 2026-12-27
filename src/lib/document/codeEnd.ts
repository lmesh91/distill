/**
 * Whether the code above a line has ended. Text can only start where it has, and in doubt it has not, so that no line of a proof becomes a comment.
 * Comments are only space for Lean, so they change nothing here.
 */

/** Commands that are over at the end of their line */
const ONE_LINERS = new Set('import open namespace section end set_option universe'.split(' '));

/** What has to go on in the next line */
const GOES_ON =
	/(?::=|=>|[,:;/=<>→↔∧∨←×∘∣≤≥≠∈⊆¬∀∃λ-]|(?<=\s)[+*|]|(?<![\p{L}\p{N}_.'])(?:by|where|do|then|else|from|in|with|calc|have|let|show|fun|if|match|mutual|deriving|extends|theorem|lemma|def|example|instance|structure|class|inductive|abbrev|axiom|variable|noncomputable|private|protected|partial|unsafe|scoped|local))$/u;

/** No code of Lean starts like a heading or a block of code. */
const IS_TEXT = /^(?:```|#+ )/;

/** What starts a line that belongs to the command above it. A row of a table has more bars, and no arrow. */
const IS_REST =
	/^(?:\|\s(?=[^|]*$|.*=>)|:=|=>|\|>|<\||[)\]}⟩]|(?:termination_by|decreasing_by|else|catch)(?!\p{L}))/u;

export class CodeEnd {
	private depth = 0;
	private comments = 0;
	/** What ends the string that is open */
	private string = '';
	private goesOn = false;
	/** Below an empty line, or a command that is over at the end of its line */
	private isApart = true;
	/** Lines that are moved in can belong to the last command. */
	private hasBody = false;
	private isText = false;
	/** The last command goes on in lines that are not moved in, so an empty line does not end it. */
	private isAtMargin = false;

	/** Whether this can be the next line, and be text */
	canBeText(line: string): boolean {
		if (!this.isOver) return false;
		if (IS_TEXT.test(line)) return true;
		if (this.isAtMargin) return false;
		if (/^\s/.test(line)) return this.isText && !this.hasBody;
		return !(this.hasBody && IS_REST.test(line));
	}

	/** Text can start on the next line. */
	private get isOver(): boolean {
		return this.isApart && !this.goesOn && !this.string && this.comments === 0 && this.depth === 0;
	}

	/** This line starts inside a string or a comment. */
	get isInside(): boolean {
		return this.string !== '' || this.comments > 0;
	}

	/** Go past a comment, which can stand anywhere in code. */
	passComment(): void {
		this.isText = true;
	}

	/** Go past text that somebody has written here as text, so the code above it is over. */
	passText(): void {
		Object.assign(this, { isText: true, isAtMargin: false, hasBody: false });
	}

	/** Go past a comment that is there already. A heading was written as text. */
	passProse(lines: string[]): void {
		if (this.isOver && IS_TEXT.test(lines[0] ?? '')) this.passText();
		else this.passComment();
	}

	/** Go past a line of a declaration in English. Below `proof`, a line at the margin is no part of it. */
	passEnglish(isInProof: boolean): void {
		Object.assign(this, {
			depth: 0,
			goesOn: false,
			isApart: isInProof,
			hasBody: true,
			isText: false,
			isAtMargin: false
		});
	}

	/** Go past a line of Lean. `isCommand`: it starts one. */
	pass(line: string, isCommand: boolean): void {
		const { isInside } = this;
		if (line.trim() === '' && !isInside) {
			this.isApart = true;
			return;
		}
		if (isCommand && !this.string && this.comments === 0) this.depth = 0;
		const { code, isDoc } = this.read(line);
		if (code === '' && !isDoc) return;
		const [word] = /^[^\s:([{]*/.exec(line)!;
		const isOneLiner = isCommand && ONE_LINERS.has(word);
		// An attribute and `/-- … -/` belong to what comes next.
		this.goesOn =
			isDoc || (GOES_ON.test(code) && !/ at \*$/.test(code)) || /^@\[[^\]]*\]$/.test(code);
		this.isApart = isOneLiner;
		this.hasBody = !isOneLiner;
		if (isCommand) this.isAtMargin = false;
		else if (!isInside && /^\S/.test(line) && !IS_REST.test(line)) this.isAtMargin = true;
		this.isText = false;
	}

	/** The code of a line, without its comments, the text of its strings and the space around it */
	read(line: string): { code: string; isDoc: boolean } {
		let code = '';
		let isDoc = false;
		for (let i = 0; i < line.length;) {
			const rest = line.slice(i);
			if (this.comments > 0) {
				const sign = /-\/|\/-/.exec(rest);
				if (!sign) break;
				this.comments += sign[0] === '/-' ? 1 : -1;
				i += sign.index + 2;
				if (this.comments === 0) code += ' ';
				if (this.comments === 0 && this.isInDoc) [isDoc, this.isInDoc] = [true, false];
			} else if (this.string) {
				const end =
					this.string === '"'
						? /^(?:\\.|[^"\\])*"/.exec(rest)?.[0].length
						: rest.indexOf(this.string) + this.string.length;
				if (!end || (this.string !== '"' && !rest.includes(this.string))) break;
				i += end;
				code += '"';
				this.string = '';
			} else if (rest.startsWith('--')) break;
			else if (rest.startsWith('/-')) {
				this.comments = 1;
				this.isInDoc = rest.startsWith('/--');
				i += 2;
			} else {
				// `r#"…"#`, a character such as `'"'`, a name such as `h'`, and anything else
				const raw = /^r(#*)"/.exec(rest);
				const token =
					raw?.[0] ??
					/^'(?:\\.[^']*|[^\\'])'|^[\p{L}\p{N}_.!?]+'*/u.exec(rest)?.[0] ??
					/^«[^»]*»/.exec(rest)?.[0] ??
					rest[0];
				if (raw) this.string = `"${raw[1]}`;
				else if (token === '"') this.string = '"';
				else if ('([{⟨'.includes(token)) this.depth++;
				else if (')]}⟩'.includes(token)) this.depth = Math.max(0, this.depth - 1);
				code += token;
				i += token.length;
			}
		}
		return { code: code.trim(), isDoc };
	}
	private isInDoc = false;
}

/**
 * What Lean reads as code in each line: no comments, and nothing of what strings say. Whoever looks for a command, an import or a setting
 * looks here, and never at the text itself: `-- this uses Distill` is no import.
 */
export function codeOf(lines: string[]): string[] {
	const reader = new CodeEnd();
	return lines.map((line) => reader.read(line).code);
}
