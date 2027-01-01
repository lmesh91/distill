/**
 * Whether the code above a line has ended. Text can only start where it has, and in doubt it has not, so that no line of a proof becomes a comment.
 * Comments are only space for Lean, so they change nothing here.
 */

import { isCode, OUTSIDE, tokensOf, type Inside } from '../lean/tokens.ts';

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
	private inside: Inside = OUTSIDE;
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
		// No text starts with the end of something.
		if (!this.isOver || /^[)\]}⟩]/.test(line)) return false;
		if (IS_TEXT.test(line)) return true;
		if (this.isAtMargin) return false;
		if (/^\s/.test(line)) return this.isText && !this.hasBody;
		return !(this.hasBody && IS_REST.test(line));
	}

	/** Text can start on the next line. */
	private get isOver(): boolean {
		return this.isApart && !this.goesOn && !this.isInside && this.depth === 0;
	}

	/** This line starts inside a string or a comment. */
	get isInside(): boolean {
		return this.inside.string !== '' || this.inside.comments > 0 || this.inside.holes.length > 0;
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
		if (isCommand && !isInside) this.depth = 0;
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
		const { tokens, inside } = tokensOf(line, this.inside);
		let code = '';
		let isDoc = false;
		for (const token of tokens) {
			if (token.kind === 'doc') isDoc = !token.isOpen;
			else if (isCode(token)) isDoc = false;
			if (token.kind === 'comment' || token.kind === 'doc') code += ' ';
			else if (token.kind === 'string') code += '"';
			else code += token.text;
			if (token.kind !== 'sign') continue;
			if ('([{⟨'.includes(token.text)) this.depth++;
			else if (')]}⟩'.includes(token.text)) this.depth = Math.max(0, this.depth - 1);
		}
		this.inside = inside;
		return { code: code.trim(), isDoc };
	}
}

/**
 * What Lean reads as code in each line: no comments, and nothing of what strings say. Whoever looks for a command, an import or a setting
 * looks here, and never at the text itself: `-- this uses Distill` is no import.
 */
export function codeOf(lines: string[]): string[] {
	const reader = new CodeEnd();
	return lines.map((line) => reader.read(line).code);
}
