import { isCode, tokensOf, type Token } from '../../src/lib/lean/tokens.ts';

/**
 * Whether checking a text could run a program, for text that was pasted from outside.
 *
 * Lean runs code of a document only through a few words of its language, such as `#eval` or `macro`, and through some
 * attributes. They are all here, and so are the names of the types that programs with effects have. English and plain
 * theorems need none of them. The text is not parsed: a word in a comment counts, too, since a mistake in that
 * direction costs a question, and in the other one it runs a program.
 *
 * The lists are for the version of Lean in `lean/lean-toolchain`. `e2e/words.ts` fails if there is another one, or if
 * Distill has a new command or attribute, until somebody has looked at what is new and changed `reviewed`.
 */

export const reviewed = {
	lean: '4.36.0',
	/** Distill's own commands. Some take a text and read it as Lean once more, and are noticed below. */
	commands: [
		'commandTactic_internals_',
		'conceptCmd',
		'factCmd',
		// It names theorems, and only their types are looked at. Nothing of the document is run or read as Lean once more.
		'inFullCmd',
		'latexCmd',
		'latexPatternCmd',
		'leanFormCmd',
		'obviousCmd',
		'preferLeanCmd',
		'proofMethodCmd',
		'wordingCmd'
	],
	/**
	 * The ones that a document gets with `open Distill.English`. They make a theorem or a definition from sentences, and run nothing
	 * of it. The Lean and the attributes that can be written in them are noticed by their own words. `distillWordsCmd` makes new words,
	 * and counts.
	 */
	scopedCommands: [
		'distillDefCmd',
		'distillExampleCmd',
		'distillInductiveCmd',
		'distillInstanceCmd',
		'distillLemmaCmd',
		'distillModified',
		'distillStructureCmd',
		'distillTextbook',
		'distillTheoremCmd',
		'distillWordsCmd'
	],
	/** Distill's attributes that register a function, which then runs. */
	runningAttributes: [
		'distill_clause',
		'distill_indented_section',
		'distill_section_extract',
		'distill_step_render',
		'distill_trace'
	],
	/** The ones that only name things. In a document they are written as `distill_name` and so on. */
	namingAttributes: [
		'distillAdjectiveAttr',
		'distillExtAttr',
		'distillLatexAttr',
		'distillNameAttr',
		'distillNotationAttr',
		'distillNounAttr',
		'distillOperationAttr',
		'distillPhraseAttr',
		'distillUnfoldAttr'
	]
};

/** Commands that begin with `#` and only show something. Every other one counts. */
const showing = new Set(
	'check check_failure print synth reduce exit where version guard_msgs guard_expr time help'.split(
		' '
	)
);

/** Attributes that only say how a theorem or a definition is used. Every other one counts. */
const describing = new Set(
	`simp seval ext refl symm trans congr norm_cast coe grind lia instance default_instance reducible
	instance_reducible implicit_reducible irreducible semireducible inline always_inline macro_inline noinline
	specialize nospecialize elab_as_elim match_pattern inherit_doc deprecated class recursor induction_eliminator
	cases_eliminator local scoped expose no_expose spec suggest_for to_additive
	distill_name distill_noun distill_adjective distill_operation distill_operations distill_phrase distill_notation
	distill_latex distill_ext distill_unfold distill_signature`.split(/\s+/)
);

/** Settings that are about proofs and how they are shown. Others can write files. */
const describingOptions =
	/^(maxHeartbeats|maxRecDepth|autoImplicit|relaxedAutoImplicit|warningAsError|(linter|pp|synthInstance|distill)\..*)$/;

const running = new Set(
	`run_cmd run_elab run_meta run_tac by_elab elab elab_rules elab_stx_quot elabToSyntax macro macro_rules syntax
	binder_predicate leading_parser trailing_parser initialize builtin_initialize unsafe implemented_by extern
	test_extern include_str idbg dbg_trace dbgTrace native native_decide bv_decide bv_check reduceBool reduceNat
	ofReduceBool ofReduceNat trustCompiler set_library_suggestions show_panel_widgets unlock_limits
	grind_propagator builtin_grind_propagator wording lean_form prefer_lean proof_method tactic_internals eval_prec eval_prio
	IO EIO BaseIO MetaM CoreM MacroM TacticM TermElabM CommandElabM CommandElab TermElab Elab Macro`.split(
		/\s+/
	)
);
const runningShapes = /^(declare_|register_|unsafe[A-Z]|(builtin_)?(cbv_)?d?simprocs?(_|$))/;

const words = /[\p{L}_][\p{L}\p{N}_!?'₀-₉]*/gu;

export function canRunPrograms(text: string): boolean {
	for (const [word] of text.matchAll(words))
		if (running.has(word) || runningShapes.test(word)) return true;
	if (/\\(x[\da-f]{2}|u[\da-f]{4}|\r?\n)/i.test(text)) return true;
	for (const [, command] of text.matchAll(/#\s*([a-z][\w!?]*)/g))
		if (!showing.has(command)) return true;
	// The rest is about words that come one after another, with comments and lines between them. A comment is read, too: if this is wrong about where
	// one ends, it must not have left anything out.
	return [text, ...commentsIn(text)].some((part) => {
		const code = tokensOf(part).tokens.filter(isCode);
		return code.some(({ text: word }, i) => {
			const next = code[i + 1]?.text ?? '';
			// New words of Distill can be put together from pieces, and a string can hide what is in it.
			if (word === 'distill') return /^(noun|adjective|operation|phrase)$/.test(next);
			if (word === 'set_option') return !describingOptions.test(next);
			if (word === 'attribute')
				return next === '[' ? !onlyDescribes(code.slice(i + 2)) : isOpen(next);
			return word === '@' && next === '[' && !onlyDescribes(code.slice(i + 2));
		});
	});
}

/** "attribute" can be a word of a text. Before a sign, it is hard to say what it is. */
const isOpen = (next: string) => /^[^\p{L}\p{N}\s.,;:!?")'*-]/u.test(next);

/** What the comments and strings of `text` say, and what is in those */
function commentsIn(text: string): string[] {
	const inner = tokensOf(text)
		.tokens.filter((t) => t.kind === 'comment' || t.kind === 'doc' || t.kind === 'string')
		.map((t) => t.text.slice(t.kind === 'string' ? 1 : 2));
	return inner.flatMap((part) => [part, ...commentsIn(part)]);
}

/**
 * Whether the list of attributes that `code` begins with has nothing in it but attributes from `describing`: `simp, ext high]`. Whatever is not
 * as simple as that counts as something else, such as a list that nobody closes, or `(attr := …)`, which gives attributes to something else.
 */
function onlyDescribes(code: Token[]): boolean {
	const closing: Record<string, string> = { '[': ']', '(': ')', '{': '}', '⟨': '⟩' };
	const open: string[] = [];
	/** The name of an attribute comes next. */
	let isStart = true;
	for (const [i, { kind, text, isOpen: isCut }] of code.entries()) {
		// The braces of `s!"{…}"` have code in them, and this does not read that.
		if (isCut || (kind === 'string' && /!$/.test(code[i - 1]?.text ?? ''))) return false;
		if (isStart) {
			if (/^[←-]$/.test(text) || text === 'local' || text === 'scoped') continue;
			if (kind !== 'name' || !describing.has(text.replace(/!$/, ''))) return false;
			isStart = false;
		} else if (text in closing) {
			if (text === '(' && code[i + 1]?.text === 'attr') return false;
			open.push(closing[text]);
		} else if (/^[\])}⟩]$/.test(text)) {
			if (open.length === 0) return text === ']';
			if (open.pop() !== text) return false;
		} else if (text === ',' && open.length === 0) isStart = true;
	}
	return false;
}

/** A line that begins something: neither empty nor indented. */
const begins = (line: string | undefined) => line !== undefined && /^\S/.test(line);

/**
 * What an edit has to do with: the lines that it changed, the command that they stand in, and what is right before that
 * without an empty line, since a command can go on in the next line.
 */
export function surroundings(before: string, after: string): string {
	const [old, now] = [before.split('\n'), after.split('\n')];
	let first = 0;
	while (first < old.length && first < now.length && old[first] === now[first]) first++;
	let same = 0;
	while (
		same < Math.min(old.length, now.length) - first &&
		old[old.length - 1 - same] === now[now.length - 1 - same]
	)
		same++;
	let last = now.length - same;
	while (first > 0 && !begins(now[first])) first--;
	while (first > 0 && now[first - 1].trim() !== '') first--;
	while (last < now.length && !begins(now[last])) last++;
	return now.slice(Math.max(first, 0), last).join('\n');
}
