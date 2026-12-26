/**
 * Text that was copied from a LaTeX file, as Distill reads it. Markup goes away and commands become signs. No
 * word, number or sign of the mathematics is lost or changed: a command that is not known here stays as it is, so the author
 * sees it, and Distill says that it cannot read it. A `*` is added only where `x^{2}y` would grow together to `x^2y`.
 */

/** Signs that Distill has a key for are written with it: `2 * k`, `A \ B`, `a | b`. */
const SIGNS: Record<string, string> = {
	in: '∈',
	notin: '∉',
	ni: '∋',
	subseteq: '⊆',
	subset: '⊂',
	supseteq: '⊇',
	supset: '⊃',
	nsubseteq: '⊈',
	subsetneq: '⊊',
	cup: '∪',
	cap: '∩',
	bigcup: '⋃',
	bigcap: '⋂',
	setminus: ' \\ ',
	smallsetminus: ' \\ ',
	backslash: ' \\ ',
	emptyset: '∅',
	varnothing: '∅',
	times: '×',
	cdot: ' * ',
	ast: ' * ',
	lt: '<',
	gt: '>',
	le: '≤',
	leq: '≤',
	leqslant: '≤',
	ge: '≥',
	geq: '≥',
	geqslant: '≥',
	ne: '≠',
	neq: '≠',
	equiv: '≡',
	approx: '≈',
	sim: '∼',
	cong: '≅',
	mid: ' | ',
	vert: '|',
	lvert: '|',
	rvert: '|',
	nmid: '∤',
	to: '→',
	rightarrow: '→',
	longrightarrow: '→',
	mapsto: '↦',
	longmapsto: '↦',
	Rightarrow: '⇒',
	implies: '⇒',
	Longrightarrow: '⇒',
	Leftarrow: '⇐',
	impliedby: '⇐',
	Leftrightarrow: '⇔',
	Longleftrightarrow: '⇔',
	iff: '⇔',
	leftrightarrow: '↔',
	neg: '¬',
	lnot: '¬',
	wedge: '∧',
	land: '∧',
	vee: '∨',
	lor: '∨',
	forall: '∀',
	exists: '∃',
	circ: '∘',
	infty: '∞',
	pm: '±',
	sum: '∑',
	prod: '∏',
	colon: ':',
	langle: '⟨',
	rangle: '⟩',
	lfloor: '⌊',
	rfloor: '⌋',
	lceil: '⌈',
	rceil: '⌉',
	dots: '...',
	ldots: '...',
	cdots: '...',
	prime: "'",
	alpha: 'α',
	beta: 'β',
	gamma: 'γ',
	delta: 'δ',
	varepsilon: 'ε',
	epsilon: 'ε',
	eta: 'η',
	theta: 'θ',
	kappa: 'κ',
	lambda: 'λ',
	mu: 'μ',
	nu: 'ν',
	xi: 'ξ',
	pi: 'π',
	rho: 'ρ',
	sigma: 'σ',
	tau: 'τ',
	phi: 'φ',
	varphi: 'φ',
	chi: 'χ',
	psi: 'ψ',
	omega: 'ω',
	ell: 'ℓ',
	Gamma: 'Γ',
	Delta: 'Δ',
	Theta: 'Θ',
	Lambda: 'Λ',
	Sigma: 'Σ',
	Phi: 'Φ',
	Psi: 'Ψ',
	Omega: 'Ω'
};
/** Signs that stand between two things, with a space on both sides. */
const BETWEEN = /^[∈∉∋⊆⊂⊇⊃⊈⊊∪∩×<>≤≥≠≡≈∼≅∤→↦⇒⇐⇔↔∧∨∘]$/;
/** Names that stay words. */
const WORDS = 'gcd lcm max min sup inf log ln exp sin cos tan det dim ker lim deg'.split(' ');
const NUMBERS: Record<string, string> = { N: 'ℕ', Z: 'ℤ', Q: 'ℚ', R: 'ℝ', C: 'ℂ' };
/** Commands about how the page looks, and nothing else. */
const LOOKS = new Set(
	(
		'quad qquad displaystyle textstyle noindent medskip bigskip smallskip qedhere qed centering left right big Big ' +
		'bigg Bigg bigl bigr Bigl Bigr limits middle newpage clearpage hfill par newline square blacksquare Box maketitle'
	).split(' ')
);
/** Commands that say how the text in their braces looks. */
const STYLES = new Set(
	(
		'emph textit textbf textsl textrm textsf text mathrm mathit mathsf mathbf operatorname mbox underline ' +
		'boldsymbol textsc'
	).split(' ')
);
/** Commands with an argument that nobody reads on the page. */
const UNSEEN = new Set('label vspace hspace index usepackage documentclass'.split(' '));

const THEOREMS = new Set(
	(
		'theorem lemma proposition corollary claim fact exercise problem question thm lem prop cor ex prob ' +
		'statement example'
	).split(' ')
);
const DEFINITIONS = new Set(['definition', 'defn', 'defi', 'dfn']);
/** Environments that are only a place for formulas. */
const FORMULAS = new Set(
	'align equation gather multline alignat math displaymath split aligned gathered center flushleft'.split(
		' '
	)
);
const LISTS = new Set(['itemize', 'enumerate', 'description']);

/** Whether text is LaTeX, and not Lean, where `$x` and `\` mean something else. */
export function isLatex(text: string): boolean {
	if (/\\begin\{\w+\*?\}|\\\(|\\\[/.test(text)) return true;
	// A program, or a file that Distill can read already
	if (/^\s*(import|open|theorem|def|macro|syntax|elab|notation|example|#\w+|distill)\b/m.test(text))
		return false;
	if (/^\s*[|`]/m.test(text)) return false;
	// `$…$`, but not "$5 and $6"
	return (
		/(?<![\\$])(\$\$?)(?=[^\s$])[^$]*[^\s$\\]\1(?![\d$])/.test(text) ||
		/\$[^$]*\\[A-Za-z]+[^$]*\$/.test(text)
	);
}

const isLetter = (c: string | undefined) => c !== undefined && /[\p{L}\p{N}]/u.test(c);

class Reader {
	readonly text: string;
	at = 0;
	constructor(text: string) {
		this.text = text;
	}

	get isDone() {
		return this.at >= this.text.length;
	}
	peek = () => this.text[this.at];
	skipSpace() {
		while (/\s/.test(this.peek() ?? '')) this.at++;
	}

	/** What is in the braces, or the one sign that LaTeX takes if there are none. */
	argument(): string | undefined {
		const start = this.at;
		this.skipSpace();
		if (this.peek() !== '{') {
			const [found] = /^\\[A-Za-z]+|^[^\s{}$]/.exec(this.text.slice(this.at)) ?? [];
			if (found === undefined) this.at = start;
			else this.at += found.length;
			return found;
		}
		let depth = 0;
		for (let i = this.at; i < this.text.length; i++) {
			if (this.text[i] === '\\') i++;
			else if (this.text[i] === '{') depth++;
			else if (this.text[i] === '}' && --depth === 0) {
				const inner = this.text.slice(this.at + 1, i);
				this.at = i + 1;
				return inner;
			}
		}
		this.at = start;
		return undefined;
	}
	/** What is in the square brackets, if there are some. */
	option(): string | undefined {
		const [whole, inner] =
			/^\s*\[((?:[^[\]{}]|\{[^{}]*\})*)\]/.exec(this.text.slice(this.at)) ?? [];
		if (whole === undefined) return undefined;
		this.at += whole.length;
		return inner;
	}
	command(): string {
		const [name] = /^\\(?:[A-Za-z]+\*?|[\s\S]?)/.exec(this.text.slice(this.at))!;
		this.at += name.length;
		return name.slice(1);
	}
}

/** One letter with its index, or one number, needs no parentheses. */
const isOne = (text: string) => /^(\d+|[\p{L}]['′]*(_(\w|\d+))?)$/u.test(text);
const grouped = (text: string) => (isOne(text) ? text : `(${text})`);

/** A formula or a piece of text without line structure. */
function inline(source: string): string {
	const reader = new Reader(source);
	let out = '';
	/** Put a word next to the text before it, with a space if letters would grow together. */
	const word = (text: string) => {
		out += (isLetter(out.at(-1)) ? ' ' : '') + text;
		if (isLetter(reader.peek())) out += ' ';
	};
	while (!reader.isDone) {
		const c = reader.peek();
		if (c === '^' || c === '_') {
			reader.at++;
			const start = reader.at;
			const raw = reader.argument();
			if (raw === undefined) {
				out += c;
				continue;
			}
			const inner = inline(raw).trim();
			const hadBraces = source.slice(start).trimStart().startsWith('{');
			if (c === '^' && /^('|′)+$/.test(inner)) out += inner;
			else if (c === '^' && /^[-−]1$/.test(inner)) out += '⁻¹';
			else if (/^[\p{L}\p{N}]$|^\d+$/u.test(inner)) {
				out += c + inner;
				// `a^{2}b` is not `a^2b`, which could be `a^(2b)`.
				if ((c === '^' || hadBraces) && isLetter(reader.peek())) out += ' * ';
			} else out += c === '^' ? `^(${inner})` : `_{${inner}}`;
		} else if (c === '\\') {
			const start = reader.at;
			const name = reader.command();
			const base = name.replace(/\*$/, '');
			if (name === '\\') {
				reader.option();
				out += ' ';
			} else if ('()[]'.includes(name) && name !== '') out += '';
			else if (/^[,;:! \n]$/.test(name)) out += ' ';
			else if (/^[{}%&#_$]$/.test(name)) out += name;
			else if (name === '|') out += '‖';
			else if (base === 'mathbb' || base === 'mathbf' || base === 'Bbb') {
				const inner = reader.argument() ?? '';
				out += NUMBERS[inner.trim()] ?? inline(inner);
			} else if (base === 'mathcal' || base === 'mathscr' || base === 'wp') {
				const inner = base === 'wp' ? 'P' : (reader.argument() ?? '');
				out += inner.trim() === 'P' ? '𝒫' : inline(inner);
			} else if (base === 'frac' || base === 'dfrac' || base === 'tfrac') {
				const [a, b] = [reader.argument(), reader.argument()].map((s) => inline(s ?? '').trim());
				const whole = `${grouped(a)}/${grouped(b)}`;
				const isAlone = !/[\p{L}\p{N})^}]$/u.test(out) && !/^\s*[\p{L}\p{N}({^\\]/u.test(rest());
				out += isAlone ? whole : `(${whole})`;
			} else if (base === 'sqrt' && !/^\s*\[/.test(rest()))
				out += `√${grouped(inline(reader.argument() ?? '').trim())}`;
			else if (base === 'pmod') out += ` (mod ${inline(reader.argument() ?? '').trim()})`;
			else if (base === 'bmod' || base === 'mod') word('mod');
			else if (base === 'not' && /^\s*\\in(?![A-Za-z])/.test(rest())) {
				reader.skipSpace();
				reader.command();
				out += '∉';
			} else if (base === 'not' && /^\s*=/.test(rest())) {
				reader.skipSpace();
				reader.at++;
				out += '≠';
			} else if (STYLES.has(base)) out += inline(reader.argument() ?? '');
			else if (UNSEEN.has(base)) {
				reader.option();
				reader.argument();
			} else if (LOOKS.has(base)) out += ' ';
			else if (Object.hasOwn(SIGNS, base)) {
				// The space after a command only ends its name.
				out += BETWEEN.test(SIGNS[base]) ? ` ${SIGNS[base]} ` : SIGNS[base];
			} else if (WORDS.includes(base)) word(base);
			else {
				// With its arguments as they are, so that nothing of it is lost
				while (/^[{[]/.test(rest()) && (reader.option() ?? reader.argument()) !== undefined);
				out += source.slice(start, reader.at);
			}
		} else if (c === '$') reader.at++;
		else if (c === '{') {
			// Braces that only keep something together
			const inner = reader.argument();
			if (inner === undefined) {
				out += c;
				reader.at++;
			} else out += inline(inner);
		} else if (c === '~' || c === '&') {
			out += ' ';
			reader.at++;
		} else {
			out += c;
			reader.at++;
		}
	}
	return out;

	function rest() {
		return source.slice(reader.at);
	}
}

/** Lines of text, one for each paragraph. */
function paragraphs(source: string): string[] {
	return source
		.split(/\n[ \t]*\n/)
		.map((part) =>
			inline(part)
				.replace(/``|''/g, '"')
				.replace(/[ \t\n]+/g, ' ')
				.replace(/ ([.,;:?!])(?=\s|$)/g, '$1')
				.replace(/([([]) | (?=[)\]])/g, '$1')
				.trim()
		)
		.filter((line) => line !== '');
}

/** The body of a statement or a proof: paragraphs, and lists with a line for each item. */
function body(source: string): string[] {
	const lines: string[] = [];
	let from = 0;
	const environment = /\\begin\{(\w+)\*?\}/g;
	for (let match = environment.exec(source); match; match = environment.exec(source)) {
		const [open, name] = match;
		const end = endOf(source, match.index + open.length, name);
		if (end === undefined) continue;
		const inner = source.slice(match.index + open.length, end.from);
		if (LISTS.has(name)) {
			lines.push(...paragraphs(source.slice(from, match.index)));
			const items = inner.replace(/^\s*\[[^\]]*\]/, '').split(/\\item(?![A-Za-z])/);
			for (const item of items.slice(1)) {
				const [, mark, text] = /^\s*(?:\[([^\]]*)\])?([\s\S]*)$/.exec(item)!;
				const [first = '', ...others] = body(text);
				lines.push(
					`${mark === undefined ? '-' : inline(mark)} ${first}`,
					...others.map((l) => `  ${l}`)
				);
			}
			from = environment.lastIndex = end.to;
		} else if (FORMULAS.has(name)) {
			// In its sentence, as on the page
			source = `${source.slice(0, match.index)} ${inner.replace(/^\s*\{\d*\}/, '')} ${source.slice(end.to)}`;
			environment.lastIndex = match.index;
		}
	}
	return [...lines, ...paragraphs(source.slice(from))];
}

/** Where the environment that began before `at` ends. */
function endOf(source: string, at: number, name: string) {
	const marks = new RegExp(`\\\\(begin|end)\\{${name}\\*?\\}`, 'g');
	marks.lastIndex = at;
	let depth = 1;
	for (let mark = marks.exec(source); mark; mark = marks.exec(source)) {
		depth += mark[1] === 'begin' ? 1 : -1;
		if (depth === 0) return { from: mark.index, to: marks.lastIndex };
	}
	return undefined;
}

const indented = (lines: string[]) => lines.map((line) => `  ${line}`);

/** A title as Distill has it: words, without the signs that could end it. */
const titleOf = (option: string) =>
	inline(option)
		.replace(/[^\p{L}\p{N}' -]/gu, ' ')
		.replace(/\s+/g, ' ')
		.trim();

/**
 * The text that LaTeX stands for. `isTaken` says which titles are in the document already, since a theorem without a name in
 * LaTeX needs one here.
 */
export function fromLatex(
	source: string,
	isTaken: (title: string) => boolean = () => false
): string {
	const text = source
		.replace(/\r\n?/g, '\n')
		.replace(/^[\s\S]*?\\begin\{document\}/, '')
		.replace(/\\end\{document\}[\s\S]*$/, '')
		// Nobody sees a comment on the page, and in Distill `%` is none.
		.replace(/(?<!\\)%.*\n?/g, '');
	const titles = new Set<string>();
	const newTitle = (given: string | undefined, kind: string) => {
		const wanted = given === undefined ? '' : titleOf(given);
		const base = wanted || `untitled ${kind}`;
		for (let i = 1; ; i++) {
			const title = i === 1 ? base : `${base} ${i}`;
			if (titles.has(title) || isTaken(title)) continue;
			titles.add(title);
			return title;
		}
	};
	const blocks: string[] = [];
	const plain = (part: string) => {
		const heading = /\\(?:sub)*(?:section|chapter|paragraph)\*?\s*\{([^{}]*)\}/g;
		const lines = body(part.replace(heading, (_, title) => `\n\n${title}\n\n`));
		if (lines.length > 0) blocks.push(lines.join('\n'));
	};
	const environment = /\\begin\{(\w+)\*?\}/g;
	let from = 0;
	let hasStatement = false;
	for (let match = environment.exec(text); match; match = environment.exec(text)) {
		const [open, name] = match;
		const isStatement = THEOREMS.has(name) || DEFINITIONS.has(name);
		if (!isStatement && name !== 'proof' && name !== 'solution') continue;
		const end = endOf(text, match.index + open.length, name);
		if (end === undefined) continue;
		const between = text.slice(from, match.index);
		if (body(between).length > 0) {
			plain(between);
			hasStatement = false;
		}
		const [, option, inner] = /^\s*(?:\[([^\]]*)\])?([\s\S]*)$/.exec(
			text.slice(match.index + open.length, end.from)
		)!;
		const lines = indented(body(inner));
		if (isStatement) {
			const kind = DEFINITIONS.has(name) ? 'definition' : 'theorem';
			const keyword = kind === 'definition' ? 'distill def' : 'distill theorem';
			blocks.push([`${keyword} ${newTitle(option, kind)}`, ...lines].join('\n'));
			hasStatement = kind === 'theorem';
		} else if (hasStatement) {
			blocks.push(`${blocks.pop()}\nproof\n${lines.join('\n')}`);
			hasStatement = false;
		} else blocks.push(['proof', ...lines].join('\n'));
		from = environment.lastIndex = end.to;
	}
	plain(text.slice(from));
	return blocks.join('\n\n');
}

/** Text that is pasted or dropped after `before`, the start of its line. */
export function pastedText(
	text: string,
	before: string,
	isTaken?: (title: string) => boolean
): string {
	if (!isLatex(text)) return text;
	const [indent] = /^\s*/.exec(before)!;
	return fromLatex(text, isTaken).replace(/\n(?=.)/g, `\n${indent}`);
}
