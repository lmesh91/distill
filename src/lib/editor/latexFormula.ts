/**
 * A formula in LaTeX, as Distill reads it.
 *
 * It is first taken apart into pieces: only then is it known what stands next to a fraction, a root or an index, and so where
 * parentheses belong that the page does without. A command that is not known here stays as it is, so the author sees it, and
 * Distill says that it cannot read it. That is better than a guess: `\mathbf{x}` is not `x`.
 *
 * Lean only checks what comes out of here, so nothing may get lost on the way. Two rules see to that, and `latex.test.ts` tries them with
 * every command that is known here:
 *
 * - Only what nobody sees on the page goes away (`LOOKS`, `UNSEEN`).
 * - What looks different on the page stays different, also if it is pasted at another time: every sign has one command, and `\phi` is ϕ while `\varphi`
 *   is φ. Commands that mean the same, such as `\le` and `\leq`, are in `SAME`. Two signs have a second way to write them, since Distill has one product
 *   (`\cdot` and `*`) and one power set (`\mathcal{P}` and `\wp`). If a text uses both ways, one of them stays a command (`keptApart`).
 */

/** Signs that Distill has a key for are written with it: `2 * k`, `A \ B`, `a | b`. */
export const SIGNS: Record<string, string> = {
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
	epsilon: 'ϵ',
	zeta: 'ζ',
	eta: 'η',
	theta: 'θ',
	vartheta: 'ϑ',
	iota: 'ι',
	kappa: 'κ',
	lambda: 'λ',
	mu: 'μ',
	nu: 'ν',
	xi: 'ξ',
	pi: 'π',
	rho: 'ρ',
	varrho: 'ϱ',
	sigma: 'σ',
	varsigma: 'ς',
	tau: 'τ',
	upsilon: 'υ',
	phi: 'ϕ',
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
const WORDS = new Set(
	'gcd lcm max min sup inf log ln exp sin cos tan det dim ker lim deg'.split(' ')
);
/** Words in a formula */
const TEXTS = new Set('text textit textrm textbf mbox'.split(' '));
/** Environments that are only a place for formulas. */
export const FORMULAS = new Set(
	'align equation gather multline alignat math displaymath split aligned gathered'.split(' ')
);
const NUMBERS: Record<string, string> = { N: 'ℕ', Z: 'ℤ', Q: 'ℚ', R: 'ℝ', C: 'ℂ' };
/** Commands about how the page looks, and nothing else. */
export const LOOKS = new Set(
	(
		'quad qquad displaystyle textstyle noindent medskip bigskip smallskip qedhere qed centering left right big Big ' +
		'bigg Bigg bigl bigr Bigl Bigr limits nolimits middle newpage clearpage hfill par newline maketitle'
	).split(' ')
);
/** Commands with an argument that nobody reads on the page. */
export const UNSEEN = new Set('label vspace hspace index usepackage documentclass'.split(' '));

/** Commands with the same meaning. They look alike, or the longer one of two arrows is only there for more space. */
export const SAME = [
	'emptyset varnothing',
	'setminus smallsetminus backslash',
	'lt <',
	'gt >',
	'le leq leqslant',
	'ge geq geqslant',
	'ne neq',
	'mid vert lvert rvert |',
	'to rightarrow longrightarrow',
	'mapsto longmapsto',
	'Rightarrow implies Longrightarrow',
	'Leftarrow impliedby',
	'Leftrightarrow Longleftrightarrow iff',
	'neg lnot',
	'wedge land',
	'vee lor',
	'colon :',
	'dots ldots cdots',
	"prime '"
].map((names) => names.split(' '));

/** Of two that would be the same here, the one that is read. The others stay commands. `*` is the sign that Distill has for a product. */
const USUAL = '* cdot mathcal'.split(' ');

/** What a text says about its commands, and what is found out about it on the way */
export class Reading {
	/** These stay commands. */
	readonly kept: ReadonlySet<string>;
	/** For each sign that comes out, how it was written */
	private readonly written = new Map<string, Set<string>>();
	constructor(kept: ReadonlySet<string> = new Set()) {
		this.kept = kept;
	}
	note(sign: string, command: string) {
		// `*` itself cannot stay a command, so in a text that has it, others have to.
		const name = SAME.find((names) => names.includes(command))?.[0] ?? command;
		this.written.set(sign, (this.written.get(sign) ?? new Set()).add(name));
	}
	/** The commands that have to stay, so that no two signs become one: `\\cdot` in a text that has `*`, too */
	keptApart(): Set<string> {
		const kept = new Set<string>();
		for (const names of this.written.values()) {
			if (names.size < 2) continue;
			const order = (name: string) => (USUAL.includes(name) ? USUAL.indexOf(name) : USUAL.length);
			const [, ...others] = [...names].sort((a, b) => order(a) - order(b));
			for (const name of others)
				for (const same of SAME.find((all) => all.includes(name)) ?? [name]) kept.add(same);
		}
		return kept;
	}
}

/** One sign or letter that is complete by itself: `\varepsilon`, `\mathbb{R}` */
const ONE_SIGN =
	/^(?:\\([A-Za-z]+)|\\(?:math(?:bb|bf|cal|scr|rm)|Bbb|operatorname)(?:\s*\{\s*[A-Za-z]{1,20}\s*\}|\s+[A-Za-z]))$/;

/** `text` without what is nothing around a sign: braces, `\ensuremath` and `\xspace` */
function plain(text: string): string {
	const inner = text.replace(/\\xspace\s*$/, '').trim();
	const wrapped = /^(?:\\ensuremath\s*)?\{([^{}]*(?:\{[^{}]*\})?[^{}]*)\}$/.exec(inner)?.[1];
	return wrapped === undefined ? inner : plain(wrapped);
}

/**
 * `source` with the names that it gives to single signs replaced by these: `\newcommand{\R}{\mathbb{R}}`, and `\renewcommand{\epsilon}{\varepsilon}`. Every other
 * command that it defines is in `own`, and stays as it is wherever it is used. This is no reader of macros on purpose: what a macro does to
 * the text around it is for LaTeX to say, and a wrong guess would change a theorem.
 */
export function withNames(source: string): { text: string; own: Set<string> } {
	const signs = new Map<string, string>();
	const named = (text: string) =>
		text.replace(/\\(?:([A-Za-z]+)|[^A-Za-z])/g, (written, name?: string) =>
			name !== undefined && signs.has(name) ? `{${signs.get(name)}}` : written
		);
	const define =
		/\\(?:((?:re|provide)?newcommand|providecommand|DeclareRobustCommand|DeclareMathOperator|g?def)\*?\s*(?:\{\s*\\([A-Za-z]+)\s*\}|\\([A-Za-z]+))|let\s*\\([A-Za-z]+)\s*=?\s*(\\[A-Za-z]+))/g;
	const nameIn = ([, , braced, bare, copy]: RegExpMatchArray) => braced ?? bare ?? copy;
	/** How often each name is defined, by whatever looks as if it defines one, `\edef` and `\RenewDocumentCommand`, too */
	const defined = new Map<string, number>();
	const defines = /\\[A-Za-z@]*(?:def|let|[cC]ommand|[oO]perator)\*?\s*(?:\{\s*)?\\([A-Za-z]+)/g;
	for (const [, name] of source.matchAll(defines)) defined.set(name, (defined.get(name) ?? 0) + 1);
	// What is not applied below stays, however it is defined.
	const own = new Set(defined.keys());
	// What is defined in a group, an environment or a formula is over with it, and after `\iffalse` it may not be defined at all. A document is none.
	const groups =
		/\\(?:begin|end)\s*\{(?!document)[^{}]*\}|\\(?:begin|end|b|e)group\b|\\if(?!f\b)[A-Za-z]*|\\fi\b|\\[\s\S]|[{}]|\$\$?/g;
	let depth = 0;
	let isInFormula = false;
	const passGroupsTo = (at: number) => {
		for (let sign = groups.exec(source); sign; sign = groups.exec(source)) {
			if (sign.index >= at) {
				groups.lastIndex = sign.index;
				return;
			}
			const [whole] = sign;
			if (/^\{|^\\(b.|if)/.test(whole)) depth++;
			else if (/^\}|^\\(e|fi)/.test(whole) && whole !== '\\e') depth--;
			else if (whole.startsWith('$')) isInFormula = !isInFormula;
			else if (whole === '\\(' || whole === '\\[') isInFormula = true;
			else if (whole === '\\)' || whole === '\\]') isInFormula = false;
		}
		groups.lastIndex = source.length;
	};
	let text = '';
	let from = 0;
	for (let found = define.exec(source); found; found = define.exec(source)) {
		const [whole, kind, , , , original] = found;
		const name = nameIn(found);
		const reader = new Reader(source, new Reading());
		reader.at = found.index + whole.length;
		let meaning: string = original ?? '';
		if (original === undefined) {
			const start = reader.at;
			reader.skipSpace();
			if (reader.peek() === '{') meaning = plain(reader.argument() ?? '');
			else reader.at = start;
		}
		if (kind === 'DeclareMathOperator') meaning = `\\operatorname{${meaning}}`;
		passGroupsTo(found.index);
		const [isOne, command] = ONE_SIGN.exec(meaning) ?? [];
		const isKnown =
			command === undefined ||
			command === name ||
			signs.has(command) ||
			(Object.hasOwn(SIGNS, command) && !own.has(command));
		// A command that the text defines anywhere can be another sign here than where the name is used, and `\phi` kept as `\oldphi` has to look different
		// from the new `\phi`.
		const isSettled = command === undefined || command === name || !defined.has(command);
		// This says nothing if the name has a meaning already, and only LaTeX knows which names have one.
		const isNew = kind !== 'providecommand';
		const isOnlyOne = defined.get(name) === 1 && depth === 0 && !isInFormula;
		text += named(source.slice(from, found.index));
		if (isOne && isKnown && isSettled && isNew && isOnlyOne) {
			signs.set(name, (command !== undefined && signs.get(command)) || meaning);
			own.delete(name);
		} else {
			// The definition stays, too, so that the author sees what is missing.
			text += source.slice(found.index, reader.at);
		}
		from = define.lastIndex = reader.at;
	}
	return { text: text + named(source.slice(from)), own };
}

/** Where the environment that began before `at` ends. */
export function endOf(source: string, at: number, name: string) {
	const marks = new RegExp(`\\\\(begin|end)\\{${name}\\*?\\}`, 'g');
	marks.lastIndex = at;
	let depth = 1;
	for (let mark = marks.exec(source); mark; mark = marks.exec(source)) {
		depth += mark[1] === 'begin' ? 1 : -1;
		if (depth === 0) return { from: mark.index, to: marks.lastIndex };
	}
	return undefined;
}

/** The inner text and the end of the environment that begins at `at`, if it is one of `names`. */
export function environmentAt(source: string, at: number, names?: Set<string>) {
	const [begin, name] = /^\\begin\{(\w+)\*?\}/.exec(source.slice(at)) ?? [];
	if (begin === undefined || (names && !names.has(name))) return undefined;
	// Only `alignat` says how many columns it has. After anything else, `{2}` is a 2.
	const columns = /^alignat$|^alignedat$/.test(name)
		? /^\s*\{\d+\}/.exec(source.slice(at + begin.length))?.[0]
		: undefined;
	const open = begin + (columns ?? '');
	const end = endOf(source, at + open.length, name);
	return end && { inner: source.slice(at + open.length, end.from), to: end.to };
}

/** How many arguments a command has that can be an argument itself: `x^\frac{1}{2}` */
const ARGUMENTS: Record<string, number> = {
	frac: 2,
	dfrac: 2,
	tfrac: 2,
	sqrt: 1,
	mathbb: 1,
	mathcal: 1,
	text: 1
};

export class Reader {
	readonly text: string;
	readonly reading: Reading;
	at = 0;
	constructor(text: string, reading: Reading) {
		this.text = text;
		this.reading = reading;
	}

	get isDone() {
		return this.at >= this.text.length;
	}
	peek = () => this.text[this.at];
	skipSpace() {
		while (/\s/.test(this.peek() ?? '')) this.at++;
	}

	/** What is in the braces, or the one thing that LaTeX takes if there are none. */
	argument(): string | undefined {
		const start = this.at;
		this.skipSpace();
		const from = this.at;
		if (this.peek() === '\\') {
			const name = this.command();
			for (let i = 0; i < (ARGUMENTS[name] ?? 0); i++) this.argument();
			return this.text.slice(from, this.at);
		}
		if (!this.isDone && !/[{}$]/.test(this.peek())) {
			this.at += String.fromCodePoint(this.text.codePointAt(from)!).length;
			return this.text.slice(from, this.at);
		}
		let depth = 0;
		for (let i = this.at; i < this.text.length && this.peek() === '{'; i++) {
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
	/** Go past the arguments that are there, and return where they end. */
	skipArguments(): number {
		while (
			/^[{[]/.test(this.text.slice(this.at)) &&
			(this.option() ?? this.argument()) !== undefined
		);
		return this.at;
	}
	/** What is in the square brackets, if there are some. */
	option(): string | undefined {
		const [whole, inner] =
			/^\s*\[((?:[^[\]{}]|\{[^{}]*\})*)\]/.exec(this.text.slice(this.at)) ?? [];
		if (whole === undefined) return undefined;
		this.at += whole.length;
		return inner;
	}
	/** The name of a command. A star after it is only a part of it where LaTeX says so: `\alpha*2` is a product. */
	command(): string {
		const [name] =
			/^\\(?:(?:[A-Za-z]*(?:section|chapter|paragraph|operatorname|[hv]space)|\\)\*|[A-Za-z]+|[\s\S]?)/.exec(
				this.text.slice(this.at)
			)!;
		this.at += name.length;
		return name.slice(1);
	}
}

/** A piece of a formula */
interface Piece {
	text: string;
	/**
	 * What it is to its neighbors. A `factor` can have another one next to it, which is a product or an application. A `name`, such as
	 * `log` or `∑`, is about what comes after it. `tight` signs bind more than a fraction does, or as much.
	 */
	kind: 'factor' | 'name' | 'relation' | 'sum' | 'tight' | 'open' | 'close' | 'space' | 'unknown';
	/** `a/b` or `√a`, which can need parentheses */
	made?: 'fraction' | 'root';
	/** It ends with an index or an exponent without parentheses. */
	end?: '_' | '^';
}

/** One letter with its index, or one number, needs no parentheses. */
const isOne = (text: string) => /^(\d+|[\p{L}]['′]*(_(\w|\d+))?)$/u.test(text);
const grouped = (text: string) => (isOne(text) ? text : `(${text})`);
const startsWithLetter = (text: string | undefined) => /^[\p{L}\p{N}]/u.test(text ?? '');
const endsWithLetter = (text: string | undefined) => /[\p{L}\p{N}]$/u.test(text ?? '');

function kindOf(c: string): Piece['kind'] {
	if (/[\p{L}\p{N}∅∞]/u.test(c)) return 'factor';
	if (/\s/.test(c)) return 'space';
	if ('([{⟨⌊⌈'.includes(c)) return 'open';
	if (')]}⟩⌋⌉'.includes(c)) return 'close';
	if ('+-−±'.includes(c)) return 'sum';
	if ('∑∏⋃⋂'.includes(c)) return 'name';
	if ('∪∩×∘'.includes(c)) return 'tight';
	return '=,;:.|'.includes(c) || BETWEEN.test(c) ? 'relation' : 'tight';
}

/** A capital letter in the style of `\mathcal`. Some of these are older than the others and have another place. */
function scriptLetter(letter: string): string | undefined {
	const older: Record<string, string> = {
		B: 'ℬ',
		E: 'ℰ',
		F: 'ℱ',
		H: 'ℋ',
		I: 'ℐ',
		L: 'ℒ',
		M: 'ℳ',
		R: 'ℛ'
	};
	if (!/^[A-Z]$/.test(letter)) return undefined;
	return older[letter] ?? String.fromCodePoint(0x1d49c + letter.charCodeAt(0) - 65);
}

/** What a command stands for, or nothing if it is not known. Then the reader can be anywhere after it. */
function pieceOf(command: string, reader: Reader): Piece | undefined {
	const next = /^\s*(\\in(?![A-Za-z])|=|\[)?/.exec(reader.text.slice(reader.at))![1];
	/** The formula in the argument */
	const part = () => {
		const inner = reader.argument();
		return inner === undefined ? undefined : formula(inner, reader.reading).trim();
	};
	if (reader.reading.kept.has(command)) return undefined;
	if (Object.hasOwn(SIGNS, command)) {
		const sign = SIGNS[command];
		reader.reading.note(sign.trim(), command);
		// The space after a command only ends its name.
		return { text: BETWEEN.test(sign) ? ` ${sign} ` : sign, kind: kindOf(sign.trim()[0]) };
	}
	if (WORDS.has(command)) return { text: command, kind: 'name' };
	switch (command) {
		case '|':
			return { text: '‖', kind: 'relation' };
		case 'mod':
		case 'bmod':
			return { text: ' mod ', kind: 'tight' };
		case 'wp':
			reader.reading.note('𝒫', command);
			return { text: '𝒫', kind: 'factor' };
		case 'not':
			if (next === undefined || next === '[') return undefined;
			reader.argument();
			return { text: next === '=' ? '≠' : ' ∉ ', kind: 'relation' };
		case 'frac':
		case 'dfrac':
		case 'tfrac': {
			const [above, below] = [part(), part()];
			if (above === undefined || below === undefined) return undefined;
			return { text: `${grouped(above)}/${grouped(below)}`, kind: 'factor', made: 'fraction' };
		}
		case 'sqrt': {
			const inner = next === '[' ? undefined : part();
			return inner === undefined
				? undefined
				: { text: `√${grouped(inner)}`, kind: 'factor', made: 'root' };
		}
		case 'pmod': {
			const inner = part();
			return inner === undefined ? undefined : { text: ` (mod ${inner})`, kind: 'close' };
		}
		case 'mathrm':
		case 'operatorname': {
			const inner = reader.argument()?.trim() ?? '';
			if (!/^[A-Za-z]+$/.test(inner)) return undefined;
			// "R" in upright letters is another one than R.
			return inner.length > 1 ? { text: inner, kind: 'name' } : undefined;
		}
		case 'mathcal':
		case 'mathbb':
		case 'Bbb': {
			// A letter in another style is another letter, so the bold R of an old book stays a command, although it often stands for ℝ.
			const inner = reader.argument()?.trim() ?? '';
			const letter = command === 'mathcal' ? scriptLetter(inner) : NUMBERS[inner];
			if (letter !== undefined) reader.reading.note(letter, command === 'Bbb' ? 'mathbb' : command);
			return letter === undefined ? undefined : { text: letter, kind: 'factor' };
		}
	}
	return undefined;
}

/**
 * Whether the argument of `\\text` and the like has words in it. A letter is none: "R" in upright letters is another one than R. And in bold or italic,
 * only words are: `\\textbf{0}` is another thing than 0.
 */
const areWords = (command: string, rest: string) =>
	/^text(bf|it)$/.test(command)
		? /^\s*\{[\p{L}\s.,;:'()-]*\p{Ll}{2}[\p{L}\s.,;:'()-]*\}/u.test(rest)
		: !/^\s*\{\p{L}\}/u.test(rest);

function piecesOf(source: string, reading: Reading): Piece[] {
	const reader = new Reader(source, reading);
	const pieces: Piece[] = [];
	const push = (text: string, kind: Piece['kind']) => pieces.push({ text, kind });
	/** What an exponent, an index or a prime belongs to */
	const base = () => {
		while (pieces.at(-1)?.kind === 'space') pieces.pop();
		if (pieces.length === 0) push('', 'unknown');
		const piece = pieces.at(-1)!;
		if (piece.made) piece.text = `(${piece.text})`;
		piece.made = undefined;
		return piece;
	};
	while (!reader.isDone) {
		const start = reader.at;
		const rest = source.slice(start);
		const c = String.fromCodePoint(source.codePointAt(start)!);
		const environment = environmentAt(source, start);
		if (environment) {
			if (environmentAt(source, start, FORMULAS))
				pieces.push(...piecesOf(environment.inner, reading));
			else push(source.slice(start, environment.to), 'unknown');
			reader.at = environment.to;
		} else if (c === '^' || c === '_') {
			reader.at++;
			const raw = reader.argument();
			if (raw === undefined) {
				push(c, 'unknown');
				continue;
			}
			const inner = formula(raw, reading).trim();
			const piece = base();
			const isPlain = /^[\p{L}\p{N}]$|^\d+$/u.test(inner);
			piece.end = isPlain ? c : undefined;
			if (c === '^' && /^['′]+$/.test(inner)) piece.text += inner;
			else if (c === '^' && /^[-−]1$/.test(inner)) piece.text += '⁻¹';
			else if (isPlain) piece.text += c + inner;
			else piece.text += c === '^' ? `^(${inner})` : `_{${inner}}`;
		} else if (c === "'") {
			reader.at++;
			base().text += c;
		} else if (c === '{') {
			// Braces that only keep something together
			const inner = reader.argument();
			if (inner === undefined) reader.at++;
			if (inner === undefined) push(c, 'unknown');
			else pieces.push(...piecesOf(inner, reading));
		} else if (c === '~' || c === '&') {
			reader.at++;
			push(' ', 'space');
		} else if (c !== '\\') {
			const [text] = /^\d+/.exec(rest) ?? [c];
			reader.at += text.length;
			push(text, kindOf(c));
		} else {
			const name = reader.command();
			const command = name.replace(/\*$/, '');
			if (reading.kept.has(command)) push(source.slice(start, reader.skipArguments()), 'unknown');
			else if (command === '\\') {
				const [space] = /^\s*\[-?[\d.]+\s*(ex|em|pt|cm|mm|in)\]/.exec(source.slice(reader.at)) ?? [
					''
				];
				reader.at += space.length;
				push('\\\\', 'space');
			} else if (/^[,;:! \n]$/.test(name) || LOOKS.has(command)) {
				// `\left.` is a bracket that nobody sees.
				const [dot] = (/^(left|right)$/.test(name) && /^\s*\./.exec(source.slice(reader.at))) || [
					''
				];
				reader.at += dot.length;
				push(' ', 'space');
			} else if (/^[{}%&#_$]$/.test(name)) push(name, kindOf(name));
			else if (TEXTS.has(command) && areWords(command, source.slice(reader.at))) {
				const inner = reader.argument();
				push(inner?.replace(/[$~]/g, ' ') ?? rest.slice(0, name.length + 1), 'name');
			} else if (command === 'ensuremath' && /^\s*\{/.test(source.slice(reader.at))) {
				pieces.push(...piecesOf(reader.argument() ?? '', reading));
			} else if (UNSEEN.has(command)) {
				reader.option();
				reader.argument();
			} else {
				const after = reader.at;
				const piece = pieceOf(command, reader);
				if (piece) pieces.push(piece);
				else {
					reader.at = after;
					if (/^\*\s*[{[]/.test(source.slice(after))) reader.at++;
					push(source.slice(start, reader.skipArguments()), 'unknown');
				}
			}
		}
	}
	return pieces;
}

/** A formula in LaTeX, with parentheses and spaces where the page can do without.  */
export function formula(source: string, reading: Reading): string {
	const pieces = piecesOf(source, reading);
	const neighbor = (i: number, step: 1 | -1) => {
		do i += step;
		while (pieces[i]?.text === ' ');
		return i;
	};
	const isAny = (i: number, ...kinds: Piece['kind'][]) =>
		pieces[i] !== undefined && kinds.includes(pieces[i].kind);
	// A star between two things. In `x^*` and "By (*)", it is another one.
	pieces.forEach(({ text }, i) => {
		const isSide = (piece?: Piece) =>
			piece !== undefined && /^(factor|open|close|name|unknown)$/.test(piece.kind);
		if (
			text === '*' &&
			isSide(pieces[neighbor(i, -1)]) &&
			isSide(pieces[neighbor(i, 1)]) &&
			!isAny(neighbor(i, -1), 'open')
		)
			reading.note('*', '*');
	});
	/** Whether `a/b` is all there is on both sides of it. "x - 1/2" is as on the page, but in "-1/2", the sign belongs to the 1. */
	const isAlone = (before: number, after: number) => {
		const isSum = isAny(before, 'sum') && isAny(neighbor(before, -1), 'factor', 'close');
		return (
			(pieces[before] === undefined ||
				isSum ||
				(isAny(before, 'relation', 'open', 'space') && pieces[before].text !== '|')) &&
			(pieces[after] === undefined || isAny(after, 'relation', 'sum', 'close', 'space'))
		);
	};
	return pieces
		.map(({ text, kind, made, end }, i) => {
			const [before, after] = [neighbor(i, -1), neighbor(i, 1)];
			if (kind === 'space') {
				if (text === ' ' || !pieces[before] || !pieces[after]) return ' ';
				// A new line goes on with a relation, or the one before it ended with a comma. Else these are two formulas.
				return /[,.;]\s*$/.test(pieces[before].text) || isAny(after, 'relation', 'sum')
					? ' '
					: ` ${text} `;
			}
			if (made === 'fraction' && !isAlone(before, after)) return `(${text})`;
			if (made === 'root' && isAny(after, 'factor', 'name', 'open', 'tight', 'unknown'))
				return `(${text})`;
			// `a^{2}b` is not `a^2b`, which could be `a^(2b)`. `a_{12}b` is `a_12b`, but `a_1 2` is no `a_12`. With a space, it is up to the author.
			// A capital letter after a space can be a relation: `x^2 R y^2`.
			const isNext =
				kind === 'factor' && isAny(after, 'factor') && startsWithLetter(pieces[after].text);
			const next = isNext ? pieces[after].text : '';
			if (end === '^' && isNext && (after === i + 1 || !/^[A-Z]/.test(next))) return `${text} * `;
			if (end === '_' && after === i + 1 && /^\d/.test(next)) return `${text} * `;
			// Words do not grow together with what is next to them, and `∑_{i=1}^{n}i` neither.
			const isWord = isAny(i, 'name', 'unknown') || isAny(i + 1, 'name');
			return isWord && endsWithLetter(text) && startsWithLetter(pieces[i + 1]?.text)
				? `${text} `
				: text;
		})
		.join('');
}
