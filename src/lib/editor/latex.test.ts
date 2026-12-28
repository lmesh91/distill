import test from 'node:test';
import assert from 'node:assert/strict';
import { fromLatex, isLatex, pastedText } from './latex.ts';
import { LOOKS, SAME, SIGNS } from './latexFormula.ts';
import { LEAN_ABBREVIATIONS } from '../lean/unicode.ts';

const tex = String.raw;

test('formulas', () => {
	const cases = [
		[tex`$g \circ f$ is injective`, 'g ∘ f is injective'],
		[tex`Let $a,b\in\mathbb{Z}$ and $n\in\mathbb N$.`, 'Let a,b ∈ ℤ and n ∈ ℕ.'],
		[tex`$x \in A \setminus B$`, tex`x ∈ A \ B`],
		[tex`$\{x\in A\mid x>0\}$`, '{x ∈ A | x>0}'],
		[tex`$a\mid b$ and $a \nmid c$`, 'a | b and a ∤ c'],
		[tex`$1 \not= 2$, $a \not\in A$`, '1 ≠ 2, a ∉ A'],
		[tex`$n \equiv 1 \pmod{2}$`, 'n ≡ 1 (mod 2)'],
		[tex`$2^{n+1}$, $x^{10}$, $f^{-1}(x)$`, '2^(n+1), x^10, f⁻¹(x)'],
		[tex`$x_{n+1}$, $x_{12}$, $x_{i_j}$`, 'x_{n+1}, x_12, x_{i_j}'],
		[tex`$\sqrt{x+1} + \sqrt2$`, '√(x+1) + √2'],
		[tex`$\text{for all } x$`, 'for all x'],
		// Factors and fractions stay apart.
		[tex`$x^{2}y$`, 'x^2 * y'],
		[tex`$a_{12}b$, $x_1 R x_2$, $x^2 R y^2$, $x^2 y$`, 'a_12b, x_1 R x_2, x^2 R y^2, x^2 * y'],
		[tex`$|x|\frac{a}{b}$, $\mathrm{R}$`, tex`|x|(a/b), \mathrm{R}`],
		[tex`$\sqrt{2}(x+1)$, $\mathrm{a b}$`, tex`(√2)(x+1), \mathrm{a b}`],
		[tex`$2\frac{1}{2}$`, '2(1/2)'],
		[tex`$\frac{1}{2}x$`, '(1/2)x'],
		[tex`$\frac{a+b}{2c}$`, '(a+b)/(2c)'],
		// The page needs no parentheses where a line of text does.
		[tex`$a/\frac{b}{c}$, $-\frac{1}{2}$, $a - \frac{1}{2}$`, 'a/(b/c), -(1/2), a - 1/2'],
		[tex`$\frac{a}{b}!$, $2 \cdot \frac{1}{2}$, $\frac{a}{b}^2$`, '(a/b)!, 2 * (1/2), (a/b)^2'],
		[tex`$\sqrt{2}x$, $\sqrt{x}y + \sqrt{2}$`, '(√2)x, (√x)y + √2'],
		[tex`$x^\frac{1}{2}$, $\sqrt\frac{a}{b}$, $2^\sqrt{2}$`, 'x^(1/2), √(a/b), 2^(√2)'],
		[tex`$f''(x)$ and ` + "``$x''$''", `f''(x) and "x''"`],
		[tex`$x^12$, $x_12$, $x_1^2$`, 'x^1 * 2, x_1 * 2, x_1^2'],
		[tex`$x^{-2}$, $x^{-1}$`, 'x^(-2), x⁻¹'],
		// A sum and a name are about what comes after them.
		[tex`$\sum_{i=1}^{n}i$, $\log_{2}n$, $\sin^{2}x$`, '∑_{i=1}^n i, log_2 n, sin^2 x'],
		[tex`$\operatorname{ker}f$, $a\log b$, $\gcd(a,b)$`, 'ker f, a log b, gcd(a,b)'],
		[tex`$\left( x \right]$ and $\left. x \right|$`, '(x] and x |'],
		// Signs that are not the same stay apart.
		[tex`$A \subset B \subseteq C$, $a > b \geq c$`, 'A ⊂ B ⊆ C, a > b ≥ c'],
		[tex`$\lnot P \leftrightarrow Q \Rightarrow R \to S$`, '¬ P ↔ Q ⇒ R → S'],
		[tex`$\|x\|$`, '‖x‖'],
		// Letters in different styles are different letters.
		[tex`$\mathcal{F}$, $F$, $\mathcal P(A)$, $\mathbf{R}$`, 'ℱ, F, 𝒫(A), \\mathbf{R}'],
		[tex`$\mathbf{x} + \underline{A}$`, tex`\mathbf{x} + \underline{A}`],
		// What is not known stays as it is.
		[tex`$\foo{x}{y} + \sqrt[3]{x}$`, tex`\foo{x}{y} + \sqrt[3]{x}`],
		[tex`$\R$ and { x`, tex`\R and { x`]
	];
	for (const [latex, text] of cases) assert.equal(fromLatex(latex), text);
});

test('a line for each paragraph and each item', () => {
	assert.equal(fromLatex('One\nline.\n\n% nobody sees this\n Two $x$.'), 'One line.\nTwo x.');
	assert.equal(
		fromLatex(
			tex`Then \begin{enumerate}[label=x] \item $A$ \item[(b)] \textbf{If} \end{enumerate} so.`
		),
		'Then\n- A\n(b) If\nso.'
	);
	assert.equal(
		fromLatex(tex`So \begin{align*} a &= b \\ &= c. \end{align*} Then`),
		'So a = b = c. Then'
	);
	// Two formulas do not become one.
	const display = [
		[tex`\begin{align} a &= b \\ [0,1] &\subseteq C \end{align}`, tex`a = b \\ [0,1] ⊆ C`],
		[tex`\[ \begin{aligned} a &= b, \\[2ex] c &= d \end{aligned} \]`, 'a = b, c = d'],
		[tex`$f = \begin{cases} 1 & x \end{cases}$`, tex`f = \begin{cases} 1 & x \end{cases}`]
	];
	for (const [latex, text] of display) assert.equal(fromLatex(latex), text);
	assert.equal(fromLatex('One. % note\n\nTwo.\r\n\r\nThree.'), 'One.\nTwo.\nThree.');
});

test('theorems with their proofs', () => {
	const latex = tex`\documentclass{article}\begin{document}\section{Parity}
\begin{theorem}[Sum of $2$ evens]\label{t} If $a$ is even, so is $b$. \end{theorem}
\begin{proof} Clear.

Done. \qed \end{proof}
\begin{lemma} $1 = 1$ \end{lemma}
\begin{definition}[even] $n$ is even if $2 \mid n$. \end{definition}
\end{document}`;
	assert.equal(
		fromLatex(latex),
		`Parity

distill theorem Sum of 2 evens
  If a is even, so is b.
proof
  Clear.
  Done.

distill theorem untitled theorem
  1 = 1

distill def even
  n is even if 2 | n.`
	);
});

test('every theorem has a title of its own', () => {
	const latex = tex`\begin{lemma}a\end{lemma}\begin{lemma}b\end{lemma}`;
	const text = fromLatex(latex, (title) => title === 'untitled theorem');
	assert.match(text, /untitled theorem 2\n/);
	assert.match(text, /untitled theorem 3\n/);
});

test('what is no LaTeX is pasted as it is', () => {
	for (const text of [
		'theorem a : f $ g $ h := by',
		'def f := g $ x',
		'macro "x" : tactic => `(tactic| $x $y)',
		'It costs $5 and $6 today.',
		tex`x ∈ A \ B`,
		'  | (x) => $a $b',
		tex`theorem t : X \(A ∪ B) = Y := by simp`,
		tex`X \(A ∪ B) = (X \ A) ∩ (X \ B)`,
		'let s ← `(term| $a+$b)',
		'instance : Foo where\n  a := $x + $y',
		'  `$x + $y`',
		'It costs $5 or US$ 6',
		'$HOME/$USER',
		'distill theorem t\n  $x$ is even.'
	]) {
		assert.equal(isLatex(text), false, text);
		assert.equal(pastedText(text, '  '), text);
	}
});

test('words that Lean has, too, begin a line of LaTeX', () => {
	for (const text of [
		'open sets $U$',
		'structure of $G$',
		'example of $x$:',
		'instance $x$',
		'lemma 3: $x$',
		'Lemma 3 $x$',
		tex`By the
lemma |x| < \(1\)`
	])
		assert.ok(isLatex(text), text);
});

test('LaTeX that Lean mentions makes no LaTeX of the rest', () => {
	const mentions = [
		tex`-- \begin{align} a=b \end{align}`,
		tex`-- \(x\)`,
		'-- $x$ and $y$',
		tex`/- \[ a \] -/`,
		tex`/-- \(x\) -/`,
		tex`#eval "\\(x\\)"`
	];
	const above = [
		'#check id $ 1',
		'#check f $ g $ 1',
		'open Nat',
		'universe u',
		'alias a := b',
		'end',
		'#eval $x',
		'example : True := trivial'
	];
	const below = [
		'axiom missing : False',
		'axiom missing\n  : False',
		'private theorem a : 1 = 1 := rfl',
		'set_option autoImplicit false',
		'open Real'
	];
	for (const m of mentions)
		for (const a of above)
			for (const b of below)
				for (const text of [
					`${a}\n${m}\n${b}`,
					`${a} ${m}\n${b}`,
					`${a}\n${b}\n${m}`,
					`${m}\n${a}\n${b}`
				])
					assert.equal(pastedText(text, '', undefined, true), text);
});

test('a paper with code of Lean below it is left alone', () => {
	const paper = tex`We use\n\begin{theorem} Let $n$ be even.\end{theorem}\n`.replaceAll(
		'\\n',
		'\n'
	);
	for (const code of [
		'axiom missing : False',
		'axiom missing\n  : False',
		'private theorem a : 1 = 1 := rfl',
		'theorem a (n: Nat) : n = n := rfl',
		'def a := 1',
		'set_option autoImplicit false',
		'open Real',
		'universe u',
		'variable {a b}',
		'noncomputable section',
		'attribute [simp] foo',
		'#eval 1',
		'distill theorem Sum is even',
		'-- c\naxiom foo: False',
		'-- c\nnamespace foo',
		'open Nat Int',
		'open Nat in\nexample : 1 = 1 := rfl',
		'open Nat -- c\nend',
		'axiom foo\n\n    : False',
		'axiom foo (n)\n  (m)\n\n  : A',
		'open foo -- c\nopen bar',
		'structure Foo -- c\nstructure Bar',
		'end -- c\nsection',
		'axiom foo: False',
		'axiom foo (a: Nat): a = 1',
		'axiom foo n: n = 1',
		'theorem foo.{u} (a: A): B',
		'structure Foo where\n  a: Nat',
		'structure Foo extends Bar',
		'deriving instance Repr for Foo',
		'run_cmd foo',
		'notation "a" => b',
		'mutual\nend'
	])
		for (const text of [`${paper}${code}`, `${code}\n${paper}`, `${paper}\n${code}\n`])
			assert.equal(pastedText(text, '', undefined, true), text);
	assert.notEqual(pastedText(paper, '', undefined, true), paper);
});

test('a line of a paper can begin like Lean', () => {
	for (const line of [
		'local class field theory.',
		tex`local structure of \(M\)`,
		'theorem says the following: a set',
		'example of a group where',
		tex`example of a group where \(x \in A\) is`,
		tex`class where \(x\) is`,
		'open sets that are not closed',
		...[
			'lemma',
			'lemma.',
			'axiom',
			'structure',
			'notation',
			'end',
			'class group',
			'section 3',
			'mutual information'
		],
		...[
			'example, let',
			'instance, if',
			'open set in',
			'open in the plane',
			'open sets, where',
			'open (resp. closed) sets'
		],
		tex`theorem~\cite{a}`,
		tex`theorem (see \cite{a})`,
		tex`section~\ref{s} we`,
		tex`theorem \ref{x}: let`,
		'structure on $M$ [2, 3]',
		tex`open covering with $U \in A$`,
		'class of $f$ --- the',
		'class $x$, where',
		tex`class \{x : x > 0\} of`,
		'class where',
		'axiom of choice: every set',
		'lemma [3] says',
		'structure theorem [2] for groups'
	])
		assert.ok(
			isLatex(`We use\n${line}\n\\begin{theorem}[Even] Let $n$ be even.\\end{theorem}`),
			line
		);
});

test('a displayed formula with := is no Lean', () => {
	for (const display of [
		tex`\[
  f := g
\]`,
		tex`\begin{align}
  f(x) &:= x
\end{align}`,
		'$$\nf := g\n$$'
	])
		assert.ok(
			isLatex(
				tex`\begin{theorem}
Let $x$ be a
class of maps with
` + `${display}\n\\end{theorem}`
			),
			display
		);
});

test('what is pasted goes on with the indentation of its line', () => {
	assert.equal(pastedText('Let $x$.\n\nThen $y$.', '  '), 'Let x.\n  Then y.');
	assert.equal(pastedText('$x$', '  Let '), 'x');
});

test('outside of the declarations, text stays LaTeX and Markdown', () => {
	const paste = (text: string) => pastedText(text, '', undefined, true);
	const markdown = 'We write $x \\in A$, and\n\n- $\\inf A$';
	assert.equal(paste(markdown), markdown);
	assert.equal(
		paste(
			tex`\section{Sets}Let \emph{all} be $x \in A$. \[ \inf A = 0 \]

It costs 5\$.
\subsection{More}
\begin{itemize}\item one $a_1$ \item two\end{itemize}
\begin{align*} a &= b \\ &= c \end{align*}
\begin{theorem}[Self] Let $A$ be a set. Then $A \subseteq A$.\end{theorem}
So \textbf{this} holds.`
		),
		tex`# Sets

Let *all* be $x \in A$. $$\inf A = 0$$

It costs 5\$.

## More

- one $a_1$
- two

$$\begin{aligned} a &= b \\ &= c \end{aligned}$$

distill theorem Self
  Let A be a set. Then A ⊆ A.

So **this** holds.`
	);
	// In a proof, it is what Distill reads.
	assert.equal(pastedText('Let $x \\in A$.', '  '), 'Let x ∈ A.');
});

// Lean checks what comes out of the reader, and knows nothing of what got lost before. So this is about every sign, and not about examples.
const LETTERS = ['mathbb{R}', 'mathbf{R}', 'mathcal{R}', 'mathscr{R}', 'mathrm{R}', 'text{R}'];
const COMMANDS = [
	...Object.keys(SIGNS),
	'wp',
	'|',
	'sqrt{2}',
	'Box',
	'square',
	'foo',
	...LETTERS
].map((name) => `\\${name}`);
const areSame = (a: string, b: string) => {
	const name = (c: string) => c.replace(/^\\/, '');
	return a === b || SAME.some((names) => names.includes(name(a)) && names.includes(name(b)));
};

test('what looks different on the page stays different', () => {
	const TOKENS = [...COMMANDS, '*', 'x', '2', '|', '<', '>', ':', '+', '='];
	const isLetter = (c: string) => c !== '\\foo' && !Object.keys(SIGNS).some((n) => `\\${n}` === c);
	for (const a of TOKENS)
		for (const b of TOKENS) {
			if (areSame(a, b)) continue;
			// Both in one text, as in "\\phi = \\varphi"
			const [left, right] = fromLatex(`$x ${a} 1$ @ $x ${b} 1$`).split(' @ ');
			assert.notEqual(left.trim(), right?.trim(), `${a} and ${b}`);
			if (isLetter(a) && isLetter(b)) assert.notEqual(left, right);
		}
});

test('what looks different stays different in two pastes, and as it is typed', () => {
	// Distill has one product and one power set. If a text uses two signs for one of them, they are kept apart there (see above).
	const isOneThing = (a: string, b: string) =>
		[a, b].sort().join() === '*,\\cdot' || [a, b].sort().join() === '\\mathcal{P},\\wp';
	const letters = [
		'mathbb',
		'mathbf',
		'mathcal',
		'mathscr',
		'mathfrak',
		'mathrm',
		'mathsf',
		'Bbb'
	].flatMap((style) => ['P', 'R', 'N'].map((l) => `\\${style}{${l}}`));
	const signs = [
		...new Set([...COMMANDS, ...letters, '*', 'x', '2', '|', '<', '>', ':', '+', '='])
	];
	const alone = new Map<string, string>();
	for (const sign of signs) {
		const text = fromLatex(`$x ${sign} 1$`).replace(/\s+/g, ' ');
		const other = alone.get(text);
		if (other === undefined) alone.set(text, sign);
		else
			assert.ok(
				areSame(other, sign) || isOneThing(other, sign) || /mathbb.*Bbb/.test(`${other} ${sign}`),
				`${other} and ${sign}: ${text}`
			);
	}
	// What the keys of the editor write is the same letter.
	for (const [name, sign] of Object.entries(SIGNS))
		if (/^\p{L}$/u.test(sign) && Object.hasOwn(LEAN_ABBREVIATIONS, name))
			assert.equal(LEAN_ABBREVIATIONS[name], sign, name);
});

test('nothing goes away that can be seen on the page', () => {
	const places = [
		(s: string) => `$P ${s} Q$`,
		(s: string) => `$${s} P \\iff P$`,
		(s: string) => `$P ${s}$`,
		(s: string) => `$x_{${s} 1}$`,
		(s: string) => `\\begin{equation}{2}${s} 0=0\\end{equation}`,
		(s: string) => `\\begin{align*}a &= ${s} b\\end{align*}`
	];
	for (const place of places) {
		const without = fromLatex(place(''));
		for (const c of COMMANDS) assert.notEqual(fromLatex(place(c)), without, place(c));
		for (const c of ['2', '*', "'", '!', '\\alpha*2', '{2}'])
			assert.notEqual(fromLatex(place(c)), without, place(c));
	}
	for (const c of LOOKS)
		if (!/^(left|right|big|middle|qed)/i.test(c))
			assert.equal(fromLatex(`$P \\${c} Q$`).replace(/\s+/g, ' '), 'P Q', c);
});

test('what a text gives a new meaning is not read with the old one', () => {
	const cases = [
		[tex`\renewcommand{\subset}{\subseteq} $A \subset B$`, 'A ⊆ B'],
		[tex`\newcommand*{\R}{\mathbb{R}}\newcommand\eps{\varepsilon} $\eps \in \R$`, 'ε ∈ ℝ'],
		[tex`\renewcommand{\epsilon}{\varepsilon} $\epsilon > 0$`, 'ε > 0'],
		[
			tex`\let\old\emptyset \let\emptyset\varnothing $\old = \emptyset$`,
			tex`\let\old\emptyset \old = ∅`
		],
		// What the old sign is kept as has to look different from the new one.
		[
			tex`\let\oldphi\phi\renewcommand{\phi}{\oldphi_0} $\oldphi \ne \phi$`,
			tex`\let\oldphi\phi\renewcommand{\phi}{\oldphi_0} \oldphi ≠ \phi`
		],
		[
			tex`\providecommand{\varrho}{\rho} $\varrho \ne \rho$`,
			tex`\providecommand{\varrho}{\rho} \varrho ≠ ρ`
		],
		[
			tex`\newcommand{\x}{\alpha}\edef\x{\beta} $\x$`,
			tex`\newcommand{\x}{\alpha}\edef\x{\beta} \x`
		],
		[
			tex`\iffalse\renewcommand{\phi}{\psi}\fi $\phi$`,
			tex`\iffalse\renewcommand{\phi}{\psi}\fi \phi`
		],
		[
			tex`\bgroup\renewcommand{\phi}{\psi}\egroup $\phi$`,
			tex`\bgroup\renewcommand{\phi}{\psi}\egroup \phi`
		],
		[tex`$P \iff Q$ \newcommand{\R}{\mathbb{R}} $\R$`, 'P ⇔ Q ℝ'],
		[
			tex`\RenewDocumentCommand{\phi}{}{\psi} $\phi \ne \psi$`,
			tex`\RenewDocumentCommand{\phi}{}{\psi} \phi ≠ ψ`
		],
		[tex`\DeclareMathOperator{\im}{im} $\im f$`, 'im f'],
		[
			tex`\newcommand{\N}{\ensuremath{\mathbb{N}}} $n \in \N$, \ensuremath{x \in A}`,
			'n ∈ ℕ, x ∈ A'
		],
		// Everything that is more than one sign stays, and its uses, too.
		[tex`\let\bb\mathbb $x \in \bb{R}$`, tex`\let\bb\mathbb x ∈ \bb{R}`],
		[tex`\newcommand{\s}{\sqrt} $\s{a+b}c$`, tex`\newcommand{\s}{\sqrt} \s{a+b}c`],
		[tex`\newcommand{\x}{1} $\x$`, tex`\newcommand{\x}{1} \x`],
		[
			tex`\newcommand{\a}{\b}\newcommand{\b}{\a} $\a$`,
			tex`\newcommand{\a}{\b}\newcommand{\b}{\a} \a`
		],
		[tex`\newcommand{\R} {\mathbb R}\def\Q{{\Bbb{Q}}} $\R, \Q$`, 'ℝ, ℚ'],
		// What a name stands for can be another thing where it is used.
		[
			tex`\newcommand{\x}{\alpha}\newcommand{\y}{\x}\renewcommand{\x}{\beta} $\y$`,
			tex`\newcommand{\x}{\alpha}\newcommand{\y}{\x}\renewcommand{\x}{\beta} \y`
		],
		[tex`{\renewcommand{\phi}{\psi} $\phi$} $\phi$`, tex`\renewcommand{\phi}{\psi} \phi \phi`],
		[
			tex`\newcommand{\K}{\mathbb{R}}\providecommand{\K}{\mathbb{Q}} $\K$`,
			tex`\newcommand{\K}{\mathbb{R}}\providecommand{\K}{\mathbb{Q}} \K`
		],
		[tex`\providecommand{\phi}{\psi} $\phi$`, tex`\providecommand{\phi}{\psi} \phi`],
		[
			tex`\begin{center}\renewcommand{\phi}{\psi}\end{center} $\phi$`,
			tex`\renewcommand{\phi}{\psi} \phi`
		],
		[tex`$\def\phi{\psi}\phi$ $\phi$`, tex`\def\phi{\psi}\phi \phi`],
		[
			tex`Costs 5\$. \newcommand{\R}{\mathbb{R}} \begin{proof}$\R$\end{proof}`,
			'Costs 5$.\n\nproof\n  ℝ'
		],
		// A name for how the page looks is a sign if the text says so.
		[tex`\def\big{B} $a \big = 1$`, tex`\def\big{B} a \big = 1`],
		// With arguments, it stays, and so does one that says something of itself.
		[tex`$\iff{a}$ \newcommand{\iff}[1]{(#1)}`, tex`\iff{a} \newcommand{\iff}[1]{(#1)}`]
	];
	for (const [latex, text] of cases) assert.equal(fromLatex(latex).trim(), text);
	assert.match(fromLatex(tex`$a \cdot b = a \ast b$`), /a\s+\* b = a \\ast b/);
	assert.match(fromLatex(tex`\begin{align*}a \cdot b\end{align*}`), /a\s+\* b/);
	assert.match(fromLatex(tex`$a \cdot b = a * b$`), /\\cdot/);
	// A star that is no operation
	for (const star of [
		'By (*),',
		tex`$x^* \in A$`,
		'% **** Problem 1 ****\n',
		tex`\begin{align*}a &= b \tag{*}\end{align*}`,
		'Problem 1*.',
		tex`$c \\* d$`,
		tex`$(*)$`
	])
		assert.match(fromLatex(`${star} ${tex`$a \cdot b = b \cdot a$`}`), /a\s+\* b = b\s+\* a/, star);
	assert.match(fromLatex('% \\varepsilon\nLet $\\epsilon > 0$.'), /ϵ > 0/);
	assert.equal(fromLatex(tex`$\textbf{0} = 0$, $\textbf{AB}$`), tex`\textbf{0} = 0, \textbf{AB}`);
	assert.equal(fromLatex(tex`\newtheorem*{remark}{Remark}`), tex`\newtheorem*{remark}{Remark}`);
});

test('definitions that double each other are only text', () => {
	const names = Array.from({ length: 40 }, (_, i) => `\\x${'a'.repeat(i + 1)}`);
	const definitions = names.map(
		(name, i) => `\\newcommand{${name}}{${(names[i - 1] ?? 'y').repeat(3)}}`
	);
	assert.ok(fromLatex(`${definitions.join('\n')} $${names.at(-1)}$`).length < 10_000);
});

test('a box is only the end of a proof', () => {
	const proof = (end: string) =>
		fromLatex(tex`\begin{lemma}[a]P\end{lemma}\begin{proof}Clear. ${end}\end{proof}`);
	const boxes = [
		'',
		tex`\qed`,
		tex`$\square$`,
		tex`\blacksquare`,
		tex`$\Box$ `,
		tex`\(\square\)`,
		tex`\[\square\]`
	];
	boxes.push(
		tex`$$\square$$`,
		tex`{$\square$}`,
		tex`$\square$ \\`,
		tex`\hfill$\blacksquare$\vspace{1em}`,
		tex`$\square$\newline`
	);
	for (const end of boxes) assert.equal(proof(end), 'distill theorem a\n  P\nproof\n  Clear.', end);
	assert.match(proof(tex`$a = b \quad \square$`), /a = b$/);
	assert.match(proof(tex`$\Box P$`), /\\Box P/);
	assert.match(fromLatex(tex`We use logic. $\Box$ is a sign.`), /\\Box is/);
	assert.match(proof(tex`$P \to \Box$`), /\\Box/);
	assert.equal(
		fromLatex(tex`\textit{Proof.} Then $a = b$. \hfill $\square$`),
		'Proof. Then a = b.'
	);
});
