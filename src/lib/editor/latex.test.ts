import { describe, expect, it } from 'vitest';
import { fromLatex, isLatex, pastedText } from './latex';

const tex = String.raw;

describe('formulas', () => {
	it.each([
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
		[tex`$\text{for all } x$`, 'for all x']
	])('%s', (latex: string, text: string) => expect(fromLatex(latex)).toBe(text));

	it('keeps factors and fractions apart', () => {
		expect(fromLatex(tex`$x^{2}y$`)).toBe('x^2 * y');
		expect(fromLatex(tex`$a_{12}b$`)).toBe('a_12 * b');
		expect(fromLatex(tex`$2\frac{1}{2}$`)).toBe('2(1/2)');
		expect(fromLatex(tex`$\frac{1}{2}x$`)).toBe('(1/2)x');
		expect(fromLatex(tex`$\frac{a+b}{2c}$`)).toBe('(a+b)/(2c)');
	});

	it('loses nothing that it does not know', () => {
		expect(fromLatex(tex`$\foo{x}{y} + \sqrt[3]{x}$`)).toBe(tex`\foo{x}{y} + \sqrt[3]{x}`);
		expect(fromLatex(tex`$\R$ and { x`)).toBe(tex`\R and { x`);
	});
});

describe('text', () => {
	it('has a line for each paragraph and each item', () => {
		expect(fromLatex('One\nline.\n\n% nobody sees this\n Two $x$.')).toBe('One line.\nTwo x.');
		expect(
			fromLatex(
				tex`Then \begin{enumerate}[label=x] \item $A$ \item[(b)] \textbf{If} \end{enumerate} so.`
			)
		).toBe('Then\n- A\n(b) If\nso.');
		expect(fromLatex(tex`So \begin{align*} a &= b \\ &= c. \end{align*} Then`)).toBe(
			'So a = b = c. Then'
		);
	});

	it('becomes theorems with their proofs', () => {
		const latex = tex`\documentclass{article}\begin{document}\section{Parity}
\begin{theorem}[Sum of $2$ evens]\label{t} If $a$ is even, so is $b$. \end{theorem}
\begin{proof} Clear.

Done. \qed \end{proof}
\begin{lemma} $1 = 1$ \end{lemma}
\begin{definition}[even] $n$ is even if $2 \mid n$. \end{definition}
\end{document}`;
		expect(fromLatex(latex)).toBe(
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

	it('gives every theorem a title of its own', () => {
		const latex = tex`\begin{lemma}a\end{lemma}\begin{lemma}b\end{lemma}`;
		const text = fromLatex(latex, (title) => title === 'untitled theorem');
		expect(text).toContain('untitled theorem 2');
		expect(text).toContain('untitled theorem 3');
	});
});

describe('what is pasted', () => {
	it.each([
		'theorem a : f $ g $ h := by',
		'def f := g $ x',
		'macro "x" : tactic => `(tactic| $x $y)',
		'It costs $5 and $6 today.',
		tex`x ∈ A \ B`,
		'  | (x) => $a $b',
		'distill theorem t\n  $x$ is even.'
	])('stays as it is: %s', (text: string) => {
		expect(isLatex(text)).toBe(false);
		expect(pastedText(text, '  ')).toBe(text);
	});

	it('goes on with the indentation of its line', () => {
		expect(pastedText('Let $x$.\n\nThen $y$.', '  ')).toBe('Let x.\n  Then y.');
		expect(pastedText('$x$', '  Let ')).toBe('x');
	});
});
