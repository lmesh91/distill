import test from 'node:test';
import assert from 'node:assert/strict';
import { fromLatex, isLatex, pastedText } from './latex.ts';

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
		[tex`$a_{12}b$`, 'a_12 * b'],
		[tex`$2\frac{1}{2}$`, '2(1/2)'],
		[tex`$\frac{1}{2}x$`, '(1/2)x'],
		[tex`$\frac{a+b}{2c}$`, '(a+b)/(2c)'],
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
		'distill theorem t\n  $x$ is even.'
	]) {
		assert.equal(isLatex(text), false, text);
		assert.equal(pastedText(text, '  '), text);
	}
});

test('what is pasted goes on with the indentation of its line', () => {
	assert.equal(pastedText('Let $x$.\n\nThen $y$.', '  '), 'Let x.\n  Then y.');
	assert.equal(pastedText('$x$', '  Let '), 'x');
});
