import test from 'node:test';
import assert from 'node:assert/strict';
import { marksOf, nextLine, type Mark } from './markdown.ts';

/** What the marks say about a text: `look:words`, `sign:…`, `formula:…` */
const said = (text: string): string[] =>
	marksOf(text).map((m: Mark) => {
		if (m.kind === 'line') return `${m.look}|${text.slice(m.from).split('\n')[0]}`;
		if (m.kind === 'words') return `${m.look}:${text.slice(m.from, m.to)}`;
		if (m.kind === 'formula') return `${m.isDisplay ? 'display' : 'formula'}:${m.tex}`;
		return `${m.kind}:${text.slice(m.from, m.to)}${m.kind === 'sign' && m.shown ? `→${m.shown}` : ''}`;
	});

test('headings, words that stand out, and code', () => {
	assert.deepEqual(said('## Sets'), ['h2|## Sets', 'sign:## ']);
	assert.deepEqual(said('**a** and *b*'), [
		'bold:**a**', 'sign:**', 'sign:**', 'italic:*b*', 'sign:*', 'sign:*'
	]); // prettier-ignore
	assert.deepEqual(said('`x * y * z`'), ['code:`x * y * z`', 'sign:`', 'sign:`']);
	assert.deepEqual(said('#check is a command'), []);
});

test('formulas', () => {
	assert.deepEqual(said('Let $a_1 * b_1$ and $c_2 * d_2$.'), [
		'formula:a_1 * b_1',
		'formula:c_2 * d_2'
	]);
	assert.deepEqual(said('$$x$$'), ['display:x']);
	assert.deepEqual(said('So\n$$\nx\n= y\n- z\n$$\nholds.'), ['display:x\n= y\n- z']);
	assert.deepEqual(said('It costs $5 or $6.'), []);
	assert.deepEqual(said('\\$x$ is none'), ['sign:\\']);
	assert.deepEqual(said('`$x$`'), ['code:`$x$`', 'sign:`', 'sign:`']);
	assert.deepEqual(said('$\\{x \\$ y\\}$'), ['formula:\\{x \\$ y\\}']);
	assert.deepEqual(said('$x'), []);
});

test('blocks of code, lists, quotations and links', () => {
	assert.deepEqual(said('```lean\ndef x := 1\n\n-- $a$\n```'), [
		'code-line|```lean', 'code-line|def x := 1', 'code-line|', 'code-line|-- $a$', 'code-line|```',
		'fence|```lean', 'sign:```lean', 'fence|```', 'sign:```', 'code:def x := 1\n\n-- $a$'
	]); // prettier-ignore
	assert.deepEqual(said('- a\n  1. b'), ['list|- a', 'sign:-→•', 'list|  1. b']);
	assert.deepEqual(said('- [x] a'), ['list|- [x] a', 'sign:-→•', 'sign:[x]→☑']);
	assert.deepEqual(said('> a'), ['quote|> a', 'sign:> ']);
	assert.deepEqual(said('[a](https://b.org/c)'), [
		'link:[a](https://b.org/c)', 'sign:[', 'sign:](https://b.org/c)'
	]); // prettier-ignore
	const links = (text: string) =>
		marksOf(text).flatMap((m) => (m.kind === 'words' ? [m.href] : []));
	assert.deepEqual(links('[a](https://b.org/c) [x](javascript:alert) https://d.org'), [
		'https://b.org/c',
		undefined,
		'https://d.org'
	]);
});

test('any text can be read, and every mark is in it', () => {
	const parts = [
		'$',
		'$$',
		'`',
		'```',
		'\n',
		'*',
		'**',
		'_',
		'[',
		'](',
		')',
		'> ',
		'- ',
		'1. ',
		'#',
		' ',
		'a',
		'\\',
		'|',
		'~~',
		'<',
		'!',
		'---',
		'&',
		'\t'
	];
	let seed = 11;
	const next = (n: number) => ((seed = (Math.imul(seed, 1103515245) + 12345) >>> 0) % 65521) % n;
	for (let run = 0; run < 5000; run++) {
		const text = Array.from({ length: 1 + next(14) }, () => parts[next(parts.length)]).join('');
		for (const m of marksOf(text)) {
			const to = m.kind === 'line' ? m.from : m.to;
			assert.ok(m.from >= 0 && m.from <= to && to <= text.length, JSON.stringify({ text, m }));
			if (m.kind === 'line')
				assert.ok(m.from === 0 || text[m.from - 1] === '\n', JSON.stringify({ text, m }));
			if (m.kind === 'sign')
				assert.ok(!text.slice(m.from, m.to).includes('\n'), JSON.stringify({ text, m }));
		}
	}
});

test('Enter goes on with a list or a table', () => {
	const enter = (text: string) => {
		const lines = text.split('\n');
		const last = lines[lines.length - 1];
		const { insert, replacesLine } = nextLine(lines, last.length);
		return (replacesLine ? text.slice(0, text.length - last.length) : text) + insert;
	};
	assert.equal(enter('- a'), '- a\n- ');
	assert.equal(enter('- a\n- '), '- a\n\n');
	assert.equal(enter('  9. [x] a'), '  9. [x] a\n  10. [ ] ');
	assert.equal(enter('| a | b |'), '| a | b |\n| ');
	assert.equal(enter('```\n- x'), '```\n- x\n');
	assert.equal(enter('```\n- x\n```'), '```\n- x\n```\n');
	assert.equal(enter('text'), 'text\n');
});
