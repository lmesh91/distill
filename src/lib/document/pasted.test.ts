import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import {
	applyBlockOp,
	mapViewChangeToOp,
	parseTopLevelBlocks,
	projectView,
	serializeBlocks,
	type BlockDocument
} from './hybridDocument.ts';
import { pastedText } from '../editor/latex.ts';
import { COMMAND_WORDS } from '../lean/commandWords.ts';

const lean = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../../../lean');
const files = ['Tests', 'Distill/Library', 'Distill/English', 'Distill/Core', 'Survey']
	.map((folder) => path.join(lean, folder))
	.filter((folder) => fs.existsSync(folder))
	.flatMap((folder) =>
		fs.readdirSync(folder).flatMap((f) => (f.endsWith('.lean') ? [path.join(folder, f)] : []))
	);

/** The code of a file without its comments. This does not use what is tested here. */
function codeOf(source: string): string {
	let out = '';
	for (let i = 0; i < source.length;) {
		if (source.startsWith('--', i)) while (i < source.length && source[i] !== '\n') i++;
		else if (source.startsWith('/-', i)) {
			const start = i;
			const isDoc = source.startsWith('/--', i);
			for (let depth = 0; i < source.length;) {
				if (source.startsWith('/-', i)) depth++;
				else if (source.startsWith('-/', i)) depth--;
				else {
					i++;
					continue;
				}
				i += 2;
				if (depth === 0) break;
			}
			if (isDoc) out += source.slice(start, i);
		} else if (source[i] === '"') {
			let end = i + 1;
			while (end < source.length && source[end] !== '"') end += source[end] === '\\' ? 2 : 1;
			out += source.slice(i, end + 1);
			i = end + 1;
		} else out += source[i++];
	}
	return (
		out
			.split('\n')
			.map((l) => l.trimEnd())
			// A document without these gets them.
			.filter((l) => l && l !== 'import Distill' && l !== 'open Distill Distill.English')
			.join('\n')
	);
}

const empty = (isRead: boolean): BlockDocument => ({
	structuredFromLean: isRead,
	// Before its first answer, Lean has not said what it knows.
	...(isRead && { commandWords: COMMAND_WORDS }),
	blocks: [{ id: 'pre', kind: 'prelude', rawLines: [''] }]
});

function added(doc: BlockDocument, text: string): BlockDocument {
	const shown = projectView(doc, 'english');
	const op = mapViewChangeToOp(doc, 'english', shown, {
		fromLine: shown.lines.length - 1,
		toLineExclusive: shown.lines.length,
		replacementLines: (shown.lines.at(-1) + text).split('\n'),
		fullText: shown.text + text
	});
	return op ? applyBlockOp(doc, op) : doc;
}

test('a file of Lean that is pasted into Document view keeps all of its code', () => {
	assert.ok(files.length > 100, 'there are files to paste');
	for (const file of files) {
		const source = fs.readFileSync(file, 'utf8').trimEnd();
		for (const isRead of [true, false])
			assert.equal(
				codeOf(serializeBlocks(added(empty(isRead), source))),
				codeOf(source),
				path.relative(lean, file)
			);
	}
});

test('a file of Lean that is typed line by line keeps all of its code', () => {
	const short = files.filter((f) => fs.statSync(f).size < 6000);
	for (const file of short) {
		const source = fs.readFileSync(file, 'utf8').trimEnd();
		let doc = empty(true);
		source.split('\n').forEach((line, i) => {
			if (i > 0) doc = added(doc, '\n');
			if (line) doc = added(doc, line);
		});
		assert.equal(codeOf(serializeBlocks(doc)), codeOf(source), path.relative(lean, file));
	}
});

test('words in a string are not the line that opens Distill', () => {
	const string = 'def s := "\nopen Distill\n"';
	const doc = added(empty(true), `import Distill\n\n${string}\n\ndistill theorem x\n  1 = 1.`);
	assert.ok(serializeBlocks(doc).includes(string), serializeBlocks(doc));
});

test('what is pasted is the same document before and after Lean has answered', () => {
	const pastes = [
		'theorem ok : True := trivial\n#guard 1 = 2',
		'theorem ok : True := trivial\n\nrun_cmd logInfo "a"',
		'#guard 1 = 2\n\nSome words.',
		'# Sets\n\nSome words.\n\nexample : True := trivial\nderiving instance BEq for Foo',
		'Some words, and\nmore of them.'
	];
	for (const text of pastes)
		assert.equal(
			serializeBlocks(added(empty(false), text)),
			serializeBlocks(added(empty(true), text)),
			text
		);
});

test('what could be a command of a library stays code until Lean says what it is', () => {
	const file = 'import Mathlib\n\ntheorem ok : True := trivial\n\n#find _ + _\n\nalias a := b';
	assert.ok(serializeBlocks(added(empty(false), file)).endsWith(file));
	const words = 'The sum of two numbers that are\nodd is even, as we will see in\nthe next part.';
	const shown = serializeBlocks(added(empty(false), `import Mathlib\n\n${words}`));
	assert.ok(shown.endsWith(words.replace(/^/gm, '-- ')), shown);
});

test('a string of several lines is no comment', () => {
	const file = 'def s := "\n-- a\n/- b\n"\n\ntheorem ok : True := trivial';
	for (const isRead of [true, false]) {
		const doc = added(empty(isRead), file);
		assert.ok(serializeBlocks(doc).endsWith(file));
		assert.ok(projectView(doc, 'english').text.includes(file.slice(0, 20)));
	}
});

test('only an import is an import', () => {
	const theorem = 'distill theorem t\n  Then 1 = 1.\nproof\n  Then 1 = 1.';
	for (const above of [
		'-- This uses Distill',
		'/-\nimport Distill\nopen Distill.English\n-/',
		'-- import Distill\n-- open Distill.English',
		'/- see Distill -/'
	])
		for (const isRead of [true, false]) {
			const source = serializeBlocks(added(empty(isRead), `${above}\n\n${theorem}`));
			const lines = source.split('\n');
			assert.ok(lines.includes('import Distill'), source);
			assert.ok(codeOf(source).startsWith('distill theorem') && source.includes(above), source);
			assert.ok(lines.includes('open Distill Distill.English'), source);
		}
	const own = 'import Distill -- all of Distill\nopen Distill Distill.English /- a -/';
	assert.ok(
		serializeBlocks(added(empty(false), `${own}\n\n${theorem}`)).endsWith(`${own}\n\n${theorem}`)
	);
});

test('a command stays code, whatever stands right behind its first word', () => {
	const behind = [
		'/- a -/ x',
		'/- a\nb -/ x',
		'--a\n  x',
		'"a"',
		'«a»',
		'(1)',
		'[1]',
		'{x}',
		'⟨1⟩',
		'@id',
		'-1',
		'¬x',
		' x',
		'\tx'
	];
	for (const word of COMMAND_WORDS) {
		// A comment starts with these, or a word of a text.
		if (word.startsWith('/') || ['$', '?'].includes(word)) continue;
		for (const rest of behind) {
			// "open-ended" is a word.
			if (
				!word.startsWith('#') &&
				!word.startsWith('@') &&
				['@id', '-1', '¬x', '⟨1⟩'].includes(rest)
			)
				continue;
			for (const above of [
				'theorem ok : True := trivial\n',
				'theorem ok : True := trivial\n\n',
				''
			]) {
				const text = `${above}${word}${rest}`;
				for (const isRead of [true, false]) {
					const source = serializeBlocks(added(empty(isRead), text));
					assert.ok(
						!source.includes(`-- ${word}`) && codeOf(source).includes(word),
						`${text}\n→\n${source}`
					);
				}
			}
		}
	}
	for (const text of [
		'example⦃x : Nat⦄ : x = x := rfl',
		'macro_rules| `(a) => `(1)',
		'module\n\nprelude\nimport Init.Core',
		'local macro\n  "foo_all" : command => `(end)\n\nfoo_all Nat'
	])
		assert.ok(!serializeBlocks(added(empty(true), text)).includes('-- '), text);
	// Moved in below some words
	assert.ok(
		!serializeBlocks(added(empty(true), 'Some words.\n  #guard 1 = 2')).includes('-- #guard')
	);
	for (const words of ['open-ended questions are fine.', '#1 of 3', 'example-based words'])
		assert.ok(serializeBlocks(added(empty(true), words)).includes(`-- ${words}`), words);
});

test('what goes on over several lines is not cut', () => {
	for (const text of [
		'macro "ns " n:ident : command => `(\nnamespace $n\nend $n\n)\n\nns A',
		'def quoted (s : String) := s!"{\'"\'}{s}{\'"\'}"\n\ndef doc := "First line\n\nSome words here\n"',
		'def q := s!"{"\n\nHello world\n\n"}"',
		...[
			'trace[Meta.debug] "a {\'"\'}"',
			'throwError "a {\'"\'}"',
			'throwErrorAt (g (x)) "a {\'"\'}"',
			'throwErrorAt x[0] "a {\'"\'}"',
			'throwErrorAt x "a {\'"\'}"',
			's! "{\'"\'}"'
		].map((c) => `def a := ${c}\n\ndef doc := "First\n\nSome words here\n"`),
		'def a := xs.get!"{"\n\ndef doc := "First\n\nSome words here\n"',
		'def q := s!"a \\{ {f { x := "}" }}\n\nWords\n"',
		'def f (x : {z : Int //-1 < z}) := x\n\n#guard 1 = 1'
	])
		for (const isRead of [true, false])
			assert.ok(serializeBlocks(added(empty(isRead), text)).endsWith(text), text);
	// A quotation mark in a sentence does not hide the word that is defined below it, and one in quotes there is no command.
	const inches = 'A 5" pipe.\n\nmacro "foo_all" : command => `(example := 1)\n\nfoo_all Nat';
	assert.ok(!serializeBlocks(added(empty(true), inches)).includes('-- foo_all'));
	for (const defined of [
		'open Nat in macro "foo_all" t:term : command => `(example := $t)',
		'@[inherit_doc Nat] syntax "foo_all" term : command',
		'macro (name := q)\n\n  "foo_all" : command => `(example := 1)'
	])
		assert.ok(!serializeBlocks(added(empty(true), `${defined}\n\nfoo_all 1`)).includes('-- foo'));
	// A brace in a plain string is only a sign.
	for (const plain of [
		'def logOpen := "{"',
		'def f : IO Unit := throw (IO.userError "expected {")'
	])
		assert.match(
			serializeBlocks(
				added(empty(true), `${plain}\n\ndistill theorem t\n  Then 1 = 1.\nproof\n  Then 1 = 1.`)
			),
			/^import Distill\n/
		);
	// There is no line between this import and the theorem.
	const tight = 'import Mathlib /-- d -/\ndistill theorem t\n  Then 1 = 1.\nproof\n  Then 1 = 1.';
	assert.ok(!serializeBlocks(added(empty(true), tight)).includes('open Distill'));
	const many = `${'open x in '.repeat(40)}theorem`;
	const began = performance.now();
	serializeBlocks(added(empty(true), many));
	assert.ok(performance.now() - began < 1000);
	const quoted = 'We use the macro "sum" here.\n\nsum the numbers.';
	assert.ok(serializeBlocks(added(empty(true), quoted)).includes('-- sum the numbers.'));
	// After a string with code in it, text is text again.
	const shown = serializeBlocks(added(empty(true), 'def a := s!"{"--"} {1}"\n\nSome words.'));
	assert.ok(shown.endsWith('-- Some words.'), shown);
});

test('what the document adds is never in a comment', () => {
	const theorem = 'distill theorem t\n  Then 1 = 1.\nproof\n  Then 1 = 1.';
	for (const above of [
		'module /- a\nb -/',
		'module /- a\nb -/\nimport Lean',
		'import Lean /- a\nb -/ /- c\n-/',
		'prelude -- a'
	]) {
		const source = serializeBlocks(added(empty(true), `${above}\n\n${theorem}`));
		assert.ok(codeOf(source).startsWith(codeOf(above)), source);
		assert.ok(source.replace(/\/-[^]*?-\//g, '').includes('import Distill\n'), source);
	}
});

/** All the way of a paste: what the clipboard makes of it, the document, its source, and the document that is opened from that */
function sourceOfPaste(text: string, isRead: boolean): string {
	const doc = added(empty(isRead), pastedText(text, '', undefined, true));
	const source = serializeBlocks(doc);
	const again: BlockDocument = { ...doc, blocks: parseTopLevelBlocks(source.split('\n')) };
	assert.equal(codeOf(serializeBlocks(again)), codeOf(source), text);
	return source;
}

test('no declaration is lost on the way from the clipboard to the file and back', () => {
	const above = [
		'',
		'-- TODO\n',
		'Some words.\n',
		'Some words.\n\n',
		'# Sets\n\n',
		'- one\n- two\n',
		'-- \\(x\\)\n',
		'-- $x \\in A$, 100% sure\n',
		'/- \\[ x \\] -/\n',
		'/-- \\(x\\) -/\n',
		'-- \\begin{align} x \\end{align}\n',
		'theorem first : True := trivial\n\n-- \\(x\\)\n',
		'theorem first : True := trivial\n',
		'import Distill\n\n-- \\(x\\)\n'
	];
	const declarations = [
		'theorem missing : False := by sorry',
		'theorem missing : 7 % 4 = 3 := by sorry',
		'theorem missing\n    : False := by sorry',
		'theorem missing (n : Nat)\n    (h : n = 1) : False := by sorry',
		'theorem missing n : n = 1 := by sorry',
		'lemma missing {n : Nat} : False := by sorry',
		'theorem missing {n} : n = n := by sorry',
		'theorem missing.{u} {α : Type u} : α = α := by sorry',
		'theorem missing /- a -/ : False := by sorry',
		'def missing (x) : Nat := x',
		'axiom missing {n} : n = 1',
		'example : False := by sorry',
		'def missing : False := by sorry',
		'def missing := 1',
		'abbrev missing := 1',
		'axiom missing : False',
		'opaque missing : False',
		'instance : Inhabited False := sorry',
		'structure Missing where\n    a : False',
		'inductive Missing\n    | a : Missing',
		'class Missing where\n    a : False',
		'distill theorem missing\n    Then 1 = 2.\n  proof\n    Then 1 = 2.',
		'#guard 1 = 2'
	];
	const before = ['', 'private ', '@[simp] ', '@[simp]\n  ', 'protected noncomputable ', 'unsafe '];
	for (const a of above)
		for (const d of declarations)
			for (const b of before)
				for (const indent of ['', '  ', '\t'])
					for (const below of ['', '\ntheorem ok : True := trivial']) {
						// No attribute belongs to this.
						if (d.startsWith('#') && b !== '') continue;
						const code = `${indent}${b}${d}`;
						const text = `${a}${code}${below}`;
						for (const isRead of [true, false]) {
							const source = sourceOfPaste(text, isRead);
							assert.ok(source.includes(code + below), `${text}\n→\n${source}`);
						}
					}
});

test('what could be Lean is never taken for words, however it is written', () => {
	const names = ['missing', 'Foo.«a»', 'missing.{u}', "missing'", '«a b»', 'of'];
	const binders = ['', '(n: Nat)', '{n : Nat}', '(n)', '[Inhabited Nat]', 'n', '⦃n: Nat⦄'];
	const between = [' ', '\n    ', '\n    -- reason\n    ', '\n    /- a\n    b -/ ', '\n\n    '];
	const heads = [
		'axiom',
		'theorem',
		'private theorem',
		'private\n  theorem',
		'def',
		'noncomputable def'
	];
	for (const head of heads)
		for (const name of names)
			for (const binder of binders)
				for (const space of between)
					for (const type of [': False', ':False', ':\n    False'])
						for (const value of head === 'axiom' ? [''] : [' := by sorry', '\n:= by sorry']) {
							const text = `Some words.\n  ${head} ${name}${space}${binder}${space}${type}${value}`;
							const source = sourceOfPaste(text, false);
							assert.ok(source.endsWith(text.slice(12)), `${text}\n→\n${source}`);
						}
	// These have no sign of Lean at all, and change what comes after them.
	for (const command of [
		'set_option autoImplicit false',
		'open Nat',
		'open scoped Nat',
		'universe u',
		'universe a b',
		'variable {α β}',
		'public section',
		'noncomputable section',
		'section two',
		'end Hom',
		'namespace a',
		'mutual',
		'attribute [simp] foo',
		'attribute [-simp] foo',
		'class Foo',
		'structure Foo',
		'inductive Empty',
		'deriving instance Repr for Foo',
		'initialize foo',
		'#check id',
		'#check_failure x',
		'export Nat (add)',
		'run_cmd f',
		'deriving instance Repr, BEq,\n    Hashable for Foo',
		'axiom foo an a: an = 1 ∧ a = 2',
		'axiom of: False',
		'variable {a an b}',
		'attribute [simp] to is',
		'open N hiding to is',
		'open N renaming to → is',
		'include a the',
		'include hs is js',
		'axiom foo is js:\n    Foo is js',
		'axiom step of to n: Step of to n',
		'distill theorem Sum is even\n    Then 1 = 1.',
		'distill theorem The square of an even number is even\n    Then 1 = 1.',
		'distill def sum of the odds\n    Then 1 = 1.',
		'universe of to',
		'omit [Foo a] to in',
		'conjecture foo : 1 = 1',
		'alias foo\n    := bar',
		'whatsnew in',
		'simps foo',
		'suppress_compilation'
	])
		for (const above of ['Some words.', '- one', '# Sets\n', '-- TODO', '/- a -/', '1. a\n\n'])
			for (const below of ['', '\ntheorem t (x : α) : x = x := rfl'])
				for (const isRead of [true, false]) {
					// Nobody can know this one without the library.
					const isOfLibrary = /^(?:suppress_|conjecture|alias|whatsnew|simps)/.test(command);
					if (isOfLibrary && isRead) continue;
					const lib = isOfLibrary ? 'import Mathlib\n\n' : '';
					const source = sourceOfPaste(`${lib}${above}\n  ${command}${below}`, isRead);
					assert.ok(source.endsWith(`\n  ${command}${below}`), `${above} ${command}\n→\n${source}`);
				}
});

test('commands that go together stay together, and what a library brings is kept', () => {
	for (const text of [
		'- one\n  set_option a true in\n  theorem x : True := trivial',
		'- one\n  mutual\n  def a := 1\n  end',
		'- one\n  open Nat\n  theorem x : True := trivial',
		'import Mathlib\n\n-- TODO\n  alias a := b',
		'theorem foo {α β}\n    (f : α → β) : f = f := by\n  skip -- \\(f\\)\n  rfl',
		'attribute [simp] foo -- \\(x\\)\nattribute [simp] bar',
		...[
			'class Foo α where\n    a : α',
			'structure Foo extends Bar\n    deriving Repr',
			'inductive Color | red | green',
			'axiom foo n : n = 1',
			'axiom foo -- c\n    : False',
			'variable {α β}',
			'universe u',
			'noncomputable section',
			'open Nat in\n  example : True := trivial'
		].map((code) => `-- TODO\n  ${code}`),
		'- one\n  class Foo α where\n    a : α',
		'- one\n  inductive Color | red | green',
		'- one\n  axiom foo n : n = 1',
		'universe u -- \\(x\\)\nuniverse v',
		'run_cmd logInfo "\\\\[a\\\\]"\nrun_cmd f'
	]) {
		const source = sourceOfPaste(text, false);
		const code = text.startsWith('- one') ? text.slice(6) : text;
		assert.ok(source.endsWith(code), `${text}\n→\n${source}`);
	}
});

test('a sentence with a word that Lean has, too, stays a sentence in a list', () => {
	for (const words of [
		'We know the\n  example of a set.',
		'1. one\n\n   example of this.',
		'(a) first\n    example of it',
		'- the\n  local class field theory',
		'- This is the\n  class of all groups, and an\n  example of a set.',
		'1. A set is\n   open if it is\n   in the family.'
	]) {
		const source = serializeBlocks(added(empty(true), words));
		assert.ok(codeOf(source) === '' && words.split('\n').every((l) => source.includes(l)), source);
	}
});
