import assert from 'node:assert/strict';
import { test } from 'node:test';
import { stepDetail, withStepDetail } from './stepDetail.ts';

const option = 'set_option distill.stepSize "small"';
const proof = 'distill theorem t\n  Then 1 = 1.\nproof\n  Then 1 = 1.\n';

test('the setting goes below the imports, and taking it back gives the same text', () => {
	for (const header of [
		'',
		'import Distill\n',
		'import Distill\nopen Distill Distill.English\n\n',
		'-- My homework\nimport Distill\n\nopen Distill\n\n-- Exercise 1\n',
		'/-\nMy homework\n-/\nimport Distill\nopen Distill\n\n',
		'/- a -/ import Distill\n',
		'import Distill /- a\nb -/\nopen Distill\n',
		'import Distill\nopen Distill\n  Distill.English\n',
		'import Distill\n/- set_option a b\nimport Lean -/\n',
		'import Distill\nopen Distill\nopen Nat in\n',
		'import Distill\nopen Distill /- a\nb -/\n',
		'import Distill\n/-\nset_option distill.stepSize "small"\n-/\nopen Distill\n',
		'import Distill\nopen Distill -- set_option distill.stepSize "small"\n',
		'import/- a\n-/Distill\nopen Distill\n',
		'import Distill\nset_option distill.stepSize "small" in\n',
		'import Distill\nset_option distill.stepSize "small"\n  in\n',
		'import Distill\nopen Nat in def f : Nat → Nat\n| 0 => 1\n| n+1 => 2\n\n',
		'import Distill\nopen Nat\n  in\n',
		'import Distill\nset_option maxRecDepth 100 in theorem x : True := by\n  trivial\n\n',
		'import Distill\nset_option a.b "x\ny"\n',
		'import Distill\nopen Nat hiding add\nopen A renaming b → c, d → e\nopen A (b\n  c)\nset_option pp.all true set_option x.y 3\n',
		'import Distill\nopen Distill /- a\n-/ /- b\n-/\n',
		'module /- a\nb -/\nimport Distill\n',
		'import Distill\nopen Distill\n  example : True := trivial\n'
	]) {
		const source = header + proof;
		assert.equal(stepDetail(source), 'usual');
		const learning = withStepDetail(source, 'learning');
		assert.equal(stepDetail(learning), 'learning');
		assert.deepEqual(
			learning.split('\n').toSpliced(learning.split('\n').indexOf(option), 1),
			source.split('\n')
		);
		assert.ok(
			learning.indexOf(`\n${option}\n`) > learning.indexOf('import') || !learning.includes('import')
		);
		assert.ok(learning.indexOf(option) < learning.indexOf('distill theorem'));
		assert.equal(withStepDetail(learning, 'usual'), source);
	}
});

test('an option that is there already is changed, and the last one counts', () => {
	const source = `import Distill\nset_option distill.stepSize "medium"\n${proof}`;
	assert.equal(stepDetail(source), 'usual');
	assert.equal(withStepDetail(source, 'learning'), `import Distill\n${option}\n${proof}`);
	assert.equal(stepDetail(`${option}\nset_option distill.stepSize "large"\n${proof}`), 'usual');
});

test('the setting stands directly below the imports, whatever comes there', () => {
	for (const below of [
		'open Nat in def f : Nat → Nat\n| 0 => 1',
		'open Nat\n  in\ntheorem x : True := trivial',
		'open scoped Nat\ntheorem x : True := trivial',
		'open Nat\n\nconjecture foo\n  : 1 = 1',
		'open Nat /-- d\nb -/ theorem x : 1 = 1',
		'set_option a.b'
	]) {
		const learning = withStepDetail(`import Distill\n${below}`, 'learning');
		assert.equal(learning, `import Distill\n${option}\n${below}`);
		assert.equal(withStepDetail(learning, 'learning'), learning);
		assert.equal(withStepDetail(learning, 'usual'), `import Distill\n${below}`);
	}
	// There is no line between the import and the theorem.
	const tight = 'import Distill /- d\nb -/ theorem x : 1 = 1 := rfl';
	assert.equal(withStepDetail(tight, 'learning'), tight);
	// A comment that describes the theorem belongs to it, and one that nobody ends has everything in it.
	for (const none of ['import Distill /-- d -/\ntheorem x : 1 = 1 := rfl', 'import Distill /- a'])
		assert.equal(withStepDetail(none, 'learning'), none);
	const instance = `import Distill\nattribute [local instance] Classical.propDecidable\n${option}\n${proof}`;
	assert.equal(stepDetail(instance), 'learning');
	assert.equal(stepDetail(`import Distill\nsection\n${option}\nend\n${proof}`), 'usual');
	assert.equal(stepDetail(`import Distill\nsection\n${option}\n${proof}\nend`), 'learning');
	// Documents that have it further down
	const old = `import Distill\nopen scoped Nat\n\n${option}\n${proof}`;
	assert.equal(stepDetail(old), 'learning');
	assert.equal(withStepDetail(old, 'usual'), `import Distill\nopen scoped Nat\n\n${proof}`);
});

test('a setting is found between comments, and they stay', () => {
	for (const [learning, usual] of [
		['set_option/- a -/distill.stepSize "small"', 'set_option/- a -/distill.stepSize "medium"'],
		['set_option distill.stepSize "small" -- more', 'set_option distill.stepSize "medium" -- more'],
		['set_option distill.stepSize r#"small"#', undefined],
		[
			'/- a -/ set_option distill.stepSize\n  "small"',
			'/- a -/ set_option distill.stepSize\n  "medium"'
		]
	]) {
		const source = `import Distill\n${learning}\n${proof}`;
		assert.equal(stepDetail(source), 'learning', learning);
		const back = withStepDetail(source, 'usual');
		assert.equal(
			back,
			usual === undefined ? `import Distill\n${proof}` : `import Distill\n${usual}\n${proof}`
		);
		assert.equal(stepDetail(withStepDetail(back, 'learning')), 'learning');
	}
	const two = `${option}\n${option}\n${proof}`;
	assert.equal(stepDetail(withStepDetail(two, 'usual')), 'usual');
});

test('text below the first declaration is not the setting of the document', () => {
	assert.equal(stepDetail(`import Distill\n${proof}\n${option}\n`), 'usual');
});
