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
		'import Distill\nopen Distill\n  example : True := trivial\n'
	]) {
		const source = header + proof;
		assert.equal(stepDetail(source), 'usual');
		const learning = withStepDetail(source, 'learning');
		assert.equal(stepDetail(learning), 'learning');
		assert.deepEqual(
			learning.split('\n').filter((line) => line !== option),
			source.split('\n')
		);
		assert.ok(learning.indexOf(option) > learning.lastIndexOf('import Distill'));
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

test('text below the first declaration is not the setting of the document', () => {
	assert.equal(stepDetail(`import Distill\n${proof}\n${option}\n`), 'usual');
});
