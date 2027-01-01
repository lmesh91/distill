import assert from 'node:assert/strict';
import { test } from 'node:test';
import { typesetAsHtml } from './typeset.ts';

test('a formula can name an explanation, and nothing else', () => {
	assert.match(typesetAsHtml('a \\htmlData{says=minusNat}{-} b'), /data-says="minusNat"/);
	for (const latex of [
		'\\htmlData{a b=1}{x}',
		'\\htmlData{href=javascript:alert(1)}{y}',
		'\\href{https://a.b}{x}'
	])
		assert.doesNotMatch(typesetAsHtml(latex), /data-(?!says)|<a /);
});
