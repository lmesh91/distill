import test from 'node:test';
import assert from 'node:assert/strict';
import { addressOf } from './links.ts';

test('only addresses of pages and people can be opened from a document', () => {
	assert.equal(addressOf('https://en.wikipedia.org/wiki/Set'), 'https://en.wikipedia.org/wiki/Set');
	assert.equal(addressOf('mailto:a@b.org'), 'mailto:a@b.org');
	// A Cyrillic `а` in "apple" is seen in the question.
	assert.match(addressOf('https://\u0430pple.com/')!, /^https:\/\/xn--/);
	for (const link of [
		'file:///etc/passwd',
		'javascript:alert(1)',
		'ms-settings:privacy',
		'vscode://file/x',
		'distill://app/x',
		'https://github.com@evil.org/',
		'//evil.org',
		'x',
		`https://a.org/${'a'.repeat(3000)}`
	])
		assert.equal(addressOf(link), undefined, link);
});
