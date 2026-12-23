/** CI runs every browser suite that `npm run test:browser` has. A suite that is only in one of them is forgotten. */
import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';

test('CI runs every browser suite', () => {
	const read = (path: string) => fs.readFileSync(new URL(`../${path}`, import.meta.url), 'utf8');
	const suites = (text: string) => new Set(text.match(/test-[a-z-]+\.py/g));
	const local = suites(JSON.parse(read('package.json')).scripts['test:browser']);
	const inCi = suites(read('.github/workflows/ci.yaml'));
	assert.ok(local.size >= 8);
	assert.deepEqual(
		[...local].filter((s) => !inCi.has(s)),
		[]
	);
	const files = fs.readdirSync(new URL('../scripts', import.meta.url));
	const browser = files
		.filter((f) => f.startsWith('test-') && f.endsWith('.py'))
		.filter((f) => read(`scripts/${f}`).includes('sync_playwright'));
	assert.deepEqual(
		browser.filter((f) => !local.has(f)),
		[],
		'every browser suite is in test:browser'
	);
});
