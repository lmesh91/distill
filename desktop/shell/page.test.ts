import assert from 'node:assert/strict';
import { mkdir, mkdtemp, rm, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { after, test } from 'node:test';
import { ORIGIN, servePage } from './page.ts';

const folder = await mkdtemp(join(tmpdir(), 'distill-page-'));
after(() => rm(folder, { recursive: true, force: true }));
const root = join(folder, 'page');
await mkdir(root);
await writeFile(join(folder, 'secret.txt'), 'secret');
await writeFile(join(root, 'index.html'), '<script>start()</script><script src="./a.js"></script>');
await writeFile(join(root, 'a.js'), '');

test('the page runs its own scripts and no others', async () => {
	const page = await servePage(root, `${ORIGIN}/`);
	const policy = page.headers.get('Content-Security-Policy')!;
	// printf 'start()' | openssl dgst -sha256 -binary | base64
	assert.ok(
		policy.includes("script-src 'self' 'sha256-DIm7WJS6ZKDYe5qFLPy+h4JFI9Bol5QmYC57mt3Fb00=';"),
		policy
	);
	assert.match(policy, /default-src 'none'/);
	// Git gives files on Windows other line ends.
	const policyOf = async (script: string) => {
		await writeFile(join(root, 'lines.html'), `<script>${script}</script>`);
		return (await servePage(root, `${ORIGIN}/lines.html`)).headers.get('Content-Security-Policy');
	};
	assert.equal(await policyOf('a()\r\nb()\r\n'), await policyOf('a()\nb()\n'));
	assert.ok(!/script-src[^;]*unsafe/.test(policy));
	assert.equal((await servePage(root, `${ORIGIN}/a.js`)).status, 200);
});

test('nothing outside the page is served', async () => {
	for (const url of [
		`${ORIGIN}/../secret.txt`,
		`${ORIGIN}/..%2fsecret.txt`,
		`${ORIGIN}/%2e%2e%2fsecret.txt`,
		`${ORIGIN}/..%5csecret.txt`,
		`${ORIGIN}/%E0%A4%A`,
		`${ORIGIN}/missing.js`,
		'distill://other/index.html',
		'https://example.com/index.html'
	])
		assert.equal((await servePage(root, url)).status, 404, url);
});
