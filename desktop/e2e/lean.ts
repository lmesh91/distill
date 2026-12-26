/** Lean by itself in the sandbox of this system, as the app starts it. If this fails, what Lean says is above. */
import assert from 'node:assert/strict';
import { mkdir, mkdtemp, rm } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { after, test } from 'node:test';
import { findConfinement, isComplete, startLean, type LeanInstall } from '../shell/lean.ts';

const parts = process.env.DISTILL_APP
	? join(
			process.env.DISTILL_APP,
			process.platform === 'darwin' ? '../../Resources/lean' : '../resources/lean'
		)
	: resolve(import.meta.dirname, '../dist/lean');
const folder = await mkdtemp(join(tmpdir(), 'distill-lean-test-'));
after(() => rm(folder, { recursive: true, force: true, maxRetries: 10 }).catch(console.error));

const install: LeanInstall = {
	toolchain: join(parts, 'toolchain'),
	packages: join(parts, 'packages'),
	work: join(folder, 'work')
};
await mkdir(install.work);

/** The messages about a document, when Lean is done with it. */
async function check(confinement: Parameters<typeof startLean>[1], text: string) {
	const { promise, resolve: answer, reject } = Promise.withResolvers<string[]>();
	const uri = 'file:///Test.lean';
	let messages: string[] = [];
	const server = await startLean(install, confinement, {
		onmessage(json) {
			// Lean asks things, too, and counts from 0 as well. An answer has no method.
			const { id, method, params } = JSON.parse(json);
			if (method === undefined && id === 0) {
				send('initialized', {});
				send('textDocument/didOpen', {
					textDocument: { uri, languageId: 'lean4', version: 1, text }
				});
				// The last message can come after Lean says that it is done. The answer to this comes after all of them.
				send('textDocument/waitForDiagnostics', { uri, version: 1 }, 1);
			} else if (method === 'textDocument/publishDiagnostics')
				messages = params.diagnostics.map((d: { message: string }) => d.message);
			else if (method === undefined && id === 1) answer(messages);
		},
		onend: reject
	});
	assert.ok(server, 'Lean does not start');
	const send = (method: string, params: object, id?: number) =>
		server.send(JSON.stringify({ jsonrpc: '2.0', id, method, params }));
	send('initialize', { processId: null, rootUri: null, capabilities: {} }, 0);
	return promise.finally(server.stop);
}
const document =
	'import Distill\nopen Distill.English\ndistill theorem t\n  Let n be an integer. Then n + 0 = n.\nproof\n  Then n + 0 = n.\n#eval 1 + 1\n';

test('Lean checks a document of Distill on this system', { timeout: 200_000 }, async () => {
	assert.ok(isComplete(install));
	assert.deepEqual(await check(undefined, document), ['2']);
});

test('Lean checks a document of Distill in the sandbox', { timeout: 400_000 }, async (t) => {
	const start = performance.now();
	const confinement = await findConfinement(install, { timeouts: [120_000] });
	t.diagnostic(`Finding out took ${Math.round(performance.now() - start)} ms`);
	if (typeof confinement === 'string') {
		assert.ok(!process.env.CI, `There is no sandbox that works: ${confinement}`);
		return t.skip('this computer has no sandbox that works');
	}
	assert.deepEqual(await check(confinement, document), ['2']);
});
