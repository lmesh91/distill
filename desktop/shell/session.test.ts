import assert from 'node:assert/strict';
import { EventEmitter } from 'node:events';
import { test, type TestContext } from 'node:test';
import { setTimeout } from 'node:timers/promises';
import type { MessagePortMain } from 'electron';
import type { ToPage } from './bridge.ts';
import type { LeanInstall } from './lean.ts';
import { startSession, type SessionOptions } from './session.ts';

const uri = 'file:///Example.lean';

/** A real session with a Lean that only says what the test has it say, and a second for each text. */
async function open(t: TestContext) {
	const before = process.env.DISTILL_LIMITS;
	process.env.DISTILL_LIMITS = '100:1';
	const said: ToPage[] = [];
	const port = Object.assign(new EventEmitter(), {
		start() {},
		close() {},
		postMessage: (message: ToPage) => void said.push(message)
	});
	let answer: (text: string) => void = () => {};
	const session = startSession(port as unknown as MessagePortMain, {
		install: {} as LeanInstall,
		documents: {
			ready: Promise.resolve(),
			originOf: () => 'own',
			mayRun: () => true
		} as unknown as SessionOptions['documents'],
		askToRun: async () => false,
		lean: {
			isComplete: () => true,
			findConfinement: async () => 'none',
			start: async (_install, _confinement, { onmessage }) => {
				answer = onmessage;
				return { pid: undefined, send() {}, stop() {} };
			}
		}
	});
	t.after(() => {
		session.close();
		if (before === undefined) delete process.env.DISTILL_LIMITS;
		else process.env.DISTILL_LIMITS = before;
	});
	await setTimeout(10);
	const send = (method: string, params: object) =>
		port.emit('message', {
			data: { kind: 'message', text: JSON.stringify({ jsonrpc: '2.0', method, params }) }
		});
	return {
		write(version: number) {
			const text = `example : True := by trivial${' '.repeat(version)}`;
			if (version === 1) send('textDocument/didOpen', { textDocument: { uri, version, text } });
			else
				send('textDocument/didChange', {
					textDocument: { uri, version },
					contentChanges: [{ text }]
				});
		},
		close: () => send('textDocument/didClose', { textDocument: { uri } }),
		isDone: (version?: number, processing: object[] = []) =>
			answer(
				JSON.stringify({
					method: '$/lean/fileProgress',
					params: { textDocument: { uri, version }, processing }
				})
			),
		async isEnded() {
			await setTimeout(1300);
			return said.some(({ kind }) => kind === 'end');
		}
	};
}

for (const [what, versions, ends] of [
	['nothing', [], true],
	['an older version', [1], true],
	['a version that nobody has sent', [3], true],
	['no version', [undefined], true],
	['the newest version', [2], false],
	['the newest version, and then an older one', [2, 1], false]
] as const) {
	test(`the time for a text ${ends ? 'goes on' : 'ends'} when Lean is done with ${what}`, async (t) => {
		const session = await open(t);
		session.write(1);
		session.write(2);
		versions.forEach((version) => session.isDone(version));
		assert.equal(await session.isEnded(), ends);
	});
}

test('a document that is closed has no time that could end, and one that is opened again has its own', async (t) => {
	const session = await open(t);
	session.write(1);
	session.close();
	assert.equal(await session.isEnded(), false);
	session.write(1);
	assert.equal(await session.isEnded(), true);
});

test('there is no time for a text whose process has crashed', async (t) => {
	const session = await open(t);
	session.write(1);
	session.isDone(1, [{ kind: 1 }]);
	session.isDone(1, [{ kind: 2 }]);
	assert.equal(await session.isEnded(), false);
});
