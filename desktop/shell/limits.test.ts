import assert from 'node:assert/strict';
import { spawn } from 'node:child_process';
import { test } from 'node:test';
import { setTimeout } from 'node:timers/promises';
import { limitsHere, memoryUnder } from './limits.ts';

test('there is always a limit, and a small computer still has room for Lean', () => {
	const { memory, time } = limitsHere('');
	assert.ok(memory >= 2048 && memory <= 8192, String(memory));
	assert.equal(time, 300);
	assert.deepEqual(limitsHere('300:20'), { memory: 300, time: 20 });
	assert.deepEqual(limitsHere('nonsense'), limitsHere(''));
});

test(
	'the memory of what a process has started is seen',
	{ skip: process.platform !== 'linux' && 'only Linux tells what is not shared' },
	async () => {
		const hold = `const held = Buffer.alloc(300e6, 1); setInterval(() => held.length, 1000);`;
		// Not the shell itself, but what it starts.
		const shell = spawn('sh', ['-c', '"$0" -e "$1"; true', process.execPath, hold], {
			detached: true
		});
		try {
			for (let i = 0; i < 100 && (await memoryUnder(shell.pid!)) < 280; i++) await setTimeout(50);
			const memory = await memoryUnder(shell.pid!);
			assert.ok(memory > 280 && memory < 600, String(memory));
			assert.ok((await memoryUnder(process.pid)) >= memory);
		} finally {
			process.kill(-shell.pid!, 'SIGKILL');
		}
		assert.equal(await memoryUnder(999_999_999), 0);
	}
);
