import assert from 'node:assert/strict';
import { chmodSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { delimiter, isAbsolute, join, relative } from 'node:path';
import { test } from 'node:test';
import { programOnPath } from './program.ts';

test('a program is never taken from the current folder or a relative place on PATH', () => {
	const folder = mkdtempSync(join(tmpdir(), 'distill-program-'));
	const before = process.env.PATH;
	const name = process.platform === 'win32' ? 'own.exe' : 'own';
	try {
		for (const place of ['near', 'far', 'far/none'])
			mkdirSync(join(folder, place), { recursive: true });
		for (const place of ['near', 'far']) {
			writeFileSync(join(folder, place, name), '');
			chmodSync(join(folder, place, name), 0o755);
		}
		const near = relative(process.cwd(), join(folder, 'near'));
		process.env.PATH = ['', '.', near, join(folder, 'far/none'), join(folder, 'far')].join(
			delimiter
		);
		assert.equal(programOnPath('own'), join(folder, 'far', name));
		process.env.PATH = isAbsolute(near) ? '.' : near;
		assert.throws(() => programOnPath('own'), /own is not on PATH/);
	} finally {
		process.env.PATH = before;
		rmSync(folder, { recursive: true });
	}
});
