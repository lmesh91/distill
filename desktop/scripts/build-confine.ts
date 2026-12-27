import { execFileSync } from 'node:child_process';
import { resolve } from 'node:path';
import { programOnPath } from '../../src/lib/program.ts';

/** Compile the sandbox for Windows. It is one file without anything else that it needs. */
export function buildConfine(to: string, compiler = 'gcc') {
	const source = resolve(import.meta.dirname, '../confine/confine.c');
	const options = '-std=c11 -municode -O2 -Wall -Wextra -Werror -static'.split(' ');
	execFileSync(programOnPath(compiler), [...options, source, '-o', to, '-luserenv', '-ladvapi32'], {
		stdio: 'inherit'
	});
}
