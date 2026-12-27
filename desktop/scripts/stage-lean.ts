/**
 * Puts together the Lean that the app comes with, in `dist/lean`: the parts of the toolchain that check a proof, and
 * Distill's Lean package, and on Windows the sandbox for it. Nothing of it needs Lake, a compiler or the network.
 *
 * `lake` has to be on PATH, and on Windows also `gcc` (MinGW-w64). Usage: `npm run lean`
 */
import { execFileSync } from 'node:child_process';
import { cp, mkdir, readdir, rm, stat } from 'node:fs/promises';
import { join, resolve } from 'node:path';
import { programOnPath } from '../../src/lib/program.ts';
import { confineProgram, PLUGIN } from '../shell/lean.ts';
import { buildConfine } from './build-confine.ts';

const project = resolve(import.meta.dirname, '../../lean');
const out = resolve(import.meta.dirname, '../dist/lean');

const lakeProgram = programOnPath('lake');
const lake = (...args: string[]) =>
	execFileSync(lakeProgram, args, {
		cwd: project,
		encoding: 'utf8',
		stdio: ['ignore', 'pipe', 'inherit']
	});

lake('build', 'Distill', 'Distill:shared');
const toolchain = lake('env', 'lean', '--print-prefix').trim();
const built = join(project, '.lake/build/lib');

await rm(out, { recursive: true, force: true });

/** Copy what `wanted` picks from a folder, without the folders in it. */
async function pick(from: string, to: string, wanted: (name: string) => boolean) {
	await mkdir(to, { recursive: true });
	for (const entry of await readdir(from, { withFileTypes: true }))
		if (!entry.isDirectory() && wanted(entry.name))
			await cp(join(from, entry.name), join(to, entry.name), { dereference: true });
}

/** `.ilean` files are for finding references in other files, which the editor does not do. */
const isLibrary = (name: string) => /\.(olean|olean\.server|olean\.private|ir|ir\.sig)$/.test(name);
const isWindows = process.platform === 'win32';

// Lean's own library as a whole: `import Distill` needs almost all of it, and authors can import the rest.
const lib = join(toolchain, 'lib/lean');
for (const name of ['Init', 'Std', 'Lean'])
	await cp(join(lib, name), join(out, 'toolchain/lib/lean', name), {
		recursive: true,
		filter: async (path) => (await stat(path)).isDirectory() || isLibrary(path)
	});
await pick(
	lib,
	join(out, 'toolchain/lib/lean'),
	(name) =>
		(/^(Init|Std|Lean)\./.test(name) && isLibrary(name)) ||
		// On a Mac, Distill's code names Lake's library, although it uses nothing of it, and is not loaded without it.
		/^lib(Init|lean)\w*shared\w*\.(so|dylib)$|^libLake_shared\.dylib$/.test(name)
);
// Windows finds the libraries of a program next to it.
await pick(
	join(toolchain, 'bin'),
	join(out, 'toolchain/bin'),
	(name) =>
		name === (isWindows ? 'lean.exe' : 'lean') ||
		(isWindows && name.endsWith('.dll') && !/lake|clang|LLVM/i.test(name))
);
await pick(toolchain, join(out, 'toolchain'), (name) => /^LICENSES?$/.test(name));

await cp(join(built, 'lean/Distill'), join(out, 'packages/Distill'), {
	recursive: true,
	filter: async (path) => (await stat(path)).isDirectory() || isLibrary(path)
});
await pick(join(built, 'lean'), join(out, 'packages'), (name) => name === 'Distill.olean');
await pick(built, join(out, 'packages'), (name) => name === PLUGIN);

if (isWindows) buildConfine(confineProgram({ toolchain: join(out, 'toolchain') }));

for (const path of [
	`packages/${PLUGIN}`,
	'packages/Distill.olean',
	'toolchain/lib/lean/Init.olean'
])
	await stat(join(out, path));
console.log(`Lean for the app is in ${out}`);
