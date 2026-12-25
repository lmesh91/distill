/**
 * `shell/programs.ts` knows by name what can run code of a document. This asks Lean itself whether there is something that
 * nobody has looked at yet: another version of Lean, or a new command or attribute of Distill.
 *
 * If it fails, look at what is new. If it runs code that a document brings, such as a function that an attribute registers,
 * `canRunPrograms` has to notice it. Then change `reviewed`.
 */
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { join, resolve } from 'node:path';
import { test } from 'node:test';
import { canRunPrograms, reviewed } from '../shell/programs.ts';

const parts = process.env.DISTILL_APP
	? join(
			process.env.DISTILL_APP,
			process.platform === 'darwin' ? '../../Resources/lean' : '../resources/lean'
		)
	: resolve(import.meta.dirname, '../dist/lean');

const question = `import Distill
open Lean Parser
#eval show CoreM Unit from do
  let env ← getEnv
  IO.println s!"version {Lean.versionString}"
  let isOurs (k : Name) := (env.getModuleIdxFor? k).any fun i => (\`Distill).isPrefixOf env.header.moduleNames[i.toNat]!
  let some commands := (parserExtension.getState env).categories.find? \`command | return
  for (kind, _) in commands.kinds do
    if isOurs kind then IO.println s!"command {kind.getString!}"
  for (name, attr) in ← attributeMapRef.get do
    if isOurs attr.ref then IO.println s!"attribute {name}"
`;

test('every command and attribute of Distill has been looked at, and this version of Lean', () => {
	const { stdout, stderr } = spawnSync(
		join(parts, 'toolchain/bin', process.platform === 'win32' ? 'lean.exe' : 'lean'),
		['--stdin'],
		{
			input: question,
			encoding: 'utf8',
			env: { ...process.env, LEAN_PATH: join(parts, 'packages') }
		}
	);
	const said = (kind: string) =>
		stdout
			.split(/\r?\n/)
			.filter((line) => line.startsWith(`${kind} `))
			.map((line) => line.slice(kind.length + 1))
			.sort();
	assert.deepEqual(said('version'), [reviewed.lean], stdout + stderr);
	assert.deepEqual(said('command'), [...reviewed.commands].sort());
	const attributes = said('attribute');
	assert.ok(attributes.length >= 10, stdout);
	const noticed = attributes.filter((name) => canRunPrograms(`@[${name} x] def f := 1`));
	assert.deepEqual(noticed, [...reviewed.namingAttributes, ...reviewed.runningAttributes].sort());
});
