/** What the sandbox for Windows keeps a program from, and what it lets it do. The program is Node, which can try anything. */
import assert from 'node:assert/strict';
import { execFile, spawn } from 'node:child_process';
import { copyFile, mkdir, mkdtemp, readFile, rename, rm, writeFile } from 'node:fs/promises';
import { createServer, type AddressInfo } from 'node:net';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { after, before, test } from 'node:test';
import { setTimeout } from 'node:timers/promises';
import { promisify } from 'node:util';
import { buildConfine } from '../scripts/build-confine.ts';

const isWindows = process.platform === 'win32';
const only = { skip: !isWindows && 'this is for Windows' };
const run = promisify(execFile);

const folder = await mkdtemp(join(tmpdir(), 'confine test '));
after(() => rm(folder, { recursive: true, force: true, maxRetries: 10 }));
const confine = join(folder, 'confine.exe');
const [programs, scratch, outside] = ['programs', 'scratch', 'outside'].map((f) => join(folder, f));
const node = join(programs, 'node.exe');

before(async () => {
	for (const path of [programs, scratch, outside]) await mkdir(path);
	if (!isWindows) return;
	buildConfine(confine);
	await copyFile(process.execPath, node);
	await run(confine, ['allow', programs]);
});

const env = {
	SystemRoot: process.env.SystemRoot,
	LOCALAPPDATA: process.env.LOCALAPPDATA,
	TEMP: scratch,
	TMP: scratch
};
/** Run JavaScript in the sandbox. `tries` says what came out of each attempt. */
const inside = (code: string, args: string[] = [], options: string[] = []) =>
	run(confine, ['run', '--write', scratch, ...options, '--', node, '-e', code, ...args], {
		env,
		// Windows does not start a program from a folder that it may not see, and neither the sandbox another one.
		cwd: scratch,
		timeout: 60_000
	});
const tries = `
	const result = async (f) => { try { await f(); return 'done'; } catch (e) { return e.code ?? String(e); } };
	const fs = require('node:fs'), net = require('node:net'), { spawnSync } = require('node:child_process');
	const connect = (port, host) => new Promise((resolve, reject) => {
		const socket = net.connect({ port, host, timeout: 5000 }, () => resolve(socket.destroy()));
		socket.on('error', reject).on('timeout', () => reject({ code: 'timeout' }));
	});`;

test('arguments, streams and the exit code are passed on', only, async () => {
	const args = [
		'',
		'a b',
		'"',
		'a\\',
		'a b\\',
		'\\"',
		'C:\\x y\\',
		'α ∈ ℕ',
		'--',
		'%PATH%',
		'^&|<>',
		'\\\\"\\\\'
	];
	const { stdout } = await inside('console.log(JSON.stringify(process.argv.slice(1)))', args);
	assert.deepEqual(JSON.parse(stdout), args);
	await assert.rejects(inside('process.exit(7)'), { code: 7 });

	const echo =
		"process.stdin.on('data', d => process.stdout.write(d)).on('end', () => console.error('end'))";
	const child = spawn(confine, ['run', '--', node, '-e', echo], {
		env
	});
	let [out, error] = ['', ''];
	child.stdout.on('data', (d) => (out += d));
	child.stderr.on('data', (d) => (error += d));
	child.stdin.end('x'.repeat(300_000));
	const code = await new Promise((resolve) => child.on('close', resolve));
	assert.deepEqual([code, out.length, error.trim()], [0, 300_000, 'end']);
});

test('nothing outside can be read, changed or listed, and there is no network', only, async (t) => {
	const secret = join(outside, 'secret.txt');
	await writeFile(secret, 'secret');
	const server = createServer((socket) => socket.end()).listen(0, '127.0.0.1');
	t.after(() => server.close());
	await new Promise((resolve) => server.on('listening', resolve));
	const { port } = server.address() as AddressInfo;
	const program = join(programs, 'program.txt');
	await writeFile(program, '');
	const code = `${tries}
	(async () => {
		const [secret, outside, scratch, home, port, program] = process.argv.slice(1);
		const inner = "require('node:fs').readFileSync(process.argv[1])";
		// Without pipes of its own, which Node cannot make in there.
		const start = (...args) => {
			const { status, signal, error } = spawnSync(process.execPath, args, { stdio: 'inherit', timeout: 30000 });
			return status === 0 ? 'done' : String(error ?? signal ?? status);
		};
		console.log(JSON.stringify({
			start: start('-e', '0'),
			own: await result(() => { fs.writeFileSync(scratch + '/own', 'x'); fs.readFileSync(scratch + '/own'); fs.unlinkSync(scratch + '/own'); }),
			read: await result(() => fs.readFileSync(secret)),
			started: start('-e', inner, secret),
			change: await result(() => fs.appendFileSync(secret, 'x')),
			create: await result(() => fs.writeFileSync(outside + '/new.txt', '')),
			list: await result(() => fs.readdirSync(outside)),
			home: await result(() => fs.readdirSync(home)),
			program: await result(() => fs.appendFileSync(program, 'x')),
			link: await result(() => { fs.linkSync(secret, scratch + '/link'); fs.readFileSync(scratch + '/link'); }),
			here: await result(() => connect(+port, '127.0.0.1')),
			network: await result(() => connect(443, '1.1.1.1')),
			remove: await result(() => fs.unlinkSync(secret))
		}));
		process.exit();
	})()`;
	const args = [secret, outside, scratch, process.env.USERPROFILE!, String(port), program];
	const { network: _, ...free } = JSON.parse(
		(await run(process.execPath, ['-e', code, ...args])).stdout
	);
	for (const [what, came] of Object.entries(free))
		assert.equal(came, 'done', `Without the sandbox, ${what} works, or this would say nothing`);
	await rm(join(scratch, 'link'));
	await writeFile(secret, 'secret');
	const { stdout } = await inside(code, args);
	const { start, own, ...refused } = JSON.parse(stdout);
	assert.deepEqual([start, own], ['done', 'done'], stdout);
	for (const [what, came] of Object.entries(refused))
		assert.notEqual(came, 'done', `${what}: ${stdout}`);
	assert.equal(await readFile(secret, 'utf8'), 'secret');
});

test('a program and what it has started end with the sandbox', only, async (t) => {
	const code = `const { spawn } = require('node:child_process');
		const child = spawn(process.execPath, ['-e', 'setInterval(() => {}, 1000)'], { detached: true, stdio: 'inherit' });
		child.on('error', console.error).unref();
		console.log(process.pid, child.pid);
		setInterval(() => {}, 1000)`;
	const isThere = (id: number) => {
		try {
			return process.kill(id, 0);
		} catch {
			return false;
		}
	};
	const child = spawn(confine, ['run', '--write', scratch, '--', node, '-e', code], {
		env,
		cwd: scratch
	});
	t.after(() => child.kill());
	child.stderr.on('data', (d) => t.diagnostic(String(d)));
	const text = await new Promise<Buffer>((resolve) => child.stdout.once('data', resolve));
	const ids = text.toString().trim().split(' ').map(Number);
	assert.deepEqual(ids.map(isThere), [true, true]);
	child.kill();
	for (let i = 0; i < 50 && ids.some(isThere); i++) await setTimeout(100);
	assert.deepEqual(ids.map(isThere), [false, false]);
	// Also what is left when the program itself is over.
	const { stdout } = await inside(code.replace(/setInterval\(\(\) => \{\}, 1000\)$/, ''));
	const left = Number(stdout.trim().split(' ')[1]);
	for (let i = 0; i < 50 && isThere(left); i++) await setTimeout(100);
	assert.equal(isThere(left), false);
});

test('all processes together have one limit for memory', only, async () => {
	const take =
		'const all = []; for (let i = 0; i < +process.argv[1]; i++) all.push(Buffer.alloc(10_000_000, 1)); console.log("done")';
	const limit = ['--memory', '400'];
	assert.equal((await inside(take, ['60'])).stdout.trim(), 'done');
	assert.equal((await inside(take, ['1'], limit)).stdout.trim(), 'done');
	await assert.rejects(inside(take, ['60'], limit));
});

test('a folder is allowed once, with what comes into it later, or again', only, async () => {
	const read = "console.log(require('node:fs').readFileSync(process.argv[1], 'utf8'))";
	const later = join(programs, 'later.txt');
	await writeFile(later, 'later');
	assert.equal((await inside(read, [later])).stdout.trim(), 'later');
	// A file that is moved keeps what it says of itself.
	const moved = join(programs, 'moved.txt');
	await writeFile(join(outside, 'moved.txt'), 'moved');
	await rename(join(outside, 'moved.txt'), moved);
	await assert.rejects(inside(read, [moved]));
	await run(confine, ['allow', programs]);
	await assert.rejects(inside(read, [moved]));
	await run(confine, ['allow', '--again', programs]);
	assert.equal((await inside(read, [moved])).stdout.trim(), 'moved');
	await run(confine, ['allow', programs]);
	assert.equal((await inside(read, [later])).stdout.trim(), 'later');
});

test('nothing runs if something is wrong', only, async () => {
	const wrong = [
		['run', '--', join(programs, 'missing.exe')],
		['run', '--write', join(folder, 'missing'), '--', node, '-e', 'console.log(1)'],
		['run', '--memory', '10x', '--', node, '-e', 'console.log(1)'],
		['run', '--read', programs, '--', node, '-e', 'console.log(1)'],
		['run', node, '-e', 'console.log(1)'],
		['allow', join(folder, 'missing')],
		['allow'],
		[]
	];
	for (const args of wrong)
		await assert.rejects(
			run(confine, args),
			(error: { code: number; stdout: string }) => error.code === 125 && error.stdout === '',
			args.join(' ')
		);
});
