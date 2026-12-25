/**
 * Runs the tests of the app against the package at `DISTILL_APP`, and writes down what has run, next to the packages.
 * `desktop.yaml` offers no package without that file. That no test failed is not enough: a test that cannot run on a
 * system is left out there, and these have to run everywhere.
 */
import { spawn } from 'node:child_process';
import { appendFileSync, rmSync, writeFileSync } from 'node:fs';
import { join, resolve } from 'node:path';

const everywhere = [
	'Lean checks a document of Distill in the sandbox',
	'someone writes a proof, Lean checks it, and it is still there the next time',
	'a document is saved to a file, and saved there again',
	'text that cannot be kept is not lost without a word, neither at once nor when the window closes',
	'a save that takes long is finished before the app ends',
	'a document that takes too much memory or time is stopped, and the author goes on',
	'Lean can be started again, and a page that is loaded again has a Lean of its own',
	'the page can only reach what it is given, and the app asks nothing of the network',
	'every command and attribute of Distill has been looked at, and this version of Lean',
	'with a sandbox, a program in a file cannot reach other files'
];

const app = process.env.DISTILL_APP;
if (!app) throw new Error('DISTILL_APP says which package to test');
const desktop = resolve(import.meta.dirname, '..');
const report = join(desktop, 'dist/packages', `tested-${process.platform}-${process.arch}.txt`);
rmSync(report, { force: true });

// What a test says is seen at once, so that it is known which one does not end. Lean by itself comes first: without it,
// all of the others fail.
let stdout = '';
let status: number | null = 0;
for (const file of ['e2e/lean.ts', 'e2e/words.ts', 'e2e/app.ts']) {
	const tests = spawn(
		process.execPath,
		['--test', '--test-reporter=tap', '--test-timeout=300000', '--test-force-exit', file],
		{ cwd: desktop, stdio: ['ignore', 'pipe', 'inherit'] }
	);
	tests.stdout.setEncoding('utf8').on('data', (text: string) => {
		stdout += text;
		process.stdout.write(text);
	});
	status = (await new Promise<number | null>((resolve) => tests.on('close', resolve))) || status;
}

const results = [...stdout.matchAll(/^(ok|not ok) \d+ - (.*?)(?: # SKIP ?(.*))?$/gm)].map(
	([, result, name, reason]) => ({
		name,
		reason,
		hasPassed: result === 'ok' && reason === undefined
	})
);
const passed = results.filter(({ hasPassed }) => hasPassed).map(({ name }) => name);
const left = results.filter(({ reason }) => reason !== undefined);
const text = [
	`${process.platform} ${process.arch}: ${passed.length} of ${results.length} tests passed`,
	...left.map(({ name, reason }) => `Not on this system: ${name} (${reason})`)
].join('\n');
if (process.env.GITHUB_STEP_SUMMARY)
	appendFileSync(process.env.GITHUB_STEP_SUMMARY, `${text.replaceAll('\n', '\n- ')}\n`);

const missing = everywhere.filter((name) => !passed.includes(name));
if (status !== 0 || missing.length > 0) {
	console.error(`\n${text}`);
	for (const name of missing)
		console.error(`This has to pass before anybody gets the package: ${name}`);
	process.exit(1);
}
writeFileSync(report, `${text}\n`);
console.log(`\n${text}`);
