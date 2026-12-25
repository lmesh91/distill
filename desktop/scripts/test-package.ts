/**
 * Runs the tests of the app against the package at `DISTILL_APP`, and writes down what has run, next to the packages.
 * `desktop.yaml` offers no package without that file. That no test failed is not enough: a test that cannot run on a
 * system is left out there, and these have to run everywhere.
 */
import { spawnSync } from 'node:child_process';
import { appendFileSync, rmSync, writeFileSync } from 'node:fs';
import { join, resolve } from 'node:path';

const everywhere = [
	'someone writes a proof, Lean checks it, and it is still there the next time',
	'a document is saved to a file, and saved there again',
	'text that cannot be kept is not lost without a word, neither at once nor when the window closes',
	'a save that takes long is finished before the app ends',
	'a document that takes too much memory or time is stopped, and the author goes on',
	'Lean can be started again, and a page that is loaded again has a Lean of its own',
	'the page can only reach what it is given, and the app asks nothing of the network',
	'every command and attribute of Distill has been looked at, and this version of Lean'
];
/** What each system does with a document that is not the author's own. */
const elsewhere: Partial<Record<NodeJS.Platform, string>> = {
	linux: 'with a sandbox, a program in a file cannot reach other files',
	darwin: 'with a sandbox, a program in a file cannot reach other files',
	win32: 'without a sandbox, a file is shown, and runs only if the person says so'
};

const app = process.env.DISTILL_APP;
if (!app) throw new Error('DISTILL_APP says which package to test');
const desktop = resolve(import.meta.dirname, '..');
const report = join(desktop, 'dist/packages', `tested-${process.platform}-${process.arch}.txt`);
rmSync(report, { force: true });

const { status, stdout } = spawnSync(
	process.execPath,
	['--test', '--test-reporter=tap', 'e2e/words.ts', 'e2e/app.ts'],
	{ cwd: desktop, encoding: 'utf8', stdio: ['ignore', 'pipe', 'inherit'], maxBuffer: 1e8 }
);
process.stdout.write(stdout);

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

const missing = [...everywhere, elsewhere[process.platform]].filter(
	(name) => name === undefined || !passed.includes(name)
);
if (status !== 0 || missing.length > 0) {
	console.error(`\n${text}`);
	for (const name of missing)
		console.error(`This has to pass before anybody gets the package: ${name}`);
	process.exit(1);
}
writeFileSync(report, `${text}\n`);
console.log(`\n${text}`);
