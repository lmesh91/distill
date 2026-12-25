/**
 * Starts the real app and uses it as an author would: no server, no account, and Lean on this computer.
 *
 * `npm test` starts what is in `dist`, and `DISTILL_APP=path/to/Distill npm test` a package. `SCREENSHOTS` is a
 * folder for pictures.
 */
import assert from 'node:assert/strict';
import { access, mkdtemp, readFile, rm, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { after, test, type TestContext } from 'node:test';
import { setTimeout } from 'node:timers/promises';
import { _electron, type ElectronApplication, type Page } from 'playwright-core';

const desktop = resolve(import.meta.dirname, '..');
const folder = await mkdtemp(join(tmpdir(), 'distill-app-test-'));
after(() => rm(folder, { recursive: true, force: true, maxRetries: 5 }));

const exists = (path: string) =>
	access(path).then(
		() => true,
		() => false
	);

/** Looks until it is so. The page allows no code from a string, so Playwright cannot wait in it. */
async function until(what: string, isSo: () => Promise<boolean>, timeout = 60_000) {
	for (const end = Date.now() + timeout; !(await isSo()); await setTimeout(50))
		assert.ok(Date.now() < end, `Waited in vain until ${what}`);
}

/** What the page tells tests about itself, as in the browser suites. */
interface Told {
	getHybridSource(): string;
	getStatus(): string;
	isCurrent(): boolean;
	getLeanViewStatus(): string;
}
const stateOf = (page: Page) =>
	page.evaluate(() => {
		const told = (window as unknown as { __distill?: Told }).__distill;
		return {
			source: told?.getHybridSource() ?? '',
			isSettled:
				told !== undefined &&
				told.isCurrent() &&
				['Done', 'Ready'].includes(told.getStatus()) &&
				told.getLeanViewStatus() !== 'checking'
		};
	});
const sourceOf = async (page: Page) => (await stateOf(page)).source;

/** Wait until Lean's answer is about the text as it is now. */
const settle = (page: Page) =>
	until('Lean has checked the document', async () => (await stateOf(page)).isSettled);

async function start(
	t: TestContext,
	data: string,
	env: Record<string, string> = {},
	args: string[] = []
) {
	const packaged = process.env.DISTILL_APP;
	const app = await _electron.launch({
		executablePath: packaged,
		args: [
			...(packaged ? [] : [desktop]),
			// Chromium has no sandbox of its own for root, which only a container uses.
			...(process.getuid?.() === 0 ? ['--no-sandbox'] : []),
			...args
		],
		env: { ...(process.env as Record<string, string>), DISTILL_DATA: join(folder, data), ...env }
	});
	const child = app.process();
	t.after(() => child.exitCode === null && child.kill('SIGKILL'));
	const page = await app.firstWindow();
	const errors: string[] = [];
	page.on('pageerror', (error) => errors.push(error.message));
	page.on('console', (message) => {
		if (message.type() === 'error') errors.push(message.text());
	});
	return {
		app,
		page,
		async close() {
			await app.close();
			assert.deepEqual(errors, [], 'The page threw exceptions');
		}
	};
}

const badge = (page: Page, text: string) =>
	page.locator('.toolbar-status', { hasText: text }).waitFor({ timeout: 60_000 });

async function picture(page: Page, name: string) {
	if (process.env.SCREENSHOTS)
		await page.screenshot({ path: join(process.env.SCREENSHOTS, `${name}.png`) });
}

/** Choose something in the menu of the window. */
const choose = (app: ElectronApplication, label: string) =>
	app.evaluate(({ Menu }, wanted) => {
		const items = Menu.getApplicationMenu()!.items.flatMap((item) => item.submenu?.items ?? []);
		items.find((item) => item.label === wanted)!.click();
	}, label);

/** Answer the dialogs of the system, which a test cannot click. Gives back what the person was asked. */
const answer = (app: ElectronApplication, path: string, button = 1) =>
	app.evaluate(
		({ dialog }, [filePath, response]) => {
			const asked: string[] = [];
			(globalThis as { asked?: string[] }).asked = asked;
			dialog.showOpenDialog = async () => ({ canceled: false, filePaths: [filePath] });
			dialog.showSaveDialog = async () => ({ canceled: false, filePath });
			dialog.showMessageBox = (async (_window: unknown, options: { message: string }) => {
				asked.push(options.message);
				return { response, checkboxChecked: false };
			}) as unknown as typeof dialog.showMessageBox;
		},
		[path, button] as const
	);
const askedOf = (app: ElectronApplication) =>
	app.evaluate(() => (globalThis as { asked?: string[] }).asked);

async function write(page: Page, lines: string[]) {
	await page.locator('select.sample-select').selectOption('blank');
	await settle(page);
	await page.locator('.english-editor .cm-content').click();
	await page.keyboard.press('ControlOrMeta+a');
	await page.keyboard.press('ArrowRight');
	for (const line of lines) {
		await page.keyboard.press('Enter');
		// The editor indents the next line by itself, and the test says how it wants it.
		await page.keyboard.press('Shift+Home');
		await page.keyboard.type(line);
	}
}

const proof = [
	'distill theorem parts of an intersection',
	'  Let A and B be sets.',
	'  Then A ∩ B ⊆ A.',
	'proof',
	'  Let x ∈ A ∩ B.',
	'  Then x ∈ A by the definition of intersection.'
];

test('someone writes a proof, Lean checks it, and it is still there the next time', async (t) => {
	const first = await start(t, 'author');
	const { page } = first;
	await page.locator('.english-editor .cm-content').waitFor();
	assert.equal(await page.getByText(/sign (in|up)/i).count(), 0);
	await badge(page, '✓ Verified');
	await picture(page, '1-start');

	await write(page, proof);
	await settle(page);
	assert.ok((await sourceOf(page)).includes(proof.join('\n')), await sourceOf(page));
	await badge(page, '✓ Verified');
	await picture(page, '2-typed-proof');
	await page.getByRole('button', { name: 'Split', exact: true }).click();
	await settle(page);
	await picture(page, '3-split');
	await page.getByRole('button', { name: 'Document', exact: true }).click();

	await page
		.locator('.english-editor .cm-line', { hasText: 'by the definition of intersection' })
		.click();
	await page.keyboard.press('End');
	await page.keyboard.press('Enter');
	await page.keyboard.press('Shift+Home');
	await page.keyboard.type('  Therefore, x ∈ C.');
	await settle(page);
	await badge(page, '✕');
	await picture(page, '4-mistake');
	const written = await sourceOf(page);
	await first.close();

	const second = await start(t, 'author');
	await settle(second.page);
	assert.equal(await sourceOf(second.page), written);
	await picture(second.page, '5-opened-again');
	await second.close();
});

test('a crash loses nothing that was on the page for two seconds', async (t) => {
	const first = await start(t, 'crash');
	await write(first.page, proof);
	await settle(first.page);
	const written = await sourceOf(first.page);
	await setTimeout(2_000);
	const closed = first.app.waitForEvent('close');
	first.app.process().kill('SIGKILL');
	await closed;
	const second = await start(t, 'crash');
	await settle(second.page);
	assert.equal(await sourceOf(second.page), written);
	await second.close();
});

test('a document is saved to a file, and saved there again', async (t) => {
	const { app, page, close } = await start(t, 'files');
	const path = join(folder, 'homework.lean');
	await write(page, proof);
	await answer(app, path);
	await choose(app, 'Save');
	await until('the file is there', () => exists(path));
	assert.equal(await readFile(path, 'utf8'), await sourceOf(page));

	// Not asked for a place again.
	await answer(app, join(folder, 'other.lean'), 0);
	await page.keyboard.type(' ');
	await page.keyboard.press('ControlOrMeta+s');
	const saved = await sourceOf(page);
	await until('the file is saved', async () => (await readFile(path, 'utf8')) === saved);
	assert.deepEqual(await askedOf(app), []);

	// Another program writes to the file, and the author does not want to lose that.
	await writeFile(path, '-- from elsewhere\n');
	await page.keyboard.press('ControlOrMeta+s');
	await until('the person is asked', async () => (await askedOf(app))?.length === 1);
	assert.deepEqual(await askedOf(app), ['homework.lean was changed by another program.']);
	assert.equal(await readFile(path, 'utf8'), '-- from elsewhere\n');
	await close();
});

/** A file that writes to another one as soon as Lean checks it. */
const program = (path: string) =>
	`import Distill\n\n#eval (IO.FS.writeFile ${JSON.stringify(path)} "" : IO Unit)\n\nexample : True := trivial\n`;

test('without a sandbox, a file from someone else runs only if the person says so', async (t) => {
	// Nothing is found on this path, and so no Bubblewrap.
	const { app, page, close } = await start(t, 'unconfined', {
		PATH: process.platform === 'linux' ? folder : process.env.PATH!
	});
	const [path, escaped] = [join(folder, 'unknown.lean'), join(folder, 'escaped')];
	await writeFile(path, program(escaped));
	await settle(page);
	const before = await sourceOf(page);
	await answer(app, path, 0);
	await choose(app, 'Open…');
	const isConfined = process.platform === 'darwin';
	if (!isConfined) {
		await until('the person is asked', async () => (await askedOf(app))?.length === 1);
		assert.deepEqual(await askedOf(app), ['Do you trust the author of unknown.lean?']);
		await settle(page);
		assert.equal(await sourceOf(page), before);
		assert.equal(await exists(escaped), false);
	}
	await close();
});

test(
	'with a sandbox, a program in a file cannot reach other files',
	{ skip: process.platform === 'win32' },
	async (t) => {
		const { app, page, close } = await start(t, 'confined');
		const [path, escaped] = [join(folder, 'program.lean'), join(folder, 'escaped')];
		await writeFile(path, program(escaped));
		await settle(page);
		await answer(app, path, 0);
		await choose(app, 'Open…');
		await setTimeout(500);
		if ((await askedOf(app))?.length) {
			await close();
			return t.skip('this computer has no sandbox that works');
		}
		await until('the file is open', async () => (await sourceOf(page)).includes('writeFile'));
		await settle(page);
		await badge(page, '✕');
		await picture(page, '6-program-is-stopped');
		assert.equal(await exists(escaped), false);
		await close();
	}
);

test('the page can only reach what it is given, and the app asks nothing of the network', async (t) => {
	const log = join(folder, 'network.json');
	const { app, page, close } = await start(t, 'page', {}, [`--log-net-log=${log}`]);
	await settle(page);
	const seen = await page.evaluate(() => ({
		require: typeof (globalThis as { require?: unknown }).require,
		process: typeof (globalThis as { process?: unknown }).process,
		bridge: Object.keys((globalThis as unknown as { distill: object }).distill).sort()
	}));
	assert.deepEqual(seen, {
		require: 'undefined',
		process: 'undefined',
		bridge: ['flush', 'onCommand', 'openFile', 'saveFile', 'startLean']
	});
	const url = page.url();
	await page.evaluate(() => {
		window.open('https://example.com');
		location.href = 'https://example.com';
	});
	await setTimeout(500);
	assert.equal(page.url(), url);
	assert.equal(app.windows().length, 1);
	await close();
	assert.deepEqual((await readFile(log, 'utf8')).match(/"url":"(https?|wss?):[^"]*"/g), null);
});
