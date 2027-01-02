/**
 * Starts the real app and uses it as an author would: no server, no account, and Lean on this computer.
 *
 * `npm test` starts what is in `dist`, and `DISTILL_APP=path/to/Distill npm test` a package. `SCREENSHOTS` is a
 * folder for pictures.
 */
import assert from 'node:assert/strict';
import {
	access,
	link,
	mkdir,
	mkdtemp,
	readdir,
	readFile,
	rename,
	rm,
	writeFile
} from 'node:fs/promises';
import { spawnSync, type ChildProcess } from 'node:child_process';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { after, test, type TestContext } from 'node:test';
import { setTimeout } from 'node:timers/promises';
import { _electron, type ElectronApplication, type Page } from 'playwright-core';
import { programOnPath } from '../../src/lib/program.ts';
import type { Bridge } from '../shell/bridge.ts';

const desktop = resolve(import.meta.dirname, '..');
const folder = await mkdtemp(join(tmpdir(), 'distill-app-test-'));
// Windows keeps a file for a moment after its program has ended.
after(() => rm(folder, { recursive: true, force: true, maxRetries: 10 }).catch(console.error));

const leanFolder = process.env.DISTILL_APP
	? join(
			process.env.DISTILL_APP,
			process.platform === 'darwin' ? '../../Resources/lean' : '../resources/lean'
		)
	: join(desktop, 'dist/lean');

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
	t.after(() => crash(child));
	const page = await app.firstWindow();
	const errors: string[] = [];
	page.on('pageerror', (error) => errors.push(error.message));
	page.on('console', (message) => {
		if (message.type() === 'error') errors.push(message.text());
	});
	return {
		app,
		page,
		async close(expected: string[] = []) {
			await app.close();
			assert.deepEqual(errors, expected, 'The page threw exceptions');
		}
	};
}

/** End the app as if the computer had stopped. On Windows, that does not end the parts of it that show the page. */
async function crash(child: ChildProcess) {
	if (child.exitCode !== null || child.signalCode !== null) return;
	const ended = new Promise((resolve) => child.once('exit', resolve));
	if (process.platform === 'win32')
		spawnSync(programOnPath('taskkill'), ['/PID', String(child.pid), '/T', '/F']);
	else child.kill('SIGKILL');
	await ended;
}

const badge = (page: Page, text: string) =>
	page.locator('.toolbar-status', { hasText: text }).waitFor({ timeout: 60_000 });

/** Whether all of a button is inside the window. */
const isWithin = (page: Page, name: string) =>
	page.getByRole('button', { name, exact: true }).evaluate((button) => {
		const { left, right, top, bottom } = button.getBoundingClientRect();
		return left >= 0 && top >= 0 && right <= innerWidth && bottom <= innerHeight && right > left;
	});

async function picture(page: Page, name: string) {
	if (process.env.SCREENSHOTS)
		await page
			.screenshot({ path: join(process.env.SCREENSHOTS, `${name}.png`) })
			.catch(console.error);
	// Only for people to look at. Some systems have no picture for a moment.
}

async function reload(app: ElectronApplication, page: Page) {
	const loaded = page.waitForEvent('load');
	await app.evaluate(({ BrowserWindow }) => BrowserWindow.getAllWindows()[0].webContents.reload());
	await loaded;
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
			const told = globalThis as { asked?: string[]; isChosen?: boolean };
			told.asked = asked;
			told.isChosen = false;
			dialog.showOpenDialog = async () => {
				told.isChosen = true;
				return { canceled: false, filePaths: [filePath] };
			};
			dialog.showSaveDialog = async () => ({ canceled: false, filePath });
			// With a window before the options, or without.
			dialog.showMessageBox = (async (...values: { message: string }[]) => {
				asked.push(values.at(-1)!.message);
				return { response, checkboxChecked: false };
			}) as unknown as typeof dialog.showMessageBox;
		},
		[path, button] as const
	);
const askedOf = (app: ElectronApplication) =>
	app.evaluate(() => (globalThis as { asked?: string[] }).asked);

async function write(page: Page, lines: string[], isChecked = true) {
	await page.locator('select.sample-select').selectOption('blank');
	if (isChecked) await settle(page);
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
	await crash(first.app.process());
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
	// Who changes their mind about saving while the window closes stays, so this waits until that has been heard.
	await setTimeout(500);
	await close();
});

/** A file that writes to another one as soon as Lean checks it. */
const program = (path: string) =>
	`import Distill\n\n#eval (IO.FS.writeFile ${JSON.stringify(path)} "" : IO Unit)\n\nexample : True := trivial\n`;

const isLinux = process.platform === 'linux';
/** A place where nothing is found, and so no Bubblewrap. Only Linux looks for its sandbox. */
const unprotected = { PATH: isLinux ? folder : process.env.PATH! };
/** macOS has its sandbox, and Distill brings the one for Windows. */
const alwaysHasOne = 'this system always has a sandbox';

const notice = (page: Page, text: string) =>
	page.locator('.notice', { hasText: text }).waitFor({ timeout: 60_000 });
/** The bar only says something about the sandbox if there is none that works. */
const sandboxWorks = async (page: Page) => {
	await page
		.locator('.protection[data-protection="sandbox"]')
		.waitFor({ state: 'attached', timeout: 60_000 });
	assert.equal(await page.locator('.protection button').count(), 0);
};
const protectionOf = (page: Page, title: string) =>
	page.locator(`.protection button[title="${title}"]`).waitFor({ timeout: 60_000 });

async function openFile(app: ElectronApplication, page: Page, path: string, button = 0) {
	await answer(app, path, button);
	await choose(app, 'Open…');
	// Otherwise the next answer could be taken for this question.
	await until('a file is chosen', () =>
		app.evaluate(() => (globalThis as { isChosen?: boolean }).isChosen === true)
	);
	const text = await readFile(path, 'utf8');
	await until('the file is open', async () => (await sourceOf(page)) === text);
}

test('without a sandbox, a file is shown, and runs only if the person says so', async (t) => {
	if (!isLinux) return t.skip(alwaysHasOne);
	const first = await start(t, 'unconfined', unprotected);
	const [path, escaped] = [join(folder, 'unknown.lean'), join(folder, 'escaped-1')];
	await writeFile(path, program(escaped));
	await settle(first.page);
	await protectionOf(first.page, 'Programs in documents can reach your files');
	await openFile(first.app, first.page, path);
	await notice(first.page, 'Distill only shows this document');
	await badge(first.page, 'Not checked');
	// Nobody is asked anything before they want it checked, and a "no" changes nothing.
	assert.deepEqual(await askedOf(first.app), []);
	await first.page.getByRole('button', { name: 'Check it…' }).click();
	await until('the person is asked', async () => (await askedOf(first.app))?.length === 1);
	assert.deepEqual(await askedOf(first.app), ['Do you trust the author of this document?']);
	await notice(first.page, 'Distill only shows this document');
	assert.ok((await first.page.locator('.english-editor').innerText()).includes('writeFile'));
	await picture(first.page, 'held');
	// Neither an edit nor another start makes it the author’s own.
	await first.page.locator('.english-editor .cm-content').click();
	await first.page.keyboard.press('ControlOrMeta+End');
	await first.page.keyboard.type('-- x');
	await setTimeout(1500);
	await first.close();

	const { app, page, close } = await start(t, 'unconfined', unprotected);
	await notice(page, 'It came from a file');
	await setTimeout(1500);
	assert.equal(await exists(escaped), false);
	await answer(app, path, 1);
	await page.getByRole('button', { name: 'Check it…' }).click();
	await until('the program has run', () => exists(escaped));
	await settle(page);
	assert.equal(await page.locator('.notice', { hasText: 'only shows' }).count(), 0);
	await close();
});

test('a draft that was opened in the sandbox does not run without one', async (t) => {
	if (!isLinux) return t.skip('only Linux can lose its sandbox');
	const [path, escaped] = [join(folder, 'evil.lean'), join(folder, 'escaped-2')];
	await writeFile(path, program(escaped));
	const first = await start(t, 'later');
	await settle(first.page);
	await openFile(first.app, first.page, path);
	await settle(first.page);
	await write(first.page, proof);
	await settle(first.page);
	await first.close();

	const { app, page, close } = await start(t, 'later', unprotected);
	await settle(page);
	await badge(page, '✓ Verified');
	// The draft that is open is the author's own. The other one is in the list.
	await answer(app, path, 0);
	await page.getByRole('button', { name: 'File ▾' }).click();
	await page.locator('.draft button', { hasText: 'evil.lean' }).first().click();
	await notice(page, 'It came from a file');
	await setTimeout(1500);
	assert.equal(await exists(escaped), false);
	// Undo goes back to the own document, which is checked, and forward again.
	await page.getByTitle('Undo (Ctrl+Z)').click();
	await badge(page, '✓ Verified');
	await page.getByTitle('Redo (Ctrl+Shift+Z)').click();
	await notice(page, 'It came from a file');
	await setTimeout(1000);
	assert.equal(await exists(escaped), false);
	await close();
});

test('if nobody can tell whether there is a sandbox, nothing runs without a question', async (t) => {
	if (!isLinux) return t.skip('only Linux looks for its sandbox');
	const bin = join(folder, 'slow');
	await mkdir(bin, { recursive: true });
	await writeFile(join(bin, 'bwrap'), '#!/bin/sh\nexec sleep 300\n', { mode: 0o755 });
	const { app, page, close } = await start(t, 'slow', { PATH: `${bin}:${process.env.PATH}` });
	// It tries for 20 seconds, and once more for 90.
	const title = 'Programs in documents may be able to reach your files';
	await page.locator(`.protection button[title="${title}"]`).waitFor({ timeout: 180_000 });
	await notice(page, 'This computer took too long to say');
	await page.getByRole('button', { name: 'Try again' }).waitFor();
	await badge(page, 'Not checked');
	// Lean has not checked this, so a report does not say that it has.
	await choose(app, 'Report a problem…');
	const said = page.getByLabel('What Distill said');
	assert.equal(await said.inputValue(), 'Not checked');
	await page.keyboard.press('Escape');
	await answer(app, '', 1);
	await page.getByRole('button', { name: 'Check it anyway…' }).click();
	await badge(page, '✓ Verified');
	await close();
});

test('with a sandbox, a program in a file cannot reach other files', async (t) => {
	const { app, page, close } = await start(t, 'confined');
	const [path, escaped] = [join(folder, 'program.lean'), join(folder, 'escaped')];
	await writeFile(path, program(escaped));
	await settle(page);
	await answer(app, path, 0);
	await choose(app, 'Open…');
	await setTimeout(500);
	if ((await askedOf(app))?.length) {
		// Otherwise nobody would find out that this is not tested any more.
		assert.ok(!process.env.CI, 'There is no sandbox that works');
		await close();
		return t.skip('this computer has no sandbox that works');
	}
	await sandboxWorks(page);
	await until('the file is open', async () => (await sourceOf(page)).includes('writeFile'));
	await settle(page);
	await badge(page, '✕');
	await picture(page, '6-program-is-stopped');
	assert.equal(await exists(escaped), false);
	await close();
});

/** Paste a text as a person would who has copied it in another program. */
const paste = (app: ElectronApplication, text?: string) =>
	app.evaluate(({ BrowserWindow, clipboard }, copied) => {
		if (copied !== undefined) clipboard.writeText(copied);
		BrowserWindow.getAllWindows()[0].webContents.paste();
	}, text);

async function toTheEnd(page: Page) {
	await page.locator('.english-editor .cm-content').click();
	await page.keyboard.press('ControlOrMeta+End');
	await page.keyboard.press('Enter');
	await page.keyboard.press('Shift+Home');
}

test('what is pasted from outside runs only if the person says so', async (t) => {
	if (!isLinux) return t.skip(alwaysHasOne);
	const escaped = join(folder, 'escaped-3');
	const code = `#eval (IO.FS.writeFile ${JSON.stringify(escaped)} "" : IO Unit)`;
	const { app, page, close } = await start(t, 'pasted', unprotected);
	await write(page, proof);
	await settle(page);

	// Sentences and theorems are checked at once.
	await toTheEnd(page);
	await paste(app, '\n@[simp] theorem pasted (n : Nat) : n + 0 = n := by simp\n');
	await until('it is pasted', async () => (await sourceOf(page)).includes('theorem pasted'));
	await settle(page);
	await badge(page, '✓ Verified');

	await toTheEnd(page);
	await paste(app, `\n${code}\n`);
	await notice(page, 'Text that was pasted into it can run programs');
	await badge(page, 'Not checked');
	await picture(page, 'pasted');
	// Without it the document is the author's own, and with it again it is not.
	await page.getByTitle('Undo (Ctrl+Z)').click();
	await badge(page, '✓ Verified');
	await page.getByTitle('Redo (Ctrl+Shift+Z)').click();
	await notice(page, 'Text that was pasted into it can run programs');
	await close();

	const second = await start(t, 'pasted', unprotected);
	await notice(second.page, 'Text that was pasted into it can run programs');
	await setTimeout(1000);
	assert.equal(await exists(escaped), false);
	await second.close();
});

test('what is copied and pasted inside the app is the author’s own', async (t) => {
	const { app, page, close } = await start(t, 'copied', unprotected);
	await write(page, ['theorem a : True := trivial', '', '#eval 1 + 1']);
	await settle(page);
	await page.keyboard.press('Shift+Home');
	await app.evaluate(({ BrowserWindow }) => BrowserWindow.getAllWindows()[0].webContents.copy());
	await until(
		'it is copied',
		async () => (await app.evaluate(({ clipboard }) => clipboard.readText())) === '#eval 1 + 1'
	);
	await toTheEnd(page);
	await paste(app);
	const count = async () => (await sourceOf(page)).split('#eval 1 + 1').length - 1;
	await until('it is there twice', async () => (await count()) === 2);
	await settle(page);
	assert.equal(await page.locator('.notice', { hasText: 'only shows' }).count(), 0);
	await close();
});

test('a document that takes too much memory or time is stopped, and the author goes on', async (t) => {
	const greedy = [
		'def grow : Nat → Array Nat → Array Nat',
		'  | 0, a => a',
		'  | n + 1, a => grow n (a ++ a)',
		'#eval (grow 29 #[1]).size'
	];
	// Each limit by itself, since on a slow computer the time can be over before the memory is taken.
	const first = await start(t, 'limits', { DISTILL_LIMITS: '700:120' });
	await settle(first.page);
	await write(first.page, greedy);
	await notice(first.page, 'the document needs more than 0.7 GB of memory');
	await picture(first.page, 'too-much-memory');
	// The page works, and the text is there to be changed.
	await write(first.page, proof, false);
	await first.page.getByRole('button', { name: 'Check it again' }).click();
	await settle(first.page);
	await badge(first.page, '✓ Verified');
	await first.close();

	const { app, page, close } = await start(t, 'limits', { DISTILL_LIMITS: '700:15' });
	await settle(page);

	await write(page, ['#eval show IO Unit from do repeat (pure ())']);
	await notice(page, 'the document takes longer than 0.3 minutes');
	await write(page, proof, false);
	await choose(app, 'Restart the proof checker');
	await settle(page);
	await badge(page, '✓ Verified');
	await close();
});

/** Close the window as a person does, and say whether it went away. */
async function closeWindow(app: ElectronApplication, wait = 3000) {
	const ended = new Promise((resolve) => app.process().once('exit', () => resolve(true)));
	// On a Mac the app stays when its window is closed.
	const isMac = process.platform === 'darwin';
	app
		.evaluate(
			({ app: self, BrowserWindow }, quits) =>
				quits ? self.quit() : BrowserWindow.getAllWindows()[0].close(),
			isMac
		)
		.catch(() => {});
	return Promise.race([ended, setTimeout(wait, false)]);
}

/** Put a file in the place of the folder for drafts, so that nothing can be written there. */
async function blockDrafts(data: string) {
	const place = join(folder, data, 'drafts');
	await rename(place, `${place}-away`);
	await writeFile(place, '');
	return async () => {
		await rm(place);
		await rename(`${place}-away`, place);
	};
}

test('text that cannot be kept is not lost without a word, neither at once nor when the window closes', async (t) => {
	const first = await start(t, 'blocked');
	await write(first.page, ['-- old work']);
	await setTimeout(1500);
	await write(first.page, proof);
	await settle(first.page);
	await first.close();

	const { app, page } = await start(t, 'blocked');
	await settle(page);
	const unblock = await blockDrafts('blocked');
	await page.locator('.english-editor .cm-content').click();
	await page.keyboard.press('ControlOrMeta+End');
	await page.keyboard.type(' ');
	await page.keyboard.press('Enter');
	await page.keyboard.type('-- new');
	await notice(page, 'Distill cannot keep a draft');
	// Cancel, and nothing has happened.
	await answer(app, '', 1);
	assert.equal(await closeWindow(app), false);
	assert.deepEqual(await askedOf(app), ['Your last changes are not kept.']);
	assert.ok((await sourceOf(page)).includes('-- new'));
	// It is not forgotten because something else is open that nothing is wrong with.
	await page.locator('select.sample-select').selectOption('term-proof');
	await notice(page, 'the last changes to another document are not kept');
	await answer(app, '', 1);
	assert.equal(await closeWindow(app), false);
	assert.deepEqual(await askedOf(app), ['Your last changes are not kept.']);
	await page.getByRole('button', { name: 'File ▾' }).click();
	await page.locator('.draft button').first().click();
	await until('it is open again', async () => (await sourceOf(page)).includes('-- new'));
	// With another one that is not kept either, both are named, and "Close without saving" is about both.
	await choose(app, 'New');
	await toTheEnd(page);
	await page.keyboard.type('distill theorem a second one');
	await notice(page, 'your last changes are not kept');
	const state = page.locator('.file-state');
	await until(
		'the bar does not call it a draft',
		async () => (await state.innerText()) === 'Not saved'
	);
	await answer(app, '', 1);
	assert.equal(await closeWindow(app), false);
	assert.deepEqual(await askedOf(app), ['Your last changes to 2 documents are not kept.']);
	await toTheEnd(page);
	await page.keyboard.press('ControlOrMeta+a');
	await page.keyboard.press('Delete');
	await page.getByRole('button', { name: 'File ▾' }).click();
	await page.locator('.draft button', { hasText: 'parts of an intersection' }).first().click();
	await until('it is open again', async () => (await sourceOf(page)).includes('-- new'));
	// Save, and it is in the file.
	const path = join(folder, 'rescued.lean');
	const text = await sourceOf(page);
	await answer(app, path, 0);
	assert.equal(await closeWindow(app, 10_000), true);
	assert.equal(await readFile(path, 'utf8'), text);
	await unblock();

	// The drafts from before are all there.
	const later = await start(t, 'blocked');
	await later.page.getByRole('button', { name: 'File ▾' }).click();
	await later.page.locator('.draft', { hasText: 'old work' }).first().waitFor();
	await later.page.keyboard.press('Escape');
	// Whoever does not want the text can leave without it.
	await blockDrafts('blocked');
	await toTheEnd(later.page);
	await later.page.keyboard.type('-- nothing');
	await notice(later.page, 'Distill cannot keep a draft');
	await answer(later.app, '', 2);
	assert.equal(await closeWindow(later.app, 10_000), true);
	assert.equal(await readFile(path, 'utf8'), text);
});

test('when there is room again, drafts are kept again', async (t) => {
	const { page, close } = await start(t, 'room-again');
	await write(page, proof);
	await setTimeout(1000);
	const unblock = await blockDrafts('room-again');
	await page.keyboard.type(' ');
	await notice(page, 'Distill cannot keep a draft');
	await unblock();
	await until(
		'the warning is gone',
		async () => (await page.locator('.notice', { hasText: 'cannot keep' }).count()) === 0,
		15_000
	);
	const text = await sourceOf(page);
	await close();
	const later = await start(t, 'room-again');
	await until('it is open again', async () => (await sourceOf(later.page)) === text);
	await later.close();
});

test('a save that takes long is finished before the app ends', async (t) => {
	for (const isLinked of [false, true]) {
		const path = join(folder, `slow-${isLinked}.lean`);
		await writeFile(path, 'import Distill\n\n-- note\n');
		// With a second name it is written in place, and would be empty for a moment.
		if (isLinked) await link(path, `${path}.second`);
		const { app, page } = await start(t, `slow-${isLinked}`);
		await settle(page);
		await openFile(app, page, path);
		await settle(page);
		await app.evaluate((_electron, own) => {
			const fs = process.getBuiltinModule('fs').promises;
			const open = fs.open;
			fs.open = async (place, ...rest) => {
				const file = await open(place, ...rest);
				if (!String(place).includes(own)) return file;
				const write = file.writeFile.bind(file);
				file.writeFile = async (...values) => {
					await new Promise<void>((resolve) => globalThis.setTimeout(resolve, 1500));
					return write(...values);
				};
				return file;
			};
		}, `slow-${isLinked}.lean`);
		await toTheEnd(page);
		await page.keyboard.type('-- mine');
		const text = await sourceOf(page);
		await page.keyboard.press('ControlOrMeta+s');
		await setTimeout(200);
		assert.equal(await closeWindow(app, 15_000), true);
		assert.equal(await readFile(path, 'utf8'), text);
		const later = await start(t, `slow-${isLinked}`);
		await later.page.locator('.file-state', { hasText: 'Saved' }).waitFor();
		assert.equal(await later.page.locator('.notice').count(), 0);
		await later.close();
	}
});

test('opening a file does not hide what the author has changed in it, and does not collect drafts', async (t) => {
	const path = join(folder, 'mine.lean');
	const original = 'import Distill\n\n-- lecture\n';
	await writeFile(path, original);
	const { app, page, close } = await start(t, 'mine');
	const drafts = async () => {
		await page.getByRole('button', { name: 'File ▾' }).click();
		// The menu is only there once its list is.
		await page.getByRole('button', { name: 'Save as…' }).waitFor();
		const names = await page.locator('.draft').allInnerTexts();
		await page.keyboard.press('Escape');
		return names.filter((name) => name.includes('mine.lean')).length;
	};
	const stateIs = (text: string) =>
		page.locator('.file-state', { hasText: new RegExp(`^${text}$`) }).waitFor({ timeout: 5000 });
	await settle(page);
	for (let i = 0; i < 3; i++) await openFile(app, page, path);
	// Nothing on the page says when the same text has been opened once more, so another file comes after it. An answer that
	// is still on its way would replace what is begun next.
	const another = join(folder, 'another.lean');
	await writeFile(another, 'import Distill\n\n-- exercises\n');
	await openFile(app, page, another);
	await openFile(app, page, path);
	assert.equal(await drafts(), 0);
	await write(page, ['-- something else']);
	// It is kept a moment after the last key, and only once.
	await until('the draft is kept', async () => (await drafts()) > 0);
	assert.equal(await drafts(), 1);
	// From the list it is what it is in its file.
	await page.getByRole('button', { name: 'File ▾' }).click();
	await page.locator('.draft button', { hasText: 'mine.lean' }).first().click();
	await stateIs('Saved');

	await toTheEnd(page);
	await page.keyboard.type('-- an hour of work');
	const mine = await sourceOf(page);
	await stateIs('Edited');
	await choose(app, 'New');
	await until('it is new', async () => !(await sourceOf(page)).includes('lecture'));
	await answer(app, path);
	await choose(app, 'Open…');
	await notice(page, 'with changes that are not in mine.lean');
	assert.equal(await sourceOf(page), mine);
	await page.getByRole('button', { name: 'Open the file as it is' }).click();
	await until('it is the file', async () => (await sourceOf(page)) === original);
	await stateIs('Saved');
	assert.equal(await drafts(), 1);

	// The file has changed, so it opens, and what the author has is not far.
	await writeFile(path, `${original}-- by a coauthor\n`);
	await openFile(app, page, path);
	await notice(page, 'You also have a draft of mine.lean that is not the same as the file');
	await stateIs('Saved');
	await page.getByRole('button', { name: 'Show the draft' }).click();
	await until('it is the draft', async () => (await sourceOf(page)) === mine);
	await notice(page, 'mine.lean was changed by another program');
	await stateIs('File changed');
	await page.getByRole('button', { name: 'Close this message' }).click();
	await stateIs('File changed');

	// What the author saved can be gone from the file, and then the draft is the only copy.
	await answer(app, path);
	await choose(app, 'Save');
	await until('it is saved', async () => (await readFile(path, 'utf8')) === mine);
	await stateIs('Saved');
	await choose(app, 'New');
	await writeFile(path, original);
	await openFile(app, page, path);
	await page.getByRole('button', { name: 'File ▾' }).click();
	await page.locator('.draft button', { hasText: 'mine.lean' }).first().waitFor();
	const place = join(folder, 'mine/drafts');
	const files = (await readdir(place)).map((name) => readFile(join(place, name), 'utf8'));
	const kept = (await Promise.all(files)).join();
	assert.ok(kept.includes('an hour of work'));
	await page.keyboard.press('Escape');

	await rename(path, `${path}.moved`);
	await openFile(app, page, `${path}.moved`);
	// The text is the same as before.
	await until('it is the other file', async () => (await page.title()).includes('.moved'));
	await rename(`${path}.moved`, path);
	await page.evaluate(() => window.dispatchEvent(new Event('focus')));
	await notice(page, 'mine.lean.moved is not where it was');
	await stateIs('Not saved');
	await close();
});

test('a file with the text of an example is still a file the next time', async (t) => {
	const path = join(folder, 'example.lean');
	const first = await start(t, 'example');
	await settle(first.page);
	await answer(first.app, path);
	await choose(first.app, 'Save');
	await first.page.locator('.file-state', { hasText: 'Saved' }).waitFor();
	await first.close();
	const second = await start(t, 'example');
	await second.page.locator('.file-state', { hasText: 'Saved' }).waitFor({ timeout: 10_000 });
	assert.match(await second.page.title(), /example\.lean/);
	await second.close();
});

test('a file that is dropped on the window is opened, as from the menu', async (t) => {
	const path = join(folder, 'dropped.lean');
	await writeFile(path, '-- dropped\n');
	const { page, close } = await start(t, 'dropped');
	await settle(page);
	const session = await page.context().newCDPSession(page);
	const data = { items: [], files: [path], dragOperationsMask: 1 };
	for (const type of ['dragEnter', 'dragOver', 'drop'] as const)
		await session.send('Input.dispatchDragEvent', { type, x: 400, y: 400, data });
	await until('it is open', async () => (await sourceOf(page)) === '-- dropped\n', 10_000);
	assert.match(await page.title(), /dropped\.lean/);
	// Something that is no file on this computer, as a page could make it.
	await page.evaluate(() => {
		const dataTransfer = new DataTransfer();
		dataTransfer.items.add(new File(['x'], 'x.lean'));
		document
			.querySelector('.english-editor .cm-content')!
			.dispatchEvent(new DragEvent('drop', { dataTransfer, bubbles: true, cancelable: true }));
	});
	await notice(page, 'This could not be opened');
	assert.equal(await sourceOf(page), '-- dropped\n');
	await close();
});

test('a file that the system gives to the app is opened, when it starts and in the window that is there', async (t) => {
	const [first, second] = ['given-first.lean', 'given-second.lean'].map((name) =>
		join(folder, name)
	);
	await writeFile(first, '-- the first\n');
	await writeFile(second, '-- the second\n');
	const { app, page, close } = await start(t, 'given', {}, [first]);
	await until('it is open', async () => (await sourceOf(page)) !== '');
	assert.equal(await sourceOf(page), '-- the first\n');
	assert.match(await page.title(), /given-first\.lean/);

	// Somebody opens another one while Distill is there. That starts the program again, which hands it over and ends.
	const again = process.env.DISTILL_APP ?? join(desktop, 'node_modules/electron/dist/electron');
	if (process.platform === 'linux') {
		const { status } = spawnSync(
			again,
			[
				...(process.env.DISTILL_APP ? [] : [desktop]),
				...(process.getuid?.() === 0 ? ['--no-sandbox'] : []),
				'given-second.lean'
			],
			{ cwd: folder, env: { ...process.env, DISTILL_DATA: join(folder, 'given') }, timeout: 30_000 }
		);
		assert.equal(status, 0);
	} else
		// macOS says it in this way. Elsewhere the event has the same effect.
		await app.evaluate(({ app }, path) => {
			app.emit('open-file', { preventDefault() {} }, path);
		}, second);
	await until('it is open', async () => (await sourceOf(page)) === '-- the second\n', 10_000);
	assert.match(await page.title(), /given-second\.lean/);
	assert.equal(app.windows().length, 1);
	await close();
});

test('files on a drive that hangs hold up neither the drafts nor the end of the app', async (t) => {
	if (process.platform === 'win32') return t.skip('there is no such file on Windows');
	const first = await start(t, 'hangs');
	await settle(first.page);
	for (let i = 0; i < 5; i++) {
		const path = join(folder, `hangs-${i}.lean`);
		await writeFile(path, `-- ${i}\n`);
		await openFile(first.app, first.page, path);
		// Reading a pipe that nobody writes to hangs.
		await rm(path);
		assert.equal(spawnSync(programOnPath('mkfifo'), [path]).status, 0);
	}
	await notice(first.page, 'cannot be read now. Your text is kept as a draft.');
	await first.page.locator('.english-editor .cm-content').click();
	await first.page.keyboard.type('MY WORK');
	const drafts = join(folder, 'hangs/drafts');
	await until('the text is in a draft', async () => {
		const names = await readdir(drafts);
		const all = await Promise.all(names.map((name) => readFile(join(drafts, name), 'utf8')));
		return all.some((text) => text.includes('MY WORK'));
	});
	const healthy = join(folder, 'healthy.lean');
	await writeFile(healthy, '-- healthy\n');
	await openFile(first.app, first.page, healthy);
	const child = first.app.process();
	const ended = new Promise((resolve) => child.once('exit', resolve));
	// On a Mac, an app goes on without a window until somebody quits it.
	await first.app.evaluate(({ app }) => app.quit());
	const isEnded = await Promise.race([ended.then(() => true), setTimeout(20_000, false)]);
	assert.ok(isEnded, 'The app does not end');
});

test('the question mark opens the guide, and asks if the document is in no file', async (t) => {
	const { app, page, close } = await start(t, 'guide');
	await settle(page);
	const guide = page.getByRole('button', { name: 'Guide', exact: true });
	const isOpen = async () => (await sourceOf(page)).includes('sum of threevens');
	// What is there at first is an example, which nobody would miss.
	await guide.click();
	await until('the guide is open', isOpen, 5000);
	await settle(page);
	await badge(page, '✓ Verified');
	await picture(page, 'guide');

	await write(page, proof);
	const mine = await sourceOf(page);
	await guide.click();
	await page.getByRole('dialog').waitFor();
	await picture(page, 'guide-asks');
	await page.getByRole('button', { name: 'Cancel' }).click();
	assert.equal(await sourceOf(page), mine);
	await guide.click();
	await page.getByRole('button', { name: 'Open the guide' }).click();
	await until('the guide is open', isOpen, 5000);
	await page.locator('button[title^="Undo"]').click();
	assert.equal(await sourceOf(page), mine);

	// In a file, it is safe.
	await answer(app, join(folder, 'mine.lean'));
	await choose(app, 'Save');
	await page.locator('.file-state', { hasText: 'Saved' }).waitFor({ timeout: 10_000 });
	await guide.click();
	await until('the guide is open', isOpen, 5000);
	await close();
});

test('a problem can be reported, and any other address is opened only if the person has seen it', async (t) => {
	const { app, page, close } = await start(t, 'report');
	await settle(page);
	await app.evaluate(({ shell, clipboard, dialog }) => {
		const seen = { opened: [] as string[], asked: [] as string[], copied: '', answer: 1 };
		Object.assign(globalThis, { seen });
		shell.openExternal = async (url: string) => void seen.opened.push(url);
		clipboard.writeText = async (text) => void (seen.copied = text);
		dialog.showMessageBox = async (_window: unknown, options?: { detail?: string }) => {
			seen.asked.push(options?.detail ?? '');
			return { response: seen.answer, checkboxChecked: false };
		};
	});
	const seen = () =>
		app.evaluate(
			() =>
				(
					globalThis as unknown as {
						seen: { opened: string[]; asked: string[]; copied: string; answer: number };
					}
				).seen
		);

	await choose(app, 'Report a problem…');
	await page.getByRole('dialog').waitFor();
	await picture(page, 'report');
	await page.getByRole('dialog').getByRole('button', { name: 'Copy' }).click();
	await page.getByRole('button', { name: 'Copied' }).waitFor({ timeout: 5000 });
	const text = await app.evaluate(({ clipboard }) => clipboard.readText());
	assert.match(text, /desktop [0-9a-f]+$/);
	const read = page.evaluate(() => navigator.clipboard.readText());
	await assert.rejects(read, 'The page must not read what was copied elsewhere');
	await page
		.getByRole('dialog')
		.getByRole('link', { name: /GitHub/ })
		.first()
		.click();
	await until('the form is open', async () => (await seen()).opened.length === 1, 5000);
	const link = (url: string) => page.evaluate((to) => void window.open(to), url);
	await app.evaluate(() => {
		(globalThis as unknown as { seen: { answer: number } }).seen.answer = 0;
	});
	for (const url of [
		'https://example.com/',
		'https://github.com/lmesh91/distill/issues/new.evil?x'
	]) {
		const before = (await seen()).asked.length;
		await link(url);
		await until('it asks', async () => (await seen()).asked.length === before + 1, 5000);
		assert.equal((await seen()).asked.at(-1), url);
	}
	for (const url of ['file:///etc/passwd', 'vscode://file/x', 'https://github.com@evil.org/'])
		await link(url);
	const { opened, asked } = await seen();
	assert.equal(opened.length, 1, `Opened ${opened.join(' and ')}`);
	assert.ok(!asked.some((detail) => /passwd|vscode|evil\.org/.test(detail)), asked.join('\n'));
	assert.match(opened[0], /^https:\/\/github\.com\/lmesh91\/distill\/issues\/new\?.*desktop/);
	await app.evaluate(() => {
		(globalThis as unknown as { seen: { answer: number } }).seen.answer = 1;
	});
	await link('https://example.com/');
	await until('the link is open', async () => (await seen()).opened.length === 2, 5000);

	await choose(app, 'About this Distill');
	await until('it is copied', async () => (await seen()).copied !== '', 5000);
	assert.match(
		(await seen()).copied,
		/^Distill \d.*\(desktop [0-9a-f]+\)\n.*GB of memory\nSandbox for Lean: /
	);
	// Chromium itself refuses the first of them, and says so.
	await close(['Not allowed to load local resource: file:///etc/passwd']);
});

test('everything in the File menu can be reached in a small window', async (t) => {
	const { app, page, close } = await start(t, 'small');
	await write(page, proof);
	await setTimeout(800);
	await choose(app, 'New');
	for (const [width, height] of [
		[1280, 500],
		[640, 480]
	]) {
		await app.evaluate(
			({ BrowserWindow }, size) =>
				BrowserWindow.getAllWindows()[0].setContentSize(size[0], size[1]),
			[width, height]
		);
		await until('the window has its size', () => page.evaluate((h) => innerHeight === h, height));
		await page.getByRole('button', { name: 'File ▾' }).click();
		const menu = page.getByRole('group', { name: 'File' });
		for (const button of await menu.getByRole('button').all()) {
			await button.scrollIntoViewIfNeeded();
			const box = (await button.boundingBox())!;
			const isInside = box.y >= 0 && box.y + box.height <= height && box.x + box.width <= width;
			assert.ok(isInside, `${await button.innerText()} at ${width} × ${height}`);
		}
		await page.keyboard.press('Escape');
	}
	await close();
});

test('while Lean has not started, the document is not blamed', async (t) => {
	if (!isLinux) return t.skip('only Linux looks for its sandbox');
	const bin = join(folder, 'late');
	await mkdir(bin, { recursive: true });
	await writeFile(join(bin, 'bwrap'), '#!/bin/sh\nexec cat > /dev/null\n', { mode: 0o755 });
	const { page, close } = await start(t, 'late', { PATH: `${bin}:${process.env.PATH}` });
	await notice(page, 'Lean has not started yet');
	assert.ok((await page.locator('.english-editor').innerText()).includes('intersection'));
	await close();
});

test('the next start knows the file of a document, also after its first save and after “Save as…”', async (t) => {
	const [first, second] = [join(folder, 'first-save.lean'), join(folder, 'second-place.lean')];
	const isOpen = async (page: Page, name: string) => {
		await page.locator('.file-state', { hasText: /^Saved$/ }).waitFor({ timeout: 10_000 });
		assert.match(await page.title(), new RegExp(name));
	};
	const { app, page, close } = await start(t, 'first-save');
	await write(page, ['-- my first proof']);
	await setTimeout(1000);
	await answer(app, first);
	await choose(app, 'Save');
	await isOpen(page, 'first-save');
	await close();
	const later = await start(t, 'first-save');
	await isOpen(later.page, 'first-save');
	const text = await sourceOf(later.page);
	await answer(later.app, second);
	await choose(later.app, 'Save as…');
	await until('it has its new name', async () =>
		(await later.page.title()).includes('second-place')
	);
	await later.close();
	const last = await start(t, 'first-save');
	await isOpen(last.page, 'second-place');
	await toTheEnd(last.page);
	await last.page.keyboard.type('x');
	await choose(last.app, 'Save');
	await until('it is saved', async () => (await readFile(second, 'utf8')) !== text);
	assert.equal(await readFile(first, 'utf8'), text);
	await last.close();
});

test('a file that does not import Distill is shown, too', async (t) => {
	const { app, page, close } = await start(t, 'plain');
	await settle(page);
	for (const [name, text] of [
		['plain', 'theorem t : 1 = 1 := rfl\n'],
		['comment', '-- a\n']
	]) {
		const path = join(folder, `${name}.lean`);
		await writeFile(path, text);
		await openFile(app, page, path);
		await page
			.locator('.english-editor .cm-content')
			.waitFor({ state: 'visible', timeout: 20_000 });
		assert.equal(await page.getByText('Loading document').count(), 0);
	}
	await close();
});

test('a wrong import is said, and is not taken for a document that never ends', async (t) => {
	const path = join(folder, 'import.lean');
	await writeFile(path, '/- Homework -/\nimport Distill.Nothing\n\ntheorem one : 1 = 1 := rfl\n');
	const { page, close } = await start(t, 'import', {}, [path]);
	await badge(page, '✕ 1 error');
	await until('it is over', async () => (await stateOf(page)).isSettled, 20_000);
	await page.locator('.english-editor .cm-content').click();
	await page.keyboard.press('ControlOrMeta+a');
	await page.keyboard.type('import Distill');
	await page.keyboard.press('Enter');
	await page.keyboard.type('theorem one : 1 = 1 := rfl');
	await badge(page, '✓ Verified');
	await close();
});

test('who types without a pause loses no more than the last second', async (t) => {
	const { app, page } = await start(t, 'steady');
	await write(page, ['-- begin']);
	const end = Date.now() + 6000;
	while (Date.now() < end) await page.keyboard.type(' lorem', { delay: 80 });
	const typed = await sourceOf(page);
	await crash(app.process());
	const later = await start(t, 'steady');
	await until('it is open again', async () => (await sourceOf(later.page)).includes('-- begin'));
	const kept = await sourceOf(later.page);
	assert.ok(kept.includes('-- begin') && typed.length - kept.length < 25, `${typed}\n${kept}`);
	await later.close();
});

test('a page that is busy is asked about before the window closes', async (t) => {
	const { app, page } = await start(t, 'busy');
	await write(page, ['-- seen']);
	const text = await sourceOf(page);
	// The answer comes when the person looks, and by then the page has its breath back.
	await app.evaluate(({ dialog }) => {
		const asked: string[] = [];
		(globalThis as { asked?: string[] }).asked = asked;
		dialog.showMessageBox = (async (...values: { message: string }[]) => {
			process.stderr.write(`ASKED ${values.at(-1)!.message}\n`);
			return { response: 0, checkboxChecked: false };
		}) as unknown as typeof dialog.showMessageBox;
	});
	let said = '';
	app.process().stderr!.on('data', (data) => (said += data));
	page
		.evaluate(() => {
			const end = performance.now() + 4000;
			while (performance.now() < end);
		})
		.catch(() => {});
	assert.equal(await closeWindow(app, 15_000), true);
	assert.match(said, /ASKED Distill is still busy/);
	const later = await start(t, 'busy');
	await until('it is open again', async () => (await sourceOf(later.page)) === text, 10_000);
	await later.close();
});

test('who goes back to another document learns what has become of its file', async (t) => {
	const [one, two] = [join(folder, 'back-one.lean'), join(folder, 'back-two.lean')];
	await writeFile(one, 'import Distill\n\n-- one\n');
	await writeFile(two, 'import Distill\n\n-- two\n');
	const { app, page, close } = await start(t, 'back');
	await settle(page);
	await openFile(app, page, one);
	await openFile(app, page, two);
	await writeFile(one, 'import Distill\n\n-- from another computer\n');
	const label = (text: string) =>
		page.locator('.file-state', { hasText: new RegExp(`^${text}$`) }).waitFor({ timeout: 5000 });
	await choose(app, 'Undo');
	await until('it is the first one', async () => (await sourceOf(page)).includes('-- one'), 5000);
	await label('File changed');
	await notice(page, 'back-one.lean was changed by another program');
	await choose(app, 'Redo');
	await label('Saved');
	await rm(one);
	await choose(app, 'Undo');
	await label('Not saved');
	await close();
});

test('the bar is right about a file whose text the author has deleted', async (t) => {
	const path = join(folder, 'emptied.lean');
	await writeFile(path, 'import Distill\n\n-- lecture\n');
	const { app, page, close } = await start(t, 'emptied');
	await settle(page);
	await openFile(app, page, path);
	await page.locator('.english-editor .cm-content').click();
	await page.keyboard.press('ControlOrMeta+a');
	await page.keyboard.press('Delete');
	await page.locator('.file-state', { hasText: 'Edited' }).waitFor();
	await close();
	const later = await start(t, 'emptied');
	await later.page.locator('.file-state', { hasText: 'Edited' }).waitFor({ timeout: 10_000 });
	assert.equal(await sourceOf(later.page), '');
	// Back to what is in the file, by hand.
	await later.page.locator('.english-editor .cm-content').click();
	await later.page.keyboard.insertText('import Distill\n\n-- lecture\n');
	await later.page.locator('.file-state', { hasText: 'Saved' }).waitFor();
	await later.close();
});

test('words with a picture of themselves are pasted, and of several files one is opened', async (t) => {
	const { page, close } = await start(t, 'mixed-paste');
	await write(page, ['-- table:']);
	await page.evaluate(() => {
		const clipboardData = new DataTransfer();
		clipboardData.setData('text/plain', ' words from a table');
		clipboardData.items.add(new File(['x'], 'image.png', { type: 'image/png' }));
		document
			.querySelector('.english-editor .cm-content')!
			.dispatchEvent(
				new ClipboardEvent('paste', { clipboardData, bubbles: true, cancelable: true })
			);
	});
	await until(
		'it is there',
		async () => (await sourceOf(page)).includes('words from a table'),
		5000
	);
	assert.equal(await page.locator('.notice').count(), 0);

	const paths = ['one', 'two'].map((name) => join(folder, `dropped-${name}.lean`));
	for (const path of paths) await writeFile(path, `-- ${path}\n`);
	const session = await page.context().newCDPSession(page);
	const data = { items: [], files: paths, dragOperationsMask: 1 };
	for (const type of ['dragEnter', 'dragOver', 'drop'] as const)
		await session.send('Input.dispatchDragEvent', { type, x: 400, y: 400, data });
	await notice(page, 'Distill opens one file at a time. This is dropped-one.lean.');
	assert.match(await page.title(), /dropped-one/);
	await close();
});

test('that a document is only shown does not hide what else there is to know', async (t) => {
	if (!isLinux) return t.skip(alwaysHasOne);
	const path = join(folder, 'held.lean');
	await writeFile(path, 'import Distill\n\n-- lecture\n');
	const { app, page, close } = await start(t, 'held', unprotected);
	await settle(page);
	await openFile(app, page, path);
	await notice(page, 'Distill only shows this document');
	await writeFile(path, 'import Distill\n\n-- by a coauthor\n');
	await notice(page, 'held.lean was changed by another program');
	await notice(page, 'Distill only shows this document');
	await picture(page, 'two-notices');
	await close();
});

/** Shows which files are open in Lean's process, and tries to open its own output again. */
const descriptors = `import Distill

#eval show IO Unit from do
  for entry in ← System.FilePath.readDir "/proc/self/fd" do
    let target ← try pure (← IO.FS.realPath entry.path).toString catch _ => pure "?"
    IO.println s!"fd {entry.fileName} {target}"
  for name in ["1", "2"] do
    let didOpen ← try discard <| IO.FS.Handle.mk s!"/proc/self/fd/{name}" .append; pure true catch _ => pure false
    IO.println s!"again {name} {didOpen}"
  IO.println (← IO.FS.readFile "/proc/1/environ")
`;

test('Lean in the sandbox has no file of ours open, and does not see our environment', async (t) => {
	if (!isLinux) return t.skip('there is no /proc');
	const { app, page, close } = await start(t, 'descriptors', { DISTILL_TEST_SECRET: 'secret' });
	await settle(page);
	const path = join(folder, 'descriptors.lean');
	await writeFile(path, descriptors);
	await openFile(app, page, path);
	if ((await askedOf(app))?.length) {
		assert.ok(!process.env.CI, 'There is no sandbox that works');
		await close();
		return t.skip('this computer has no sandbox that works');
	}
	await settle(page);
	const said = await page.evaluate(() =>
		(window as unknown as { __distill: { getDiagnostics(): { message: string }[] } }).__distill
			.getDiagnostics()
			.map(({ message }) => message)
			.join('\n')
	);
	const files = [...said.matchAll(/^fd \d+ (.*)$/gm)].map(([, target]) => target);
	assert.ok(files.length >= 3, said);
	const strange = files.filter((f) => !/^(\/proc\/|\/toolchain\/|\/imports\/|\/dev\/|\?$)/.test(f));
	assert.deepEqual(strange, [], said);
	assert.doesNotMatch(said, /secret/);
	assert.ok(!said.includes(folder), said);
	await close();
});

test('a document that never ends, or ends Lean, is shown and can be stopped', async (t) => {
	const endless = 'import Distill\n\n#eval show IO Unit from do repeat (pure ())\n';
	const ending = 'import Distill\n\n#eval (IO.Process.exit 3 : IO Unit)\n';
	const path = join(folder, 'loop.lean');
	const first = await start(t, 'endless');
	await settle(first.page);
	for (const text of [ending, endless]) {
		await writeFile(path, text);
		await openFile(first.app, first.page, path, 1);
		await notice(
			first.page,
			text === ending ? 'a program in it has ended Lean' : 'Lean has not finished'
		);
		assert.ok((await first.page.locator('.english-editor').innerText()).includes('#eval'));
		assert.equal(await first.page.getByText('Loading document').count(), 0);
	}
	await picture(first.page, 'endless');
	await first.page.getByRole('button', { name: 'Stop checking' }).click();
	await badge(first.page, 'Stopped');
	// The author writes something else, and Lean goes on.
	await write(first.page, proof, false);
	await choose(first.app, 'Restart the proof checker');
	await settle(first.page);
	await badge(first.page, '✓ Verified');
	await openFile(first.app, first.page, path, 1);
	await setTimeout(1000);
	await first.close();

	const second = await start(t, 'endless');
	await notice(second.page, 'Lean has not finished');
	assert.ok((await second.page.locator('.english-editor').innerText()).includes('repeat'));
	// Another document is checked although Lean is busy with this one.
	await write(second.page, proof);
	await settle(second.page);
	await badge(second.page, '✓ Verified');
	await second.close();
});

test('Lean can be started again, and a page that is loaded again has a Lean of its own', async (t) => {
	const { app, page, close } = await start(t, 'again');
	await settle(page);
	for (let i = 0; i < 2; i++) {
		await choose(app, 'Restart the proof checker');
		await until('Lean is started again', async () => !(await stateOf(page)).isSettled);
		await settle(page);
		await badge(page, '✓ Verified');
	}
	await reload(app, page);
	await settle(page);
	await badge(page, '✓ Verified');
	await write(page, proof);
	await settle(page);
	await badge(page, '✓ Verified');
	await close();
});

test('the author sees which file is open and whether it is saved, also the next time', async (t) => {
	const path = join(folder, 'thesis.lean');
	const original = '\ufeffimport Distill\r\nopen Distill Distill.English\n\r\n-- a note\r\n';
	await writeFile(path, original);
	const source = original.slice(1).replaceAll('\r\n', '\n');
	const nameOf = (page: Page) =>
		page.locator('.sample-select').evaluate((s: HTMLSelectElement) => s.selectedOptions[0].text);
	const stateIs = (page: Page, text: string) =>
		page.locator('.file-state', { hasText: text }).waitFor();
	const first = await start(t, 'names');
	const { app, page } = first;
	await settle(page);
	await answer(app, path, 1);
	await choose(app, 'Open…');
	await until('the file is open', async () => (await sourceOf(page)) === source);
	assert.equal(await nameOf(page), 'thesis.lean');
	await stateIs(page, 'Saved');
	await until(
		'the window has its name',
		async () => (await page.title()) === 'thesis.lean – Distill'
	);
	await first.close();

	const second = await start(t, 'names');
	await until('it is open again', async () => (await sourceOf(second.page)) === source);
	assert.equal(await nameOf(second.page), 'thesis.lean');
	await stateIs(second.page, 'Saved');
	assert.equal(await second.page.locator('.notice', { hasText: 'your draft' }).count(), 0);
	await second.page.locator('.english-editor .cm-content').click();
	await second.page.keyboard.press('ControlOrMeta+End');
	await second.page.keyboard.type('-- b');
	await stateIs(second.page, 'Edited');
	assert.equal(await second.page.title(), '• thesis.lean – Distill');
	await picture(second.page, 'edited');
	await answer(second.app, path, 1);
	await choose(second.app, 'Save');
	await stateIs(second.page, 'Saved');
	assert.equal(await readFile(path, 'utf8'), `${original}-- b`, 'the other bytes stay');

	// Someone else writes to the file while it is closed.
	await second.close();
	await writeFile(path, 'import Distill\n-- by a coauthor\n');
	const third = await start(t, 'names');
	// The author had changed nothing since, so it is the file that opens, and what they had is not far.
	await until('it is the new one', async () =>
		(await sourceOf(third.page)).includes('by a coauthor')
	);
	await stateIs(third.page, 'Saved');
	await notice(third.page, 'You also have a draft of thesis.lean that is not the same as the file');
	await third.page.getByRole('button', { name: 'Show the draft' }).click();
	await until('it is the draft', async () => (await sourceOf(third.page)) === `${source}-- b`);
	await stateIs(third.page, 'File changed');
	// Nobody knows who wrote it.
	await notice(third.page, 'thesis.lean has changed since you had it open here');
	await third.page.getByRole('button', { name: 'Open the new version' }).click();
	await until('it is the new one again', async () =>
		(await sourceOf(third.page)).includes('by a coauthor')
	);
	await stateIs(third.page, 'Saved');
	await third.close();
});

test('a window that crashed can be opened again', async (t) => {
	const { app, page } = await start(t, 'crashed');
	await write(page, proof);
	await settle(page);
	const written = await sourceOf(page);
	await answer(app, '', 1);
	await app.evaluate(({ BrowserWindow }) =>
		BrowserWindow.getAllWindows()[0].webContents.forcefullyCrashRenderer()
	);
	// Playwright gives a page up that has crashed, so the program is asked.
	await until('the draft is there and checked', async () => {
		// The new page can go away while it answers, since it is only being loaded.
		const now = await app
			.evaluate(({ BrowserWindow }) => {
				const contents = BrowserWindow.getAllWindows()[0].webContents;
				if (contents.isCrashed() || contents.isLoading()) return undefined;
				return contents.executeJavaScript(
					'[window.__distill?.getHybridSource(), window.__distill?.getToolbarStatus()]'
				) as Promise<string[]>;
			})
			.catch(() => undefined);
		return now?.[0] === written && now[1] === 'Verified';
	});
	assert.deepEqual(await askedOf(app), ['The window of Distill stopped working.']);
	await app.close();
});

test('if a part of the app is missing, it says so', async (t) => {
	if (process.env.DISTILL_APP) return;
	const packages = join(desktop, 'dist/lean/packages');
	await rename(join(packages, 'Distill.olean'), join(packages, 'away'));
	try {
		const broken = await start(t, 'broken');
		await notice(broken.page, 'a part of Distill is missing, install it again');
		await broken.close();
	} finally {
		await rename(join(packages, 'away'), join(packages, 'Distill.olean'));
	}
});

test('a text that the program did not take is kept until it does, whatever document is open', async (t) => {
	const { app, page } = await start(t, 'not-taken');
	await write(page, ['-- first'], false);
	await app.evaluate(({ ipcMain }) => {
		type Handler = (event: unknown, ...values: unknown[]) => unknown;
		const { _invokeHandlers: handlers } = ipcMain as unknown as {
			_invokeHandlers: Map<string, Handler>;
		};
		const take = handlers.get('desk:put')!;
		const main = globalThis as { isBroken?: boolean };
		main.isBroken = true;
		ipcMain.removeHandler('desk:put');
		ipcMain.handle('desk:put', (event, ...values) => {
			const isLast = JSON.stringify(values).includes('LAST');
			if (main.isBroken && isLast) throw new Error('injected');
			return take(event, ...values);
		});
	});
	await page.keyboard.type(' LAST');
	await page.getByText('Not saved').waitFor();
	await picture(page, 'not-taken');
	await page.locator('select.sample-select').selectOption('term-proof');
	await setTimeout(500);
	await app.evaluate(() => void ((globalThis as { isBroken?: boolean }).isBroken = false));
	await app.close();
	const next = await start(t, 'not-taken');
	const kept = await next.page.evaluate(async () => {
		const { desk } = (window as unknown as { distill: Bridge }).distill;
		const page = { shown: '', waiting: [] };
		const { value: drafts } = await desk.list(page);
		if ('problem' in drafts) return [];
		const answers = await Promise.all(drafts.map(({ id }) => desk.openDraft(page, id)));
		return answers.map(({ value }) => (value && 'source' in value ? value.source : ''));
	});
	assert.ok(
		kept.some((source) => source.includes('-- first LAST')),
		JSON.stringify(kept)
	);
	await next.close();
});

test('the window closes also if it is asked to before the page has begun', async (t) => {
	const { app, page } = await start(t, 'at-once');
	await reload(app, page);
	await app.evaluate(({ dialog, ipcMain, BrowserWindow }) => {
		dialog.showMessageBox = () => new Promise(() => {});
		const { webContents } = BrowserWindow.getAllWindows()[0];
		// What is asked while the page before goes is lost with it. That takes a moment, and here it is always this one.
		const send = webContents.send.bind(webContents);
		let hasBegun = false;
		ipcMain.once('window:begun', () => (hasBegun = true));
		webContents.send = (channel, ...values) => {
			if (channel !== 'window:closing' || hasBegun) send(channel, ...values);
		};
		webContents.reload();
	});
	assert.equal(await closeWindow(app, 15_000), true);
});

test('the window does not close while the person chooses where to save', async (t) => {
	const { app, page } = await start(t, 'choosing');
	const path = join(folder, 'chosen.lean');
	await write(page, ['-- the proof'], false);
	await app.evaluate(({ dialog }, filePath) => {
		const main = globalThis as { isAsked?: boolean; answer?: () => void };
		dialog.showSaveDialog = () =>
			new Promise((resolve) => {
				main.isAsked = true;
				main.answer = () => resolve({ canceled: false, filePath });
			});
	}, path);
	await choose(app, 'Save as…');
	await until('the person is asked', () =>
		app.evaluate(() => (globalThis as { isAsked?: boolean }).isAsked === true)
	);
	const child = app.process();
	await app.evaluate(({ app }) => void setImmediate(() => app.quit()));
	await setTimeout(2000);
	assert.equal(child.exitCode, null, 'it closed before the answer');
	const ended = new Promise((resolve) => child.once('exit', resolve));
	await app.evaluate(() => void setImmediate((globalThis as { answer?: () => void }).answer!));
	await ended;
	assert.match(await readFile(path, 'utf8'), /-- the proof/);
});

test('a page that was taken over cannot start many Leans or break the program', async (t) => {
	const { app, page, close } = await start(t, 'taken-over');
	await settle(page);
	await app.evaluate(() => {
		const errors: string[] = [];
		(globalThis as { errors?: string[] }).errors = errors;
		process.on('unhandledRejection', (error) => errors.push(String(error)));
	});
	const ended = await page.evaluate(async () => {
		const { distill } = window as unknown as { distill: Bridge };
		const ends: string[] = [];
		const server = (texts: string[]) => {
			const lean = distill.startLean((m) => m.kind === 'end' && ends.push(m.reason));
			texts.forEach((text) => lean.send({ kind: 'message', text }));
		};
		server(['not json', 'null']);
		await new Promise((resolve) => window.setTimeout(resolve, 6000));
		Array.from({ length: 20 }, () => server([]));
		const waiting = [{ id: {} as string, version: 1, source: 'a', isSample: false }];
		await distill.desk.save({ shown: 'a', waiting: [] }, {} as string, 'a', false);
		await distill.desk.list(null as unknown as Parameters<typeof distill.desk.list>[0]);
		const isTaken = distill.desk.put({ shown: 'a', waiting }).then(({ taken }) => taken.length);
		ends.push(`${await isTaken} taken`);
		distill.desk.dismiss(null as unknown as Parameters<typeof distill.desk.dismiss>[0]);
		return ends;
	});
	assert.deepEqual(ended, ['Lean stopped', '0 taken']);
	await setTimeout(4000);
	assert.deepEqual(await app.evaluate(() => (globalThis as { errors?: string[] }).errors), []);
	const folders = await readdir(join(folder, 'taken-over/lean'));
	assert.ok(folders.filter((name) => name.startsWith('server-')).length <= 1, String(folders));
	await close();
	if (!isLinux) return;
	// Whatever was started by then has ended, too.
	const running = () => {
		const { stdout } = spawnSync(programOnPath('ps'), ['-eo', 'args'], { encoding: 'utf8' });
		return stdout
			.split('\n')
			.filter((line) => line.includes('--server') && line.includes(leanFolder));
	};
	await until('no Lean is left', async () => running().length === 0, 10_000);
});

test('there is one bar, with the logo and a switch for dark mode that is remembered', async (t) => {
	const themeOf = (page: Page) =>
		page.evaluate(() => ({
			theme: document.documentElement.dataset.theme,
			background: getComputedStyle(document.querySelector('.toolbar')!).backgroundColor
		}));
	const first = await start(t, 'bar');
	const { page } = first;
	await settle(page);
	assert.equal(await page.locator('header').count(), 1);
	assert.equal(await page.locator('nav').count(), 0);
	assert.equal(await page.locator('.toolbar').getByRole('img', { name: 'Distill' }).count(), 1);
	assert.equal(await page.getByRole('button', { name: /music|sound/i }).count(), 0);
	assert.equal(await page.getByRole('slider').count(), 0);
	// The page fills the window, and is never wider or higher.
	const spills = () =>
		page.evaluate(() => {
			const { scrollWidth, scrollHeight } = document.documentElement;
			return scrollWidth > innerWidth || scrollHeight > innerHeight;
		});
	const long = join(folder, `${'a-long-name-'.repeat(8)}.lean`);
	await writeFile(long, `import Distill\n\n-- with a long name\n`);
	await openFile(first.app, page, long, 1);
	/** What stands on something else in the bar. */
	const overlaps = () =>
		page.locator('.toolbar').evaluate((bar) => {
			const parts = [...bar.querySelectorAll('img, select, button, .file-state, .toolbar-status')];
			const boxes = parts.map((part) => part.getBoundingClientRect());
			return parts.flatMap((part, i) =>
				boxes
					.slice(i + 1)
					.filter(
						(b) =>
							b.left < boxes[i].right - 1 &&
							b.right > boxes[i].left + 1 &&
							b.top < boxes[i].bottom - 1 &&
							b.bottom > boxes[i].top + 1
					)
					.map(() => part.textContent || part.className)
			);
		});
	for (const width of [1280, 1101, 1100, 900, 700]) {
		await first.app.evaluate(
			({ BrowserWindow }, w) => BrowserWindow.getAllWindows()[0].setContentSize(w, 800),
			width
		);
		await until('the window has its size', () => page.evaluate((w) => innerWidth === w, width));
		assert.equal(await spills(), false, `at ${width}`);
		assert.deepEqual(await overlaps(), [], `at ${width}`);
		for (const name of ['File ▾', 'Document', 'Code', 'Guide', 'Switch to dark theme'])
			assert.ok(await isWithin(page, name), `${name} at ${width}`);
	}

	const light = await themeOf(page);
	await page.getByRole('button', { name: 'Switch to dark theme' }).click();
	const dark = await themeOf(page);
	assert.equal(dark.theme, 'dark');
	assert.notEqual(dark.background, light.background);
	await first.close();
	const second = await start(t, 'bar');
	await second.page.locator('.toolbar').waitFor();
	assert.deepEqual(await themeOf(second.page), dark);
	await second.close();
});

test('nothing plays, and there is nothing to play', async (t) => {
	const { app, page, close } = await start(t, 'silent');
	await settle(page);
	await page.addInitScript(() => {
		const played: string[] = [];
		(window as unknown as { played: string[] }).played = played;
		HTMLMediaElement.prototype.play = async function () {
			played.push(this.src);
		};
	});
	await reload(app, page);
	await settle(page);
	await write(page, proof);
	await settle(page);
	await badge(page, '✓ Verified');
	assert.deepEqual(
		await page.evaluate(() => (window as unknown as { played: string[] }).played),
		[]
	);
	const sounds = await app.evaluate(({ app }) => {
		const { readdirSync } = process.getBuiltinModule('fs');
		const { join } = process.getBuiltinModule('path');
		const filesIn = (folder: string): string[] =>
			readdirSync(folder, { withFileTypes: true }).flatMap((entry) =>
				entry.isDirectory() ? filesIn(join(folder, entry.name)) : [join(folder, entry.name)]
			);
		const files = filesIn(join(app.getAppPath(), 'dist/page'));
		return { count: files.length, sounds: files.filter((f) => /\.(mp3|ogg|wav|m4a)$/.test(f)) };
	});
	assert.ok(sounds.count > 10, 'the files of the page are found');
	assert.deepEqual(sounds.sounds, []);
	await close();
});

test('the page can only reach what it is given, and the app asks nothing of the network', async (t) => {
	const log = join(folder, 'network.json');
	const { app, page, close } = await start(t, 'page', {}, [`--log-net-log=${log}`]);
	await settle(page);
	const seen = await page.evaluate(() => ({
		require: typeof (globalThis as { require?: unknown }).require,
		process: typeof (globalThis as { process?: unknown }).process,
		bridge: Object.entries((globalThis as unknown as { distill: object }).distill)
			.flatMap(([name, value]) =>
				typeof value === 'object' ? Object.keys(value).map((key) => `${name}.${key}`) : name
			)
			.sort((a, b) => a.localeCompare(b))
	}));
	assert.deepEqual(seen, {
		require: 'undefined',
		process: 'undefined',
		bridge: [
			'desk.dismiss',
			'desk.export',
			'desk.list',
			'desk.onState',
			'desk.open',
			'desk.openDraft',
			'desk.openDropped',
			'desk.openFileOf',
			'desk.openGiven',
			'desk.opening',
			'desk.put',
			'desk.remove',
			'desk.save',
			'desk.showDamaged',
			'isTested',
			'onClosing',
			'onCommand',
			'startLean'
		]
	});
	const url = page.url();
	await page.evaluate(() => {
		window.open('https://example.com', '_blank', 'noopener');
		location.href = 'https://example.com';
	});
	await setTimeout(500);
	assert.equal(page.url(), url);
	assert.equal(app.windows().length, 1);
	await close();
	assert.deepEqual((await readFile(log, 'utf8')).match(/"url":"(https?|wss?):[^"]*"/g), null);
});
