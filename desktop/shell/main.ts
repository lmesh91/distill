import {
	app,
	BrowserWindow,
	dialog,
	ipcMain,
	Menu,
	protocol,
	session,
	shell,
	type IpcMainEvent,
	type IpcMainInvokeEvent,
	type MenuItemConstructorOptions
} from 'electron';
import { unwatchFile, watchFile } from 'node:fs';
import { mkdir, rm } from 'node:fs/promises';
import { join } from 'node:path';
import type { Command, DeskNotice } from '../../src/lib/platform/platform.ts';
import { CHANNELS } from './bridge.ts';
import { mayClose } from './closing.ts';
import { createDocuments, type Questions } from './documents.ts';
import { createDrafts } from './drafts.ts';
import type { LeanInstall } from './lean.ts';
import { ORIGIN, SCHEME, servePage } from './page.ts';
import { startSession, type Session } from './session.ts';

// Tests keep their data apart from that of the person who runs them.
if (process.env.DISTILL_DATA) app.setPath('userData', process.env.DISTILL_DATA);

const root = app.getAppPath();
const parts = app.isPackaged ? join(process.resourcesPath, 'lean') : join(root, 'dist/lean');
const install: LeanInstall = {
	toolchain: join(parts, 'toolchain'),
	packages: join(parts, 'packages'),
	work: join(app.getPath('userData'), 'lean')
};

let window: BrowserWindow | undefined;

/** Only the page of the app may ask for something, and nothing that is shown inside it. */
function isPage({ senderFrame }: IpcMainEvent | IpcMainInvokeEvent): boolean {
	return senderFrame?.parent === null && senderFrame.origin === ORIGIN;
}

// ── Lean ──

/** There is one page, and it has one Lean. */
let lean: Session | undefined;

ipcMain.on(CHANNELS.connect, (event) => {
	const [port] = event.ports;
	if (!isPage(event) || !port) return;
	lean?.close();
	lean = startSession(port, {
		install,
		documents,
		askToRun: (protection) =>
			warn(
				'Do you trust the author of this document?',
				`A file with proofs can also contain programs. They run as soon as Distill checks it, and they can read, change and delete everything that you can on this computer. ${
					protection === 'unknown'
						? 'Distill could not find out whether it can prevent that here.'
						: 'Distill cannot prevent that here.'
				} You can read the document without checking it.`,
				'Check it'
			)
	});
});

// ── Files ──

const filters = [
	{ name: 'Lean', extensions: ['lean', 'txt'] },
	{ name: 'All files', extensions: ['*'] }
];

const warn = async (message: string, detail: string, go: string) => {
	const { response } = await dialog.showMessageBox(window!, {
		type: 'warning',
		message,
		detail,
		buttons: ['Cancel', go],
		defaultId: 0,
		cancelId: 0
	});
	return response === 1;
};

const toPage = (channel: string, ...values: unknown[]) => {
	if (window && !window.webContents.isDestroyed()) window.webContents.send(channel, ...values);
};

/** How many questions about files are open. Nobody is told that something takes long while they are thinking about it. */
let openQuestions = 0;
async function asking<T>(ask: () => Promise<T>): Promise<T> {
	openQuestions++;
	try {
		return await ask();
	} finally {
		openQuestions = Math.max(0, openQuestions - 1);
	}
}

const drafts = createDrafts(join(app.getPath('userData'), 'drafts'), () =>
	documents.draftsChanged()
);
const askAboutFiles: Questions = {
	whichFile: async () =>
		(await dialog.showOpenDialog(window!, { filters, properties: ['openFile'] })).filePaths[0],
	whereToSave: async (name) =>
		(
			await dialog.showSaveDialog(window!, {
				defaultPath: name,
				filters,
				properties: ['showOverwriteConfirmation']
			})
		).filePath || undefined,
	mayReplace: (name, isKnown) =>
		warn(
			isKnown
				? `${name} was changed by another program.`
				: `${name} has changed since you had it open here.`,
			'If you save now, those changes are lost. To keep both, choose “Save as…” in the File menu.',
			'Replace'
		),
	mayRisk: (name) =>
		warn(
			`${name} cannot be saved safely where it is.`,
			'Distill may not put a new file into this folder, so it would have to write over the old text. If the disk is full or the computer stops meanwhile, both are lost.',
			'Save anyway'
		)
};
const questions: Questions = {
	whichFile: () => asking(askAboutFiles.whichFile),
	whereToSave: (name) => asking(() => askAboutFiles.whereToSave(name)),
	mayReplace: (name, isKnown) => asking(() => askAboutFiles.mayReplace(name, isKnown)),
	mayRisk: (name) => asking(() => askAboutFiles.mayRisk(name))
};
const documents = createDocuments(join(app.getPath('userData'), 'documents.json'), questions, {
	drafts,
	onstate: (state) => toPage(CHANNELS.state, state),
	watch(path, run) {
		// This also sees a file that is replaced as a whole, and one on another computer.
		const listener = () => run();
		watchFile(path, { interval: 1000 }, listener);
		return () => unwatchFile(path, listener);
	}
});

/** Answers the page, and nothing else that asks. What it is told about an error is in words for the author. */
function answer<T>(channel: string, what: (...values: unknown[]) => Promise<T>) {
	ipcMain.handle(channel, async (event, ...values) => {
		if (!isPage(event)) return undefined;
		try {
			return await what(...values);
		} catch (error) {
			console.error(error);
			return { problem: 'This did not work.' };
		}
	});
}

const text = (value: unknown): string => {
	if (typeof value !== 'string') throw new TypeError('Expected a text');
	return value;
};

answer(CHANNELS.open, documents.open);
answer(CHANNELS.dropped, async (path) =>
	path === ''
		? { problem: 'This could not be opened. Choose “Open…” in the File menu.' }
		: documents.openAt(text(path))
);
answer(CHANNELS.openFileOf, (id) => documents.openFileOf(text(id)));
answer(CHANNELS.save, (id, source, isElsewhere) =>
	documents.save(text(id), text(source), isElsewhere === true)
);
answer(CHANNELS.export, (name, now) => documents.export(text(name), text(now)));

// ── The open document and the drafts ──

ipcMain.on(CHANNELS.opening, (event) => {
	event.returnValue = isPage(event) ? (documents.opening() ?? null) : null;
});
/** Hears the page, and nothing else. An error in here would end the app, and only a page that is not ours makes one. */
function hear(channel: string, what: (...values: unknown[]) => void) {
	ipcMain.on(channel, (event, ...values) => {
		if (!isPage(event)) return;
		try {
			what(...values);
		} catch (error) {
			console.error(error);
		}
	});
}

// An error goes back to the page, which keeps the text and says it again.
ipcMain.handle(CHANNELS.put, (event, id, version, source, isSample, isShown) => {
	if (!isPage(event)) throw new Error('This is not the page.');
	documents.put(text(id), Number(version), text(source), isSample === true, isShown === true);
});
hear(CHANNELS.dismiss, (notice) => documents.dismiss(notice as DeskNotice));
answer(CHANNELS.list, async () => documents.list());
answer(CHANNELS.openDraft, (id) => documents.openDraft(text(id)));
answer(CHANNELS.removeDraft, async (id) => documents.remove(text(id)));
let damaged: string[] = [];
hear(CHANNELS.showDamaged, () => {
	if (damaged[0] !== undefined) shell.showItemInFolder(damaged[0]);
});

// ── The menu ──

const isMac = process.platform === 'darwin';

function command(label: string, name: Command, accelerator?: string): MenuItemConstructorOptions {
	return {
		label,
		accelerator,
		click: () => {
			// While the window closes, the text of the page stays as it is.
			if (!isClosing) window?.webContents.send(CHANNELS.command, name);
		}
	};
}

const menu: MenuItemConstructorOptions[] = [
	...(isMac ? [{ role: 'appMenu' } as const] : []),
	{
		label: 'File',
		submenu: [
			command('New', 'new', 'CmdOrCtrl+N'),
			command('Open…', 'open', 'CmdOrCtrl+O'),
			command('Save', 'save', 'CmdOrCtrl+S'),
			command('Save as…', 'save-as', 'CmdOrCtrl+Shift+S'),
			command('Export as Lean…', 'export'),
			{ type: 'separator' },
			{ role: isMac ? 'close' : 'quit' }
		]
	},
	{
		label: 'Edit',
		submenu: [
			command('Undo', 'undo', 'CmdOrCtrl+Z'),
			command('Redo', 'redo', 'CmdOrCtrl+Shift+Z'),
			{ type: 'separator' },
			{ role: 'cut' },
			{ role: 'copy' },
			{ role: 'paste' },
			{ role: 'selectAll' }
		]
	},
	{
		label: 'View',
		submenu: [
			command('Restart the proof checker', 'restart', 'CmdOrCtrl+R'),
			{ type: 'separator' },
			{ role: 'resetZoom' },
			{ role: 'zoomIn' },
			{ role: 'zoomOut' },
			{ role: 'togglefullscreen' }
		]
	}
];

// ── The window ──

protocol.registerSchemesAsPrivileged([
	{ scheme: SCHEME, privileges: { standard: true, secure: true, supportFetchAPI: true } }
]);

// The page stays the page: it opens no other one, here or in a new window, and embeds none.
app.on('web-contents-created', (_event, contents) => {
	contents.on('will-navigate', (event) => event.preventDefault());
	contents.on('will-frame-navigate', (event) => event.preventDefault());
	contents.on('will-attach-webview', (event) => event.preventDefault());
	contents.setWindowOpenHandler(() => ({ action: 'deny' }));
});

let isQuitting = false;
let isClosing = false;
/** The person has read that the window has crashed, and wants to quit. */
let isCrashKnown = false;

let asked = 0;
/** Ends what `holdPage` still waits for. */
const notHeld: (() => void)[] = [];
/** Has the page say what it shows, and take no more words. The order of the messages is kept, so when it answers, that is here. */
function holdPage(): Promise<'said' | 'gone'> {
	const { promise, resolve } = Promise.withResolvers<'said' | 'gone'>();
	const contents = window?.webContents;
	if (!contents || contents.isCrashed()) return Promise.resolve('gone');
	const number = ++asked;
	const onGone = () => resolve('gone');
	const onAnswer = (event: IpcMainEvent, answered: number) => {
		if (isPage(event) && answered === number) resolve('said');
	};
	contents.on('render-process-gone', onGone);
	ipcMain.on(CHANNELS.readyToClose, onAnswer);
	contents.send(CHANNELS.closing, number);
	// Also if nobody waits for the answer any more.
	notHeld.push(onGone);
	return promise.finally(() => {
		contents.off('render-process-gone', onGone);
		ipcMain.off(CHANNELS.readyToClose, onAnswer);
	});
}

const listOf = (names: string[]) =>
	names.length < 2 ? names.join() : `${names.slice(0, -1).join(', ')} and ${names.at(-1)}`;

async function closeWindow() {
	if (isClosing) return;
	isClosing = true;
	const may = await mayClose({
		holdPage,
		isAsking: () => openQuestions > 0,
		async askAboutCrash() {
			if (isCrashKnown) return 'close';
			const { response } = await dialog.showMessageBox(window!, {
				type: 'warning',
				message: 'The window of Distill stopped working.',
				detail:
					'Your text is kept, but what you typed in the last second may be missing. You can open the window again and look.',
				buttons: ['Open again', 'Close anyway'],
				defaultId: 0,
				cancelId: 0
			});
			return (['stay', 'close'] as const)[response];
		},
		changes: documents.changes,
		filesAreSaved: documents.settle,
		requestsAreDone: documents.requestsAreDone,
		hasRequests: documents.hasRequests,
		draftsAreWritten: drafts.settle,
		lost: documents.lost,
		lostWithoutFiles: documents.lostWithoutFiles,
		async save(id) {
			const result = await documents.save(id, undefined, false);
			if (result && 'problem' in result)
				await asking(() =>
					dialog.showMessageBox(window!, { type: 'error', message: result.problem })
				);
			return result !== undefined && 'name' in result;
		},
		async askAboutLoss(lost) {
			const names = listOf(lost.map(({ title }) => `“${title}”`));
			const { response } = await dialog.showMessageBox(window!, {
				type: 'warning',
				message:
					lost.length === 1
						? 'Your last changes are not kept.'
						: `Your last changes to ${lost.length} documents are not kept.`,
				detail: `Distill cannot write to the disk, so there is no draft of what you did last in ${names}. If you do not save ${
					lost.length === 1 ? 'it to a file, it is' : 'them to files, they are'
				} lost.`,
				buttons: ['Save…', 'Cancel', 'Close without saving'],
				defaultId: 0,
				cancelId: 1
			});
			return (['save', 'cancel', 'discard'] as const)[response];
		},
		async askToWait(what, signal) {
			const { response } = await dialog.showMessageBox(window!, {
				type: 'warning',
				message: what === 'page' ? 'Distill is still busy.' : 'Distill is still saving.',
				detail:
					what === 'page'
						? 'The document is large, or the computer is slow. If you close now, your last words may be missing.'
						: 'The disk or the network is slow. If you close now, the file may not have your last changes.',
				buttons: ['Wait', 'Stay open', 'Close anyway'],
				defaultId: 0,
				cancelId: 0,
				signal
			});
			return (['wait', 'stay', 'close'] as const)[response];
		}
	})
		.catch(async (error) => {
			// Nobody knows what is on the disk now, so only the person can say that the window closes.
			console.error(error);
			const { response } = await dialog.showMessageBox(window!, {
				type: 'warning',
				message: 'Distill could not find out whether your last changes are kept.',
				detail:
					'Save them to a file, or copy them to another program, before you close the window.',
				buttons: ['Stay open', 'Close anyway'],
				defaultId: 0,
				cancelId: 0
			});
			return response === 1;
		})
		.catch(() => false);
	notHeld.splice(0).forEach((end) => end());
	isClosing = false;
	if (!may) {
		// It has crashed meanwhile, and its text is kept.
		isCrashKnown = false;
		if (window?.webContents.isCrashed()) window.webContents.reload();
		else window?.webContents.send(CHANNELS.stay);
		return void (isQuitting = false);
	}
	window?.destroy();
	if (isQuitting) app.quit();
}

function openWindow() {
	isCrashKnown = false;
	openQuestions = 0;
	window = new BrowserWindow({
		width: 1280,
		height: 860,
		minWidth: 640,
		minHeight: 480,
		show: false,
		webPreferences: {
			preload: join(root, 'dist/shell/preload.cjs'),
			contextIsolation: true,
			nodeIntegration: false,
			sandbox: true,
			devTools: !app.isPackaged
		}
	});
	window.once('ready-to-show', () => window?.show());
	window.on('close', (event) => {
		event.preventDefault();
		void closeWindow();
	});
	// Who comes back from another program may have changed the file there.
	window.on('focus', () => void documents.look());
	window.on('closed', () => {
		window = undefined;
	});
	window.webContents.on('render-process-gone', async (_event, { reason }) => {
		// `closeWindow` goes on without the page, and has it back if the window stays open.
		if (reason === 'clean-exit' || isClosing) return;
		const { response } = await dialog.showMessageBox({
			type: 'error',
			message: 'The window of Distill stopped working.',
			detail: 'Your text is kept as a draft, and is there when the window opens again.',
			buttons: ['Quit', 'Open again'],
			defaultId: 1,
			cancelId: 1
		});
		if (response === 0) {
			isCrashKnown = true;
			app.quit();
		} else if (!isClosing) window?.webContents.reload();
	});
	void window.loadURL(`${ORIGIN}/`);
}

// Two windows would write to the same drafts and the same open document.
if (!app.requestSingleInstanceLock()) {
	app.quit();
} else {
	app.on('second-instance', () => {
		if (!window) return openWindow();
		if (window.isMinimized()) window.restore();
		window.focus();
	});
	app.on('window-all-closed', () => {
		if (!isMac) app.quit();
	});
	app.on('before-quit', () => {
		isQuitting = true;
	});
	app.on('will-quit', () => lean?.close());
	void app.whenReady().then(async () => {
		const page = session.defaultSession;
		page.setPermissionRequestHandler((_contents, _permission, answer) => answer(false));
		page.setPermissionCheckHandler(() => false);
		// Its dictionaries would be downloaded, and nothing here may need the network.
		page.setSpellCheckerLanguages([]);
		page.setSpellCheckerEnabled(false);
		page.protocol.handle(SCHEME, ({ url }) => servePage(join(root, 'dist/page'), url));
		Menu.setApplicationMenu(Menu.buildFromTemplate(menu));
		// What an earlier run could not delete, such as after a crash. There is only one app at a time.
		await rm(install.work, { recursive: true, force: true }).catch(console.error);
		await mkdir(install.work, { recursive: true });
		damaged = await documents.load();
		openWindow();
		app.on('activate', () => {
			if (!window) openWindow();
		});
	});
}
