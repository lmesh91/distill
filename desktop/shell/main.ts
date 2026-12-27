import {
	app,
	BrowserWindow,
	clipboard,
	dialog,
	ipcMain,
	Menu,
	protocol,
	session,
	shell,
	utilityProcess,
	type IpcMainEvent,
	type IpcMainInvokeEvent,
	type MenuItemConstructorOptions
} from 'electron';
import { accessSync, constants, mkdirSync } from 'node:fs';
import { mkdir, rm } from 'node:fs/promises';
import { release, totalmem } from 'node:os';
import { join } from 'node:path';
import type { Command, DeskNotice } from '../../src/lib/platform/platform.ts';
import { addressOf } from './links.ts';
import { NEW_ISSUE } from '../../src/lib/report.ts';
import { answerWith, pageNow, text } from './answer.ts';
import { fileFrom } from './arguments.ts';
import { CHANNELS } from './bridge.ts';
import { mayClose } from './closing.ts';
import { createLog, detailsOf } from './details.ts';
import { createDocuments, type Questions } from './documents.ts';
import { createDrafts } from './drafts.ts';
import { createFarDisk } from './files.ts';
import type { LeanInstall } from './lean.ts';
import { ORIGIN, SCHEME, servePage } from './page.ts';
import { startSession, type Session } from './session.ts';

// Tests keep their data apart from that of the person who runs them.
if (process.env.DISTILL_DATA) app.setPath('userData', process.env.DISTILL_DATA);

const log = createLog(join(app.getPath('userData'), 'log.txt'));
const complain = console.error;
console.error = (...values: unknown[]) => {
	complain(...values);
	log.add(values);
};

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
let protection = 'not known yet';

ipcMain.on(CHANNELS.connect, (event) => {
	const [port] = event.ports;
	if (!isPage(event) || !port) return;
	lean?.close();
	lean = startSession(port, {
		install,
		documents,
		onprotection: (now) => (protection = now),
		askToRun: (protection, isOwn) =>
			isOwn
				? warn(
						'Do you want Distill to check this document?',
						'You have written it here, so that is safe unless you copied programs into it from somewhere else. Distill only asks because it could not find out whether it can keep programs away from your files.',
						'Check it'
					)
				: warn(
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

/** The file that the system has asked the app to open, as for "Open with". The page asks for it when it begins, and when it hears `given`. */
const ownArguments = app.isPackaged ? 1 : 2;
let given = fileFrom(process.argv, process.cwd(), ownArguments);
function openGiven(path: string | undefined) {
	if (path === undefined) return;
	given = path;
	sayGiven();
}
/** Not while the window closes. If it stays open, it hears of it then. */
function sayGiven() {
	if (given !== undefined && window && !isClosing)
		toPage(CHANNELS.command, 'given' satisfies Command);
}
// macOS says it like this, also before the app is ready.
app.on('open-file', (event, path) => {
	event.preventDefault();
	openGiven(path);
	if (app.isReady() && hasBegun && !window) openWindow();
});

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
const files = createFarDisk(() => {
	const helper = utilityProcess.fork(join(root, 'dist/shell/helper.cjs'), [], {
		serviceName: 'Distill files'
	});
	return {
		send: (call) => helper.postMessage(call),
		listen(hear, ended) {
			helper.on('message', hear);
			helper.on('exit', ended);
		},
		kill: () => void helper.kill()
	};
});
const documents = createDocuments(join(app.getPath('userData'), 'documents.json'), questions, {
	drafts,
	onstate: (state) => toPage(CHANNELS.state, state),
	files,
	watch(path, run) {
		// This also sees a file that is replaced as a whole, and one on another computer. The next question waits for the last answer.
		let timer: NodeJS.Timeout | undefined;
		let isOver = false;
		let last: string | undefined;
		const look = async () => {
			const now = await files.stamp(path).catch(() => last);
			if (isOver) return;
			if (last !== undefined && now !== last) run();
			last = now;
			timer = setTimeout(look, 1000);
		};
		void look();
		return () => {
			isOver = true;
			clearTimeout(timer);
		};
	}
});

/** Answers the page, and nothing else that asks. */
function answer<T>(channel: string, what: (...values: unknown[]) => Promise<T> | T) {
	const run = answerWith(documents, what);
	ipcMain.handle(channel, (event, ...values) => {
		if (!isPage(event)) throw new Error('Only the page of the app is answered.');
		return run(values[0], ...values.slice(1));
	});
}

answer(CHANNELS.open, documents.open);
answer(CHANNELS.dropped, async (path) =>
	path === ''
		? { problem: 'This could not be opened. Choose “Open…” in the File menu.' }
		: documents.openAt(text(path))
);
answer(CHANNELS.openGiven, async () => {
	const path = given;
	given = undefined;
	return path === undefined ? undefined : documents.openAt(path);
});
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

answer(CHANNELS.put, () => {});
hear(CHANNELS.dismiss, (notice) => documents.dismiss(notice as DeskNotice));
answer(CHANNELS.list, documents.list);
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

const details = () =>
	detailsOf(
		{
			version: app.getVersion(),
			build: __DISTILL_VERSION__,
			platform: process.platform,
			release: process.platform === 'darwin' ? process.getSystemVersion() : release(),
			arch: process.arch,
			memory: totalmem(),
			protection
		},
		log.tail(10)
	);

/** Open a file or a folder with the system, or say where it is. */
async function showPath(path: string, message: string) {
	const problem = await shell.openPath(path);
	if (problem) await dialog.showMessageBox(window!, { type: 'info', message, detail: path });
}

async function showDrafts() {
	const folder = join(app.getPath('userData'), 'drafts');
	// There is none before the first draft.
	await mkdir(folder, { recursive: true }).catch(console.error);
	await showPath(folder, 'Your drafts are here:');
}

const licences = app.isPackaged
	? join(process.resourcesPath, 'licences.txt')
	: join(app.getAppPath(), 'dist/licences.txt');

async function showAbout() {
	const { response } = await dialog.showMessageBox(window!, {
		type: 'info',
		message: `Distill ${app.getVersion()}`,
		detail: details(),
		buttons: ['Close', 'Copy'],
		defaultId: 0,
		cancelId: 0
	});
	if (response === 1) await clipboard.writeText(details());
}

menu.push({
	label: 'Help',
	role: 'help',
	submenu: [
		command('Report a problem…', 'report'),
		{ label: 'Show my drafts', click: () => void showDrafts() },
		{ type: 'separator' },
		{ label: 'Licences', click: () => void showPath(licences, 'The licences are here:') },
		{ label: 'About this Distill', click: () => void showAbout() }
	]
});

// ── The window ──

protocol.registerSchemesAsPrivileged([
	{ scheme: SCHEME, privileges: { standard: true, secure: true, supportFetchAPI: true } }
]);

let isAskingAboutLink = false;
async function askAboutLink(link: string) {
	const address = addressOf(link);
	if (!address || isAskingAboutLink) return;
	isAskingAboutLink = true;
	try {
		const { response } = await dialog.showMessageBox(window!, {
			type: 'question',
			message: 'Open this link in your browser?',
			detail: address,
			buttons: ['Cancel', 'Open'],
			defaultId: 0,
			cancelId: 0
		});
		if (response === 1) await shell.openExternal(address);
	} finally {
		isAskingAboutLink = false;
	}
}

// The page stays the page: it opens no other one, here or in a new window, and embeds none.
app.on('web-contents-created', (_event, contents) => {
	contents.on('will-navigate', (event) => event.preventDefault());
	contents.on('will-frame-navigate', (event) => event.preventDefault());
	contents.on('will-attach-webview', (event) => event.preventDefault());
	contents.setWindowOpenHandler(({ url }) => {
		// The form for a report opens in the browser. A link in a document does if the person has seen where it leads.
		if (url.startsWith(`${NEW_ISSUE}?`)) void shell.openExternal(url);
		else void askAboutLink(url);
		return { action: 'deny' };
	});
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
	const onAnswer = (event: IpcMainEvent, answered: number, page: unknown) => {
		if (!isPage(event) || answered !== number) return;
		const { shown, waiting } = pageNow(page);
		// Otherwise something is only on the page, and the person is asked.
		if (documents.hear({ shown, waiting }).length === waiting.length) resolve('said');
	};
	const ask = () => contents.send(CHANNELS.closing, number);
	const onBegun = (event: IpcMainEvent) => {
		if (isPage(event)) ask();
	};
	contents.on('render-process-gone', onGone);
	ipcMain.on(CHANNELS.readyToClose, onAnswer);
	ipcMain.on(CHANNELS.begun, onBegun);
	ask();
	// Also if nobody waits for the answer any more.
	notHeld.push(onGone);
	return promise.finally(() => {
		contents.off('render-process-gone', onGone);
		ipcMain.off(CHANNELS.readyToClose, onAnswer);
		ipcMain.off(CHANNELS.begun, onBegun);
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
		hasFailedSince: documents.hasFailedSince,
		draftsAreWritten: drafts.settle,
		lost: documents.lost,
		lostWithoutFiles: documents.lostWithoutFiles,
		async save(id) {
			const result = await documents.save(id, undefined, false);
			if (result && 'problem' in result)
				await asking(() =>
					dialog.showMessageBox(window!, { type: 'error', message: result.problem })
				);
			return result !== undefined && 'name' in result && !result.isSlow;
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
		sayGiven();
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

/** Why the folder with the drafts cannot be used. Without this, the app would end and say nothing. */
function noPlace(): string | undefined {
	const folder = app.getPath('userData');
	try {
		mkdirSync(folder, { recursive: true });
		accessSync(folder, constants.W_OK);
		return undefined;
	} catch {
		return folder;
	}
}

let hasBegun = false;
const lockedOut = noPlace();
if (lockedOut !== undefined) {
	void app.whenReady().then(() => {
		dialog.showErrorBox(
			'Distill cannot keep your work',
			`Distill keeps drafts in ${lockedOut}, and may not write there. Make room on the disk, or allow it, and start Distill again.`
		);
		app.quit();
	});
} else if (!app.requestSingleInstanceLock()) {
	// Two windows would write to the same drafts and the same open document.
	app.quit();
} else {
	app.on('second-instance', (_event, values, folder) => {
		openGiven(fileFrom(values, folder, ownArguments));
		// While the first one is still starting, it opens its window itself.
		if (!hasBegun) return;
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
	app.on('will-quit', () => {
		lean?.close();
		files.end();
	});
	void app.whenReady().then(async () => {
		const page = session.defaultSession;
		// The page may copy when somebody clicks on "Copy". It may not read what was copied elsewhere, or anything else.
		const isAllowed = (permission: string) => permission === 'clipboard-sanitized-write';
		page.setPermissionRequestHandler((_contents, permission, answer) =>
			answer(isAllowed(permission))
		);
		page.setPermissionCheckHandler((_contents, permission) => isAllowed(permission));
		// Its dictionaries would be downloaded, and nothing here may need the network.
		page.setSpellCheckerLanguages([]);
		page.setSpellCheckerEnabled(false);
		page.protocol.handle(SCHEME, ({ url }) => servePage(join(root, 'dist/page'), url));
		Menu.setApplicationMenu(Menu.buildFromTemplate(menu));
		// What an earlier run could not delete, such as after a crash. There is only one app at a time.
		await rm(install.work, { recursive: true, force: true }).catch(console.error);
		// If this fails, Lean does not start and says so. The author's text is there anyway.
		await mkdir(install.work, { recursive: true }).catch(console.error);
		damaged = await documents.load().catch((error) => {
			console.error(error);
			return [];
		});
		if (given !== undefined) {
			// So that the document from the last time does not go to Lean first. If this does not work, the page tries again and says why not.
			const path = given;
			let isLate = false;
			const opened = await Promise.race([
				documents.openAt(path, () => !isLate).catch(() => undefined),
				// A drive can hang, and somebody who sees no window clicks again.
				new Promise<undefined>((resolve) => setTimeout(resolve, 2000))
			]);
			isLate = true;
			// Another one can have come meanwhile.
			if (opened && !('problem' in opened) && given === path) given = undefined;
		}
		hasBegun = true;
		openWindow();
		app.on('activate', () => {
			if (!window) openWindow();
		});
	});
}
