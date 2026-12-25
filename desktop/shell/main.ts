import {
	app,
	BrowserWindow,
	dialog,
	ipcMain,
	Menu,
	protocol,
	session,
	type IpcMainEvent,
	type IpcMainInvokeEvent,
	type MenuItemConstructorOptions
} from 'electron';
import { mkdir, rm } from 'node:fs/promises';
import { join } from 'node:path';
import type { Command, OpenAtClosing } from '../../src/lib/platform/platform.ts';
import { CHANNELS } from './bridge.ts';
import { mayClose } from './closing.ts';
import { createDocuments } from './documents.ts';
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

const documents = createDocuments(join(app.getPath('userData'), 'documents.json'), {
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
	mayReplace: (name) =>
		warn(
			`${name} was changed by another program.`,
			'If you save now, those changes are lost. To keep both, choose “Save as…” in the File menu.',
			'Replace'
		),
	mayRisk: (name) =>
		warn(
			`${name} cannot be saved safely where it is.`,
			'Distill may not put a new file into this folder, so it would have to write over the old text. If the disk is full or the computer stops meanwhile, both are lost.',
			'Save anyway'
		)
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

answer(CHANNELS.open, () => documents.open());
answer(CHANNELS.dropped, async (path) =>
	path === ''
		? { problem: 'This could not be opened. Choose “Open…” in the File menu.' }
		: documents.openAt(text(path))
);
answer(CHANNELS.reopen, (id) => documents.reopen(text(id)));
answer(CHANNELS.look, (id, now) => documents.look(text(id), text(now)));
answer(CHANNELS.save, (id, name, now, isElsewhere) =>
	documents.save(text(id), text(name), text(now), isElsewhere === true)
);
answer(CHANNELS.export, (name, now) => documents.export(text(name), text(now)));

// ── Drafts ──

const drafts = createDrafts(join(app.getPath('userData'), 'drafts'), (problem) =>
	window?.webContents.send(CHANNELS.draftProblem, problem)
);
ipcMain.on(CHANNELS.readDrafts, (event) => {
	event.returnValue = isPage(event) ? drafts.all() : [];
	if (drafts.problem()) event.sender.send(CHANNELS.draftProblem, drafts.problem());
});
ipcMain.on(CHANNELS.setDraft, (event, key: unknown, value: unknown) => {
	if (isPage(event) && typeof key === 'string' && typeof value === 'string') drafts.set(key, value);
});
ipcMain.on(CHANNELS.removeDraft, (event, key: unknown) => {
	if (isPage(event) && typeof key === 'string') drafts.remove(key);
});

// ── The menu ──

const isMac = process.platform === 'darwin';

function command(label: string, name: Command, accelerator?: string): MenuItemConstructorOptions {
	return { label, accelerator, click: () => window?.webContents.send(CHANNELS.command, name) };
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

/** The page's answer to what it is asked before the window closes. */
function askPage(what: 'keep' | 'save'): Promise<OpenAtClosing> {
	return new Promise((resolve) => {
		const contents = window?.webContents;
		if (!contents || contents.isCrashed()) return resolve({ draftId: '', isInFile: false });
		ipcMain.once(CHANNELS.readyToClose, (event, open) => {
			const isInFile = isPage(event) && open?.isInFile === true;
			resolve({ draftId: String(open?.draftId ?? ''), isInFile });
		});
		contents.send(CHANNELS.closing, what);
	});
}

let isQuitting = false;
let isClosing = false;

async function closeWindow() {
	if (isClosing) return;
	isClosing = true;
	const may = await mayClose({
		askPage,
		filesAreSaved: documents.settle,
		writeDrafts: async () =>
			(await drafts.settle()).flatMap(
				(key) => /^distill:draft:[^:]*:(.*)@[^@]*$/.exec(key)?.[1] ?? []
			),
		async askAboutLoss(whose) {
			if (whose === 'others') {
				const isAgreed = await warn(
					'Not all of your drafts are kept.',
					'Distill cannot write to the disk. The document that you see is safe, but the last changes to another one are not. You find it in the File menu, and can save it to a file.',
					'Close anyway'
				);
				return isAgreed ? 'discard' : 'cancel';
			}
			const { response } = await dialog.showMessageBox(window!, {
				type: 'warning',
				message: 'Your last changes are not kept.',
				detail:
					'Distill cannot write to the disk, so there is no draft of them. If you do not save the document to a file, they are lost.',
				buttons: ['Save…', 'Cancel', 'Close without saving'],
				defaultId: 0,
				cancelId: 1
			});
			return (['save', 'cancel', 'discard'] as const)[response];
		},
		askToWait: async () =>
			!(await warn(
				'Distill is still saving.',
				'The disk or the network is slow. If you close now, the file may not have your last changes.',
				'Close anyway'
			))
	}).catch((error) => {
		console.error(error);
		return true;
	});
	ipcMain.removeAllListeners(CHANNELS.readyToClose);
	isClosing = false;
	if (!may) return void (isQuitting = false);
	window?.destroy();
	if (isQuitting) app.quit();
}

function openWindow() {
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
	window.on('closed', () => {
		window = undefined;
	});
	window.webContents.on('render-process-gone', async (_event, { reason }) => {
		if (reason === 'clean-exit') return;
		const { response } = await dialog.showMessageBox({
			type: 'error',
			message: 'The window of Distill stopped working.',
			detail: 'Your text is kept as a draft, and is there when the window opens again.',
			buttons: ['Quit', 'Open again'],
			defaultId: 1,
			cancelId: 1
		});
		if (response === 0) app.quit();
		else window?.webContents.reload();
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
		await drafts.load();
		openWindow();
		app.on('activate', () => {
			if (!window) openWindow();
		});
	});
}
