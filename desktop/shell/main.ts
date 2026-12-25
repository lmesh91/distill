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
import type { Command } from '../../src/lib/platform/platform.ts';
import { CHANNELS } from './bridge.ts';
import { createDocuments } from './documents.ts';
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

/** What the person has just opened. */
const opened = new Set<string>();

ipcMain.on(CHANNELS.connect, (event) => {
	const [port] = event.ports;
	if (!isPage(event) || !port) return;
	lean?.close();
	lean = startSession(port, {
		install,
		documents,
		isExpected: (document) => document !== undefined && opened.delete(document),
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

async function expected(file: ReturnType<typeof documents.open>) {
	const result = await file;
	if (result && 'id' in result) opened.add(result.id);
	return result;
}

answer(CHANNELS.open, () => expected(documents.open()));
answer(CHANNELS.reopen, (id) => expected(documents.reopen(text(id))));
answer(CHANNELS.look, (id, now) => documents.look(text(id), text(now)));
answer(CHANNELS.save, (id, name, now, isElsewhere) =>
	documents.save(text(id), text(name), text(now), isElsewhere === true)
);
answer(CHANNELS.export, (name, now) => documents.export(text(name), text(now)));

// ── Drafts ──

ipcMain.on(CHANNELS.flush, (event) => {
	if (isPage(event)) session.defaultSession.flushStorageData();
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
		openWindow();
		app.on('activate', () => {
			if (!window) openWindow();
		});
	});
}
