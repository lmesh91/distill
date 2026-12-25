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
import type { LeanServer } from '../../relay/leanServer.ts';
import type { Command } from '../../src/lib/platform/platform.ts';
import { createFiles } from './files.ts';
import { findConfinement, startLean, type LeanInstall } from './lean.ts';
import { ORIGIN, SCHEME, servePage } from './page.ts';

// Tests keep their data apart from that of the person who runs them.
if (process.env.DISTILL_DATA) app.setPath('userData', process.env.DISTILL_DATA);

const root = app.getAppPath();
const lean = app.isPackaged ? join(process.resourcesPath, 'lean') : join(root, 'dist/lean');
const install: LeanInstall = {
	toolchain: join(lean, 'toolchain'),
	packages: join(lean, 'packages'),
	work: join(app.getPath('userData'), 'lean')
};

let window: BrowserWindow | undefined;

/** Only the page of the app may ask for something, and nothing that is shown inside it. */
function isPage({ senderFrame }: IpcMainEvent | IpcMainInvokeEvent): boolean {
	return senderFrame?.parent === null && senderFrame.origin === ORIGIN;
}

// ── Lean ──

let confinement: ReturnType<typeof findConfinement>;
const isConfined = async () => (await confinement) !== undefined;

/** The servers that run or are about to, by the numbers that the page gave them. */
const servers = new Map<number, Promise<LeanServer>>();

/** The page puts "Disconnected:" before it, and has room for a few words. */
const stopped = `press ${process.platform === 'darwin' ? '⌘R' : 'Ctrl+R'} to check proofs again`;

function stopServer(id: number) {
	const server = servers.get(id);
	servers.delete(id);
	void server?.then((s) => s.stop());
}

function stopServers() {
	for (const id of [...servers.keys()]) stopServer(id);
}

ipcMain.on('lean:start', (event, id: number) => {
	if (!isPage(event) || typeof id !== 'number' || servers.has(id)) return;
	const page = event.sender;
	const say = (channel: string, text: string) => {
		if (servers.has(id) && !page.isDestroyed()) page.send(channel, id, text);
	};
	const onend = () => {
		say('lean:end', stopped);
		servers.delete(id);
	};
	const server = confinement.then((found) =>
		startLean(install, found, { onmessage: (message) => say('lean:message', message), onend })
	);
	servers.set(id, server);
	server.catch((error) => {
		console.error(error);
		onend();
	});
});

ipcMain.on('lean:send', (event, id: number, message: string) => {
	if (!isPage(event) || typeof message !== 'string') return;
	servers.get(id)?.then(
		(server) => server.send(message),
		() => {}
	);
});

ipcMain.on('lean:stop', (event, id: number) => {
	if (isPage(event)) stopServer(id);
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

const files = createFiles(
	join(app.getPath('userData'), 'files.json'),
	{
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
		mayRun: (name) =>
			warn(
				`Do you trust the author of ${name}?`,
				'A file with proofs can also contain programs. They run as soon as Distill checks the file, and they can read, change and delete everything that you can on this computer. Only open files from people you trust.',
				'Open'
			),
		mayReplace: (name) =>
			warn(
				`${name} was changed by another program.`,
				'If you save now, those changes are lost.',
				'Replace'
			)
	},
	isConfined
);

ipcMain.handle('file:open', (event) => (isPage(event) ? files.open() : undefined));
ipcMain.handle('file:save', (event, name: unknown, text: unknown, place: unknown) => {
	if (!isPage(event) || typeof name !== 'string' || typeof text !== 'string') return undefined;
	return files.save(name, text, typeof place === 'string' ? place : undefined);
});

// ── Drafts ──

ipcMain.on('storage:flush', (event) => {
	if (isPage(event)) session.defaultSession.flushStorageData();
});

// ── The menu ──

const isMac = process.platform === 'darwin';

function command(label: string, name: Command, accelerator?: string): MenuItemConstructorOptions {
	return { label, accelerator, click: () => window?.webContents.send('command', name) };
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
			{
				label: 'Restart the proof checker',
				accelerator: 'CmdOrCtrl+R',
				// The page starts Lean, and goes on with the draft that is open.
				click: () => window?.webContents.reload()
			},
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
			autoplayPolicy: 'document-user-activation-required',
			devTools: !app.isPackaged
		}
	});
	window.once('ready-to-show', () => window?.show());
	window.on('closed', () => {
		window = undefined;
		stopServers();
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
	app.on('will-quit', stopServers);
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
		confinement = findConfinement(install);
		openWindow();
		app.on('activate', () => {
			if (!window) openWindow();
		});
	});
}
