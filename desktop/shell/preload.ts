import { contextBridge, ipcRenderer, webUtils, type IpcRendererEvent } from 'electron';
import { CHANNELS, type Bridge, type ToPage } from './bridge.ts';

function listen<T>(channel: string, run: (value: T) => void): () => void {
	const listener = (_event: IpcRendererEvent, value: T) => run(value);
	ipcRenderer.on(channel, listener);
	return () => ipcRenderer.off(channel, listener);
}

/** The window can be asked to close before the page is there to answer. Then the page answers as soon as it is. */
let answerClosing: ((number: number) => Promise<void>) | undefined;
let askedToClose: number | undefined;
listen<number>(CHANNELS.closing, (number) => {
	askedToClose = number;
	void answerClosing?.(number);
});
listen(CHANNELS.stay, () => (askedToClose = undefined));
// What was asked while the page before this one went is lost with it, so it is asked again.
ipcRenderer.send(CHANNELS.begun);

const bridge: Bridge = {
	isTested: Boolean(process.env.DISTILL_DATA),
	startLean(onmessage) {
		// The port belongs to this page. When the page goes, also in a reload, it closes, and its Lean ends.
		const { port1, port2 } = new MessageChannel();
		port1.onmessage = ({ data }: MessageEvent<ToPage>) => onmessage(data);
		ipcRenderer.postMessage(CHANNELS.connect, null, [port2]);
		return {
			send: (message) => port1.postMessage(message),
			stop: () => port1.close()
		};
	},
	desk: {
		opening: () => ipcRenderer.sendSync(CHANNELS.opening) ?? undefined,
		put: (page) => ipcRenderer.invoke(CHANNELS.put, page),
		onState: (run) => listen(CHANNELS.state, run),
		dismiss: (notice) => ipcRenderer.send(CHANNELS.dismiss, notice),
		list: (page) => ipcRenderer.invoke(CHANNELS.list, page),
		openDraft: (page, id) => ipcRenderer.invoke(CHANNELS.openDraft, page, id),
		remove: (page, id) => ipcRenderer.invoke(CHANNELS.removeDraft, page, id),
		showDamaged: () => ipcRenderer.send(CHANNELS.showDamaged),
		open: (page) => ipcRenderer.invoke(CHANNELS.open, page),
		openFileOf: (page, id) => ipcRenderer.invoke(CHANNELS.openFileOf, page, id),
		openDropped: (page, file) =>
			ipcRenderer.invoke(CHANNELS.dropped, page, webUtils.getPathForFile(file)),
		openGiven: (page) => ipcRenderer.invoke(CHANNELS.openGiven, page),
		save: (page, ...document) => ipcRenderer.invoke(CHANNELS.save, page, ...document),
		export: (page, name, text) => ipcRenderer.invoke(CHANNELS.export, page, name, text)
	},
	onClosing({ hold, letGo }) {
		answerClosing = async (number) => {
			ipcRenderer.send(CHANNELS.readyToClose, number, await hold());
		};
		if (askedToClose !== undefined) void answerClosing(askedToClose);
		const end = listen(CHANNELS.stay, letGo);
		return () => {
			answerClosing = undefined;
			end();
		};
	},
	onCommand: (run) => listen(CHANNELS.command, run)
};

contextBridge.exposeInMainWorld('distill', bridge);
