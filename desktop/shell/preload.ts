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

const bridge: Bridge = {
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
		put: (...text) => ipcRenderer.invoke(CHANNELS.put, ...text),
		onState: (run) => listen(CHANNELS.state, run),
		dismiss: (notice) => ipcRenderer.send(CHANNELS.dismiss, notice),
		list: () => ipcRenderer.invoke(CHANNELS.list),
		openDraft: (id) => ipcRenderer.invoke(CHANNELS.openDraft, id),
		remove: (id) => ipcRenderer.invoke(CHANNELS.removeDraft, id),
		showDamaged: () => ipcRenderer.send(CHANNELS.showDamaged),
		open: () => ipcRenderer.invoke(CHANNELS.open),
		openFileOf: (id) => ipcRenderer.invoke(CHANNELS.openFileOf, id),
		openDropped: (file) => ipcRenderer.invoke(CHANNELS.dropped, webUtils.getPathForFile(file)),
		save: (...document) => ipcRenderer.invoke(CHANNELS.save, ...document),
		export: (name, text) => ipcRenderer.invoke(CHANNELS.export, name, text)
	},
	onClosing({ hold, letGo }) {
		answerClosing = async (number) => {
			await hold();
			ipcRenderer.send(CHANNELS.readyToClose, number);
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
