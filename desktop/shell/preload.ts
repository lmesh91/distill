import { contextBridge, ipcRenderer, webUtils, type IpcRendererEvent } from 'electron';
import { CHANNELS, type Bridge, type ToPage } from './bridge.ts';

function listen<T>(channel: string, run: (value: T) => void): () => void {
	const listener = (_event: IpcRendererEvent, value: T) => run(value);
	ipcRenderer.on(channel, listener);
	return () => ipcRenderer.off(channel, listener);
}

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
		put: (...text) => ipcRenderer.send(CHANNELS.put, ...text),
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
		const ends = [
			listen(CHANNELS.closing, async (number) => {
				await hold();
				ipcRenderer.send(CHANNELS.readyToClose, number);
			}),
			listen(CHANNELS.stay, letGo)
		];
		return () => ends.forEach((end) => end());
	},
	onCommand: (run) => listen(CHANNELS.command, run)
};

contextBridge.exposeInMainWorld('distill', bridge);
