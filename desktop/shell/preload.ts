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
	openFile: () => ipcRenderer.invoke(CHANNELS.open),
	openDropped: (file) => ipcRenderer.invoke(CHANNELS.dropped, webUtils.getPathForFile(file)),
	reopenFile: (id) => ipcRenderer.invoke(CHANNELS.reopen, id),
	saveFile: (...file) => ipcRenderer.invoke(CHANNELS.save, ...file),
	exportFile: (name, text) => ipcRenderer.invoke(CHANNELS.export, name, text),
	lookAtFile: (id, text) => ipcRenderer.invoke(CHANNELS.look, id, text),
	drafts: {
		all: () => ipcRenderer.sendSync(CHANNELS.readDrafts),
		set: (key, value) => ipcRenderer.send(CHANNELS.setDraft, key, value),
		remove: (key) => ipcRenderer.send(CHANNELS.removeDraft, key),
		onProblem: (run) => listen(CHANNELS.draftProblem, run)
	},
	onClosing: (run) =>
		listen<'keep' | 'save'>(CHANNELS.closing, async (what) =>
			ipcRenderer.send(CHANNELS.readyToClose, await run(what).catch(() => undefined))
		),
	onCommand: (run) => listen(CHANNELS.command, run)
};

contextBridge.exposeInMainWorld('distill', bridge);
