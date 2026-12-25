import { contextBridge, ipcRenderer, type IpcRendererEvent } from 'electron';
import type { Bridge } from './bridge.ts';

function listen<T extends unknown[]>(channel: string, run: (...values: T) => void): () => void {
	const listener = (_event: IpcRendererEvent, ...values: unknown[]) => run(...(values as T));
	ipcRenderer.on(channel, listener);
	return () => ipcRenderer.off(channel, listener);
}

let servers = 0;

const bridge: Bridge = {
	startLean(onmessage, onend) {
		const id = ++servers;
		const stopListening = [
			listen<[number, string]>('lean:message', (of, message) => {
				if (of === id) onmessage(message);
			}),
			listen<[number, string]>('lean:end', (of, reason) => {
				if (of !== id) return;
				stopListening.forEach((stop) => stop());
				onend(reason);
			})
		];
		ipcRenderer.send('lean:start', id);
		return {
			send: (message) => ipcRenderer.send('lean:send', id, message),
			stop() {
				stopListening.forEach((stop) => stop());
				ipcRenderer.send('lean:stop', id);
			}
		};
	},
	openFile: () => ipcRenderer.invoke('file:open'),
	saveFile: (name, text, place) => ipcRenderer.invoke('file:save', name, text, place),
	flush: () => ipcRenderer.send('storage:flush'),
	onCommand: (run) => listen('command', run)
};

contextBridge.exposeInMainWorld('distill', bridge);
