import type { Files, OpenedFile, Platform } from './platform.ts';

const files: Files = {
	hasPlaces: false,
	open: () =>
		new Promise<OpenedFile | undefined>((resolve, reject) => {
			const input = document.createElement('input');
			input.type = 'file';
			input.accept = '.lean,.txt';
			input.onchange = () => {
				const file = input.files?.[0];
				if (!file) return resolve(undefined);
				file.text().then(
					(text) => resolve({ name: file.name, text }),
					() => reject(new Error(`${file.name} could not be read.`))
				);
			};
			input.oncancel = () => resolve(undefined);
			input.click();
		}),
	async save(name, text) {
		const url = URL.createObjectURL(new Blob([text], { type: 'text/plain;charset=utf-8' }));
		const link = document.createElement('a');
		link.href = url;
		link.download = name;
		link.click();
		setTimeout(() => URL.revokeObjectURL(url), 10_000);
		return { name };
	}
};

/** The site: Lean is behind the relay, files are chosen and downloaded, and each tab has its own open draft. */
export const web: Platform = {
	connectToLean: () =>
		new WebSocket(`${location.protocol === 'https:' ? 'wss' : 'ws'}://${location.host}/lean`),
	files,
	drafts: () => localStorage,
	openDraft: () => sessionStorage,
	keeper: { name: 'This browser', where: 'in this browser' }
};
