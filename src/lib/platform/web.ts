import type { ChosenFile, Files, Platform } from './platform.ts';

function download(name: string, text: string) {
	const url = URL.createObjectURL(new Blob([text], { type: 'text/plain;charset=utf-8' }));
	const link = document.createElement('a');
	link.href = url;
	link.download = name;
	link.click();
	setTimeout(() => URL.revokeObjectURL(url), 10_000);
	return Promise.resolve({ name });
}

const files: Files = {
	open: () =>
		new Promise<ChosenFile | undefined>((resolve) => {
			const input = document.createElement('input');
			input.type = 'file';
			input.accept = '.lean,.txt';
			input.onchange = () => {
				const file = input.files?.[0];
				if (!file) return resolve(undefined);
				resolve({
					read: () =>
						file.text().then(
							(text) => ({ name: file.name, text }),
							() => {
								throw new Error(`${file.name} could not be read.`);
							}
						)
				});
			};
			input.oncancel = () => resolve(undefined);
			input.click();
		}),
	save: ({ name, text }) => download(name, text),
	export: download
};

/** The site: Lean is behind the relay, files are chosen and downloaded, and each tab has its own open draft. */
export const web: Platform = {
	connectToLean: () =>
		new WebSocket(`${location.protocol === 'https:' ? 'wss' : 'ws'}://${location.host}/lean`),
	noConnection: 'Is the relay running?',
	files,
	drafts: () => localStorage,
	openDraft: () => sessionStorage,
	keeper: { name: 'This browser', where: 'in this browser' }
};
