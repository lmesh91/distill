import { existsSync, mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import type { Plugin } from 'vite';

const FILE = 'dist/licences.txt';
const RULE = `\n\n${'='.repeat(80)}\n\n`;

/** The folder of the npm package that a file is in */
function packageOf(id: string): string | undefined {
	const parts = id.split('?')[0].split(/[/\\]/);
	const at = parts.lastIndexOf('node_modules');
	if (at < 0) return undefined;
	return parts.slice(0, at + (parts[at + 1].startsWith('@') ? 3 : 2)).join('/');
}

function licenceOf(folder: string): string {
	const { name, version, license } = JSON.parse(readFileSync(join(folder, 'package.json'), 'utf8'));
	const files = readdirSync(folder).filter((f) => /^(?:licen[cs]e|copying|notice|ofl)/i.test(f));
	// Its licence asks for that text wherever the package goes.
	if (files.length === 0) throw new Error(`${name} has no text of its licence (${license})`);
	const texts = files.map((f) => readFileSync(join(folder, f), 'utf8').trim());
	return `${name} ${version} (${license})\n\n${texts.join('\n\n')}`;
}

/**
 * Writes down the licences of all packages and fonts that are in the page of the app. The build knows which ones these are, so the list cannot be
 * out of date.
 */
export function licences(): Plugin {
	const packages = new Set<string>();
	return {
		name: 'licences',
		generateBundle() {
			for (const id of this.getModuleIds()) {
				const folder = packageOf(id);
				if (folder && existsSync(join(folder, 'package.json'))) packages.add(folder);
			}
			const parts = [
				'Distill is used under the Apache License 2.0. Lean and its library, Electron and Chromium come with their own licences, which are in the folder ' +
					'of the app. This is what else is in it.',
				`Distill Mono, the font of the Lean editor\n\n${readFileSync('../src/lib/assets/fonts/OFL.txt', 'utf8').trim()}`,
				...[...packages].map(licenceOf).sort((a, b) => a.localeCompare(b))
			];
			mkdirSync(dirname(FILE), { recursive: true });
			writeFileSync(FILE, parts.join(RULE) + '\n');
		}
	};
}
