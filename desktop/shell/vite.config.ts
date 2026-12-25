import { builtinModules } from 'node:module';
import { defineConfig } from 'vite';

/** The program around the page. It is bundled, so the package needs no `node_modules`. */
export default defineConfig({
	publicDir: false,
	build: {
		ssr: true,
		outDir: 'dist/shell',
		target: 'node24',
		minify: false,
		rolldownOptions: {
			input: { main: 'shell/main.ts', preload: 'shell/preload.ts' },
			external: ['electron', ...builtinModules, /^node:/],
			// A sandboxed preload script can only be a single CommonJS file.
			output: { format: 'cjs', entryFileNames: '[name].cjs' }
		}
	},
	ssr: { noExternal: true }
});
