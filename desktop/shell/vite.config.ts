import { builtinModules } from 'node:module';
import { defineConfig } from 'vite';
import { distillVersion } from '../../src/lib/version.ts';

/**
 * The program around the page, or with `--mode preload` its preload script, and with `--mode helper` the process for the author's files. They are
 * built apart, since a sandboxed preload script can only be a single file. All are bundled, so the package needs no `node_modules`.
 */
export default defineConfig(({ mode }) => ({
	publicDir: false,
	define: { __DISTILL_VERSION__: JSON.stringify(distillVersion('desktop')) },
	build: {
		ssr: true,
		outDir: 'dist/shell',
		emptyOutDir: false,
		target: 'node24',
		minify: false,
		rolldownOptions: {
			input: mode === 'preload' || mode === 'helper' ? `shell/${mode}.ts` : 'shell/main.ts',
			external: ['electron', ...builtinModules, /^node:/],
			output: { format: 'cjs', entryFileNames: '[name].cjs' }
		}
	},
	ssr: { noExternal: true }
}));
