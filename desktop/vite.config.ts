import { sveltekit } from '@sveltejs/kit/vite';
import { defineConfig } from 'vite';
import { distillVersion } from '../src/lib/version.ts';
import { licences } from './scripts/licences.ts';

const out = 'dist/page';

/** The page of the app: the components of the site, with routes of its own and no server. */
export default defineConfig({
	define: { __DISTILL_VERSION__: JSON.stringify(distillVersion('desktop')) },
	plugins: [
		sveltekit({
			compilerOptions: {
				runes: ({ filename }) =>
					filename.split(/[/\\]/).includes('node_modules') ? undefined : true
			},
			files: {
				lib: '../src/lib',
				// None. What is in the site's folder are the sounds of the game.
				assets: 'app/static',
				appTemplate: '../src/app.html',
				routes: 'app/routes'
			},
			adapter: {
				name: 'files-for-the-app',
				adapt(builder) {
					builder.rimraf(out);
					builder.writeClient(out);
					builder.writePrerendered(out);
				}
			}
		}),
		licences()
	]
});
