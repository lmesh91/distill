import adapter from '@sveltejs/adapter-auto';
import { sveltekit } from '@sveltejs/kit/vite';
import { defineConfig } from 'vite';
import { distillVersion } from './src/lib/version.ts';

// The relay to Lean. The browser suites start their own, each on another port.
const relay = { target: `ws://127.0.0.1:${process.env.LEAN_RELAY_PORT ?? 8081}`, ws: true };

export default defineConfig({
	define: { __DISTILL_VERSION__: JSON.stringify(distillVersion('web')) },
	server: {
		// Lets the ngrok tunnel forward Clerk webhooks to the dev server.
		allowedHosts: ['.ngrok-free.dev'],
		proxy: {
			'/lean': relay
		}
	},
	preview: {
		// The one address under which `scripts/try/start.sh` is reached from outside.
		allowedHosts: process.env.DISTILL_HOST ? [process.env.DISTILL_HOST] : [],
		proxy: {
			'/lean': relay
		}
	},
	plugins: [
		sveltekit({
			compilerOptions: {
				// Force runes mode for the project, except for libraries. Can be removed in svelte 6.
				runes: ({ filename }) =>
					filename.split(/[/\\]/).includes('node_modules') ? undefined : true
			},

			// adapter-auto only supports some environments, see https://svelte.dev/docs/kit/adapter-auto for a list.
			// If your environment is not supported, or you settled on a specific environment, switch out the adapter.
			// See https://svelte.dev/docs/kit/adapters for more information about adapters.
			adapter: adapter()
		})
	]
});
