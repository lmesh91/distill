import { WebSocketServer } from 'ws';
import { SERVER_OPTIONS, startLeanServer } from './leanServer.ts';

const port = Number(process.env.LEAN_RELAY_PORT ?? 8081);

const wss = new WebSocketServer({
	host: '127.0.0.1',
	port,
	path: '/lean',
	// Lean code can run arbitrary programs and any website can open a WebSocket to localhost,
	// so only accept pages served from this machine, or from the one address that `scripts/try/start.sh` has outside.
	verifyClient: ({ origin }: { origin: string }) =>
		['localhost', '127.0.0.1', '[::1]', process.env.DISTILL_HOST].includes(
			URL.parse(origin)?.hostname ?? ''
		)
});

// Each connection gets its own language server running in the Lean project, so the project's
// toolchain and imports are used. LSP messages are forwarded unchanged in both directions.
wss.on('connection', (ws) => {
	const lean = startLeanServer(
		{
			command: 'lake',
			args: ['serve', '--', ...SERVER_OPTIONS],
			cwd: new URL('../lean/', import.meta.url),
			env: { ...process.env, LEAN_ABORT_ON_PANIC: process.env.LEAN_ABORT_ON_PANIC ?? '1' }
		},
		{
			onmessage: (message) => ws.send(message),
			onend: (reason) => ws.close(1011, reason)
		}
	);
	ws.on('message', (data) => {
		try {
			lean.send(data.toString());
		} catch {
			ws.close(1007, 'Expected JSON');
		}
	});
	ws.on('close', lean.stop);
	ws.on('error', console.error);
});

wss.on('listening', () => console.log(`Lean relay listening on ws://127.0.0.1:${port}/lean`));
