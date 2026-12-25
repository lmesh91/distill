import { spawn } from 'node:child_process';
import { StreamMessageReader, StreamMessageWriter } from 'vscode-jsonrpc/node';

export interface LeanCommand {
	command: string;
	args: string[];
	cwd: string | URL;
	env: NodeJS.ProcessEnv;
}

export interface LeanServerCallbacks {
	/** One LSP message as JSON. */
	onmessage: (message: string) => void;
	/** Lean ended, or did not start. Nothing is called after this. */
	onend: (reason: string) => void;
}

/** Start a Lean language server. LSP messages are passed on unchanged in both directions, as JSON. */
export function startLeanServer(
	{ command, args, cwd, env }: LeanCommand,
	{ onmessage, onend }: LeanServerCallbacks
) {
	const lean = spawn(command, args, {
		cwd,
		env,
		stdio: ['pipe', 'pipe', 'inherit'],
		windowsHide: true
	});
	const reader = new StreamMessageReader(lean.stdout);
	const writer = new StreamMessageWriter(lean.stdin);
	let ended = false;
	const end = (reason: string) => {
		if (ended) return;
		ended = true;
		onend(reason);
	};

	reader.listen((message) => {
		if (!ended) onmessage(JSON.stringify(message));
	});
	lean.on('error', (error) => {
		console.error(`Cannot start Lean: ${error.message}`);
		end('Cannot start Lean');
	});
	lean.on('exit', () => end('Lean exited'));

	return {
		/** Throws if `message` is not JSON. */
		send(message: string): void {
			writer.write(JSON.parse(message)).catch(() => {
				end('Lean exited');
				lean.kill();
			});
		},
		/** Killing the server closes the input of the Lean processes that it started, which ends them. */
		stop(): void {
			ended = true;
			lean.kill();
		}
	};
}
export type LeanServer = ReturnType<typeof startLeanServer>;
