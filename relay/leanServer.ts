import { spawn } from 'node:child_process';
import { StreamMessageReader, StreamMessageWriter } from 'vscode-jsonrpc/node';

/** Lean waits this long after an edit before it says anything about the text, 200 ms if nobody says it. Most sentences are checked in less than that. */
export const SERVER_OPTIONS = ['-Dserver.reportDelayMs=20'];

export interface LeanCommand {
	command: string;
	args: string[];
	cwd: string | URL;
	env: NodeJS.ProcessEnv;
	/**
	 * Stop everything that the command has started, and not only the command. Bubblewrap needs this: if it is killed
	 * while it sets up, the process inside waits for it for ever. Windows has no such groups.
	 */
	isGroup?: boolean;
}

export interface LeanServerCallbacks {
	/** One LSP message as JSON. */
	onmessage: (message: string) => void;
	/** Lean ended, or did not start. Nothing is called after this. */
	onend: (reason: string) => void;
	/** What Lean prints besides its messages. It goes to our own output, too. */
	onoutput?: (text: string) => void;
}

/** Start a Lean language server. LSP messages are passed on unchanged in both directions, as JSON. */
export function startLeanServer(
	{ command, args, cwd, env, isGroup = false }: LeanCommand,
	{ onmessage, onend, onoutput }: LeanServerCallbacks
) {
	const hasGroup = isGroup && process.platform !== 'win32';
	const lean = spawn(command, args, {
		cwd,
		env,
		// Not `inherit`: a program that Lean runs could open the file again that our own output goes to.
		stdio: ['pipe', 'pipe', 'pipe'],
		windowsHide: true,
		detached: hasGroup
	});
	const kill = () => {
		if (!hasGroup || lean.pid === undefined) return void lean.kill();
		try {
			process.kill(-lean.pid, 'SIGKILL');
		} catch {
			// It has ended already.
		}
	};
	const reader = new StreamMessageReader(lean.stdout);
	const writer = new StreamMessageWriter(lean.stdin);
	lean.stderr.on('data', (data) => {
		process.stderr.write(data);
		onoutput?.(data.toString());
	});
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
		pid: lean.pid,
		/** Throws if `message` is not JSON. */
		send(message: string): void {
			writer.write(JSON.parse(message)).catch(() => {
				end('Lean exited');
				kill();
			});
		},
		/** Killing the server closes the input of the Lean processes that it started, which ends them. */
		stop(): void {
			ended = true;
			kill();
		}
	};
}
export type LeanServer = ReturnType<typeof startLeanServer>;
