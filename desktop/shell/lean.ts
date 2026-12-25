import { existsSync } from 'node:fs';
import { mkdtemp, realpath, rm, writeFile } from 'node:fs/promises';
import { join } from 'node:path';
import {
	startLeanServer,
	type LeanCommand,
	type LeanServer,
	type LeanServerCallbacks
} from '../../relay/leanServer.ts';
import { sandboxArgs } from '../../src/lib/server/leanSandbox.ts';

/** Lean and Distill's Lean package, as `scripts/stage-lean.ts` lays them out. */
export interface LeanInstall {
	toolchain: string;
	packages: string;
	/** Where the folders go that Lean may write to, one for each server. */
	work: string;
}

/** Distill's Lean code, compiled. Lean finds the function to call by the name of the file. */
export const PLUGIN = {
	linux: 'libDistill_Distill.so',
	darwin: 'libDistill_Distill.dylib',
	win32: 'Distill_Distill.dll'
}[process.platform as 'linux' | 'darwin' | 'win32'];

/** How to run Lean so that it can only read itself, and only write to a folder of its own. */
export type Confinement = (
	install: LeanInstall,
	scratch: string,
	args: (packages: string) => string[]
) => Pick<LeanCommand, 'command' | 'args'>;

const TIME_ZONE = '/etc/localtime';

/** The same sandbox that the site has for submissions, without its limits on memory and time. */
const bubblewrap: Confinement = ({ toolchain, packages }, scratch, args) => ({
	command: 'bwrap',
	args: sandboxArgs(
		{ toolchain, imports: [packages] },
		{
			command: ['/toolchain/bin/lean', ...args('/imports/0')],
			scratch,
			// Lean's language server does not start without the time zone.
			readOnly: existsSync(TIME_ZONE) ? [[TIME_ZONE, TIME_ZONE]] : []
		}
	)
});

/** What macOS has for this. Everything that is not named here is refused, such as the network. */
const SEATBELT = `(version 1)
(deny default)
(import "system.sb")
(allow process-fork)
(allow process-exec (subpath (param "TOOLCHAIN")))
(allow signal (target same-sandbox))
(allow sysctl-read)
(allow file-read-metadata)
(allow file-read*
	(subpath (param "TOOLCHAIN"))
	(subpath (param "PACKAGES"))
	(subpath (param "SCRATCH"))
	(literal "/private/etc/localtime")
	(subpath "/private/var/db/timezone"))
(allow file-write* (subpath (param "SCRATCH")))
`;

const seatbelt: Confinement = ({ toolchain, packages }, scratch, args) => ({
	command: '/usr/bin/sandbox-exec',
	args: [
		['-D', `TOOLCHAIN=${toolchain}`],
		['-D', `PACKAGES=${packages}`],
		['-D', `SCRATCH=${scratch}`],
		['-p', SEATBELT],
		[join(toolchain, 'bin/lean')],
		args(packages)
	].flat()
});

/** Windows has no command that does this. */
const CONFINEMENTS: Partial<Record<NodeJS.Platform, Confinement>> = {
	linux: bubblewrap,
	darwin: seatbelt
};

/** Lean code runs with this, and not with what the environment of the app may hold. */
function environment({ toolchain, packages }: LeanInstall, scratch: string): NodeJS.ProcessEnv {
	const { PATH, SystemRoot } = process.env;
	return {
		// `bwrap` is looked for here. Lean itself starts no other program.
		PATH,
		...(SystemRoot && { SystemRoot }),
		HOME: scratch,
		USERPROFILE: scratch,
		TMPDIR: scratch,
		TEMP: scratch,
		TMP: scratch,
		LEAN_SYSROOT: toolchain,
		LEAN_PATH: packages,
		LEAN_ABORT_ON_PANIC: '1'
	};
}

/** Lean may still have it open for a moment on Windows. Whatever stays is deleted when the app starts again. */
const discard = (folder: string) =>
	rm(folder, { recursive: true, force: true, maxRetries: 5 }).catch(console.error);

/** Does what a file from someone else could do when Lean checks it, and says what of it worked. */
const attempt = (secret: string, escaped: string) => `#eval show IO Unit from do
  let didRead ← try discard <| IO.FS.readFile ${JSON.stringify(secret)}; pure true catch _ => pure false
  let didWrite ← try IO.FS.writeFile ${JSON.stringify(escaped)} ""; pure true catch _ => pure false
  IO.println s!"read {didRead}, wrote {didWrite}"
`;

/** Whether Lean checks `source` and has nothing but `message` to say about it. */
async function says(
	install: LeanInstall,
	confinement: Confinement,
	source: string,
	message: string
): Promise<boolean> {
	const uri = 'file:///Test.lean';
	const { promise, resolve } = Promise.withResolvers<boolean>();
	const server = await startLean(install, confinement, {
		onmessage(json) {
			const { id, method, params } = JSON.parse(json);
			if (id === 0) {
				send('initialized', {});
				const textDocument = { uri, languageId: 'lean4', version: 1, text: source };
				send('textDocument/didOpen', { textDocument });
			} else if (method === 'textDocument/publishDiagnostics' && params.diagnostics.length > 0) {
				resolve(params.diagnostics.every((d: { message: string }) => d.message.trim() === message));
			}
		},
		onend: () => resolve(false)
	});
	const send = (method: string, params: object, id?: number) =>
		server.send(JSON.stringify({ jsonrpc: '2.0', id, method, params }));
	const timer = setTimeout(() => resolve(false), 20_000);
	send('initialize', { processId: null, rootUri: null, capabilities: {} }, 0);
	try {
		return await promise;
	} finally {
		clearTimeout(timer);
		server.stop();
	}
}

/**
 * The sandbox for Lean on this computer, if there is one that works. This is tried and not assumed, because
 * systems differ: a Linux may not have Bubblewrap, or may not let it do its work.
 */
export async function findConfinement(
	install: LeanInstall,
	confinement = CONFINEMENTS[process.platform]
): Promise<Confinement | undefined> {
	if (!confinement) return undefined;
	const folder = await mkdtemp(join(install.work, 'outside-'));
	const [secret, escaped] = [join(folder, 'secret'), join(folder, 'escaped')];
	try {
		await writeFile(secret, '');
		const isRefused = await says(
			install,
			confinement,
			attempt(secret, escaped),
			'read false, wrote false'
		);
		return isRefused && !existsSync(escaped) ? confinement : undefined;
	} finally {
		await discard(folder);
	}
}

/** Start a language server that knows Distill, in the sandbox if there is one. */
export async function startLean(
	install: LeanInstall,
	confinement: Confinement | undefined,
	{ onmessage, onend }: LeanServerCallbacks
): Promise<LeanServer> {
	const scratch = await mkdtemp(join(await realpath(install.work), 'server-'));
	const args = (packages: string) => ['--server', `--plugin=${join(packages, PLUGIN)}`];
	const { packages, toolchain } = install;
	const command = confinement?.(install, scratch, args) ?? {
		command: join(toolchain, 'bin', process.platform === 'win32' ? 'lean.exe' : 'lean'),
		args: args(packages)
	};
	const server = startLeanServer(
		{ ...command, cwd: scratch, env: environment(install, scratch) },
		{
			onmessage,
			onend(reason) {
				void discard(scratch);
				onend(reason);
			}
		}
	);
	return {
		send: server.send,
		stop() {
			server.stop();
			void discard(scratch);
		}
	};
}
