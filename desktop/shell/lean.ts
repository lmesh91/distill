import { execFile } from 'node:child_process';
import { existsSync } from 'node:fs';
import { mkdtemp, realpath, rm, writeFile } from 'node:fs/promises';
import { delimiter, isAbsolute, join } from 'node:path';
import { promisify } from 'node:util';
import {
	SERVER_OPTIONS,
	startLeanServer,
	type LeanCommand,
	type LeanServer,
	type LeanServerCallbacks
} from '../../relay/leanServer.ts';
import { sandboxArgs } from '../../src/lib/server/leanSandbox.ts';
import { memoryOfAll, memoryOption, type Limits } from './limits.ts';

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
	args: (packages: string) => string[],
	limits?: Limits
) => LeanCommand | undefined;

const TIME_ZONE = '/etc/localtime';
const megabyte = 1024 * 1024;

const findProgram = (name: string) =>
	(process.env.PATH ?? '')
		.split(delimiter)
		.filter(isAbsolute)
		.map((folder) => join(folder, name))
		.find(existsSync);

/** The same sandbox that the site has for submissions, without its limits on memory and time. */
const bubblewrap: Confinement = ({ toolchain, packages }, _scratch, args) => {
	const command = findProgram('bwrap');
	return (
		(command && {
			command,
			args: sandboxArgs(
				{ toolchain, imports: [packages] },
				{
					command: ['/toolchain/bin/lean', ...args('/imports/0')],
					memory: 64 * megabyte,
					// Lean's language server does not start without the time zone.
					readOnly: existsSync(TIME_ZONE) ? [[TIME_ZONE, TIME_ZONE]] : []
				}
			),
			cwd: '/',
			// Lean can read these of Bubblewrap itself.
			env: {}
		}) ||
		undefined
	);
};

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

const seatbelt: Confinement = (install, scratch, args) => ({
	command: '/usr/bin/sandbox-exec',
	args: [
		['-D', `TOOLCHAIN=${install.toolchain}`],
		['-D', `PACKAGES=${install.packages}`],
		['-D', `SCRATCH=${scratch}`],
		['-p', SEATBELT],
		[join(install.toolchain, 'bin/lean')],
		args(install.packages)
	].flat(),
	cwd: scratch,
	env: environment(install, scratch)
});

/** Windows has no command for this, so Distill brings one: `confine/confine.c`. */
export const confineProgram = ({ toolchain }: Pick<LeanInstall, 'toolchain'>) =>
	join(toolchain, '../confine.exe');

const appContainer: Confinement = (install, scratch, args, limits) => {
	const command = confineProgram(install);
	if (!existsSync(command)) return undefined;
	return {
		command,
		args: [
			['run', '--write', scratch],
			limits ? ['--memory', String(memoryOfAll(limits))] : [],
			['--', leanOf(install)],
			args(install.packages)
		].flat(),
		cwd: scratch,
		env: environment(install, scratch)
	};
};

const CONFINEMENTS: Partial<Record<NodeJS.Platform, Confinement>> = {
	linux: bubblewrap,
	darwin: seatbelt,
	win32: appContainer
};

/**
 * What a sandbox needs before Lean can run in it. On Windows every file says who may read it, so Lean's files have to
 * name the sandbox. That takes a while, and is done once. `again` does it in any case: an update may have brought files
 * that do not say it.
 */
const PREPARATIONS: Partial<
	Record<NodeJS.Platform, (install: LeanInstall, again: boolean) => Promise<unknown>>
> = {
	async win32(install, again) {
		const command = confineProgram(install);
		if (!existsSync(command)) return;
		const folders = [install.toolchain, install.packages];
		await promisify(execFile)(command, ['allow', ...(again ? ['--again'] : []), ...folders], {
			windowsHide: true,
			timeout: 300_000
		});
	}
};

const leanOf = ({ toolchain }: LeanInstall) =>
	join(toolchain, 'bin', process.platform === 'win32' ? 'lean.exe' : 'lean');

/** Whether everything is there that Lean needs to start. */
export const isComplete = (install: LeanInstall) =>
	[leanOf(install), join(install.packages, PLUGIN), join(install.packages, 'Distill.olean')].every(
		existsSync
	);

/** Lean code runs with this, and not with what the environment of the app may hold. */
function environment({ toolchain, packages }: LeanInstall, scratch: string): NodeJS.ProcessEnv {
	const { SystemRoot, LOCALAPPDATA } = process.env;
	return {
		...(SystemRoot && { SystemRoot }),
		// Windows works out from this where the sandbox has its own folder.
		...(LOCALAPPDATA && { LOCALAPPDATA }),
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

/** What Lean says about `source`. Nothing if it ends, and `slow` if it takes too long. */
async function whatLeanSays(
	install: LeanInstall,
	confinement: Confinement,
	source: string,
	timeout: number
): Promise<string[] | 'slow' | undefined> {
	const uri = 'file:///Test.lean';
	const { promise, resolve } = Promise.withResolvers<string[] | 'slow' | undefined>();
	const server = await startLean(install, confinement, {
		onmessage(json) {
			const { id, method, params } = JSON.parse(json);
			if (method === undefined && id === 0) {
				send('initialized', {});
				const textDocument = { uri, languageId: 'lean4', version: 1, text: source };
				send('textDocument/didOpen', { textDocument });
			} else if (method === 'textDocument/publishDiagnostics' && params.diagnostics.length > 0) {
				resolve(params.diagnostics.map((d: { message: string }) => d.message.trim()));
			}
		},
		onend: () => resolve(undefined)
	});
	if (!server) return undefined;
	const send = (method: string, params: object, id?: number) =>
		server.send(JSON.stringify({ jsonrpc: '2.0', id, method, params }));
	const timer = setTimeout(() => resolve('slow'), timeout);
	send('initialize', { processId: null, rootUri: null, capabilities: {} }, 0);
	try {
		return await promise;
	} finally {
		clearTimeout(timer);
		server.stop();
	}
}

/**
 * The sandbox for Lean on this computer, `none` if there is none that works, and `unknown` if that was not to be found
 * out in time. This is tried and not assumed, because systems differ: a Linux may not have Bubblewrap, or may not let
 * it do its work.
 */
export async function findConfinement(
	install: LeanInstall,
	{
		confinement = CONFINEMENTS[process.platform],
		prepare = PREPARATIONS[process.platform],
		// The first start after installing can be slow, above all if a virus scanner reads every part of Lean.
		timeouts = [20_000, 90_000]
	} = {}
): Promise<Confinement | 'none' | 'unknown'> {
	if (!confinement) return 'none';
	const folder = await mkdtemp(join(install.work, 'outside-'));
	const [secret, escaped] = [join(folder, 'secret'), join(folder, 'escaped')];
	try {
		await writeFile(secret, '');
		for (const again of prepare ? [false, true] : [false]) {
			await prepare?.(install, again);
			let said: Awaited<ReturnType<typeof whatLeanSays>> = 'slow';
			for (const timeout of timeouts)
				if (said === 'slow')
					said = await whatLeanSays(install, confinement, attempt(secret, escaped), timeout);
			if (said === 'slow') return 'unknown';
			const isRefused = said?.length === 1 && said[0] === 'read false, wrote false';
			if (isRefused && !existsSync(escaped)) return confinement;
			// It has got out. Otherwise Lean may have missed something that it needs.
			if (existsSync(escaped) || said?.some((text) => text.includes('true'))) return 'none';
		}
		return 'none';
	} catch (error) {
		console.error('The sandbox for Lean cannot be set up', error);
		// Ended because it took too long, so another try can work.
		return (error as { killed?: boolean }).killed ? 'unknown' : 'none';
	} finally {
		await discard(folder);
	}
}

/** Start a language server that knows Distill, in a sandbox if one is given. Nothing if there is no such sandbox. */
export async function startLean(
	install: LeanInstall,
	confinement: Confinement | undefined,
	{ onmessage, onend, onoutput }: LeanServerCallbacks,
	limits?: Limits
): Promise<LeanServer | undefined> {
	const scratch = await mkdtemp(join(await realpath(install.work), 'server-'));
	const args = (packages: string) =>
		[
			'--server',
			SERVER_OPTIONS,
			limits ? memoryOption(limits) : [],
			`--plugin=${join(packages, PLUGIN)}`
		].flat();
	const command = confinement
		? confinement(install, scratch, args, limits)
		: {
				command: leanOf(install),
				args: args(install.packages),
				cwd: scratch,
				env: environment(install, scratch)
			};
	if (!command) {
		await discard(scratch);
		return undefined;
	}
	const server = startLeanServer(
		{ ...command, isGroup: true },
		{
			onmessage,
			onoutput,
			onend(reason) {
				void discard(scratch);
				onend(reason);
			}
		}
	);
	return {
		pid: server.pid,
		send: server.send,
		stop() {
			server.stop();
			void discard(scratch);
		}
	};
}
