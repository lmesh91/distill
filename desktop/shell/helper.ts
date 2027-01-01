import { carryOut } from './files.ts';

/** The process that `files.ts` speaks to. Electron starts it with a port, and a test starts it with Node. */
type Port = {
	on(name: 'message', run: (event: { data: unknown }) => void): void;
	postMessage(m: unknown): void;
};
const port = (process as unknown as { parentPort?: Port }).parentPort;
type Call = Parameters<typeof carryOut>[0];

if (port) port.on('message', async ({ data }) => port.postMessage(await carryOut(data as Call)));
else process.on('message', async (call) => process.send?.(await carryOut(call as Call)));
