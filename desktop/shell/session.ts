import type { MessagePortMain } from 'electron';
import { setTimeout as setTimeoutPromise } from 'node:timers/promises';
import type { LeanServer } from '../../relay/leanServer.ts';
import type { FromPage, ToPage } from './bridge.ts';
import { createDeadlines } from './deadlines.ts';
import type { createDocuments } from './documents.ts';
import { createGate } from './gate.ts';
import { limitsHere, memoryUnder, saysTooMuch, type Limits } from './limits.ts';
import { findConfinement, isComplete, startLean, type LeanInstall } from './lean.ts';

/** The page puts "Disconnected:" before these. In a narrow window only the first words are seen. */
const reasons = {
	ended: 'Lean stopped',
	broken: 'Lean does not start on this computer',
	incomplete: 'a part of Distill is missing, install it again',
	memory: ({ memory }: Limits) =>
		`the document needs more than ${Math.round(memory / 102.4) / 10} GB of memory`,
	time: ({ time }: Limits) => `the document takes longer than ${Math.round(time / 6) / 10} minutes`
};

export interface SessionOptions {
	install: LeanInstall;
	documents: ReturnType<typeof createDocuments>;
	/** Whether this document may run, although nothing holds it back. `isOwn`: the author has written it here. */
	askToRun: (protection: 'none' | 'unknown', isOwn: boolean) => Promise<boolean>;
	/** Hears whether there is a sandbox. */
	onprotection?: (protection: 'checking' | 'sandbox' | 'none' | 'unknown') => void;
	/** How Lean is found and started. Tests have one of their own. */
	lean?: {
		isComplete: typeof isComplete;
		findConfinement: typeof findConfinement;
		start: typeof startLean;
	};
}

let confinement: ReturnType<typeof findConfinement> | undefined;

/** The sandbox is tried once, however many pages ask, and again only if that did not tell anything. */
function confinementFor(install: LeanInstall) {
	return (confinement ??= findConfinement(install).then(
		(found) => {
			if (found === 'unknown') confinement = undefined;
			return found;
		},
		(error) => {
			confinement = undefined;
			throw error;
		}
	));
}

/** One Lean for one page, for as long as the port is open. */
export function startSession(
	port: MessagePortMain,
	{
		install,
		documents,
		askToRun,
		onprotection,
		lean = { isComplete, findConfinement: confinementFor, start: startLean }
	}: SessionOptions
) {
	let protection: 'checking' | 'sandbox' | 'none' | 'unknown' = 'checking';
	let server: LeanServer | undefined;
	let isOver = false;
	let hasAnswered = false;
	let isAsking = false;
	/** The person has said that it is fine although nobody knows whether there is a sandbox. */
	let isAccepted = false;
	/** What the page has said before Lean was there. The order says which text is whose. */
	const before: FromPage[] = [];

	const say = (message: ToPage) => {
		if (!isOver) port.postMessage(message);
	};
	const sayState = () =>
		say({
			kind: 'guard',
			protection,
			isHeld: gate.isHeld(),
			isPasted: documents.originOf(gate.document()) === 'pasted'
		});

	const limits = limitsHere();
	const deadlines = createDeadlines(limits.time * 1000, () => end(reasons.time(limits)));

	/** Look at what Lean takes, often while it is at work. */
	async function watchMemory(root: number) {
		while (!isOver) {
			const memory = await memoryUnder(root).catch((error) => {
				console.error(error);
				return 0;
			});
			if (memory > limits.memory) return end(reasons.memory(limits));
			await setTimeoutPromise(deadlines.isWaiting() ? 500 : 3000, undefined, { ref: false });
		}
	}

	const gate = createGate({
		ontext: deadlines.begin,
		onclosed: deadlines.forget,
		mayRun: (document, text) =>
			protection === 'sandbox' ||
			(documents.mayRun(document, text) &&
				(protection === 'none' || (protection === 'unknown' && isAccepted))),
		toLean: (message) => server?.send(message),
		toPage: (text) => say({ kind: 'message', text }),
		onchange: sayState
	});

	async function allow() {
		if (isAsking || isOver || !gate.isHeld()) return;
		if (protection !== 'none' && protection !== 'unknown') return;
		isAsking = true;
		try {
			const document = gate.document();
			const isOwn = documents.originOf(document) === 'own';
			if (document === undefined || !(await askToRun(protection, isOwn))) return;
			isAccepted = true;
			void documents.trust(document);
			gate.review();
		} finally {
			isAsking = false;
		}
	}

	function receive(text: string) {
		if (isOver) return;
		try {
			gate.receive(text);
		} catch (error) {
			// Only a page that is not ours says something else.
			console.error(error);
			end(reasons.ended);
		}
	}

	function end(reason: string) {
		say({ kind: 'end', reason });
		close();
	}

	function close() {
		if (isOver) return;
		isOver = true;
		deadlines.stop();
		server?.stop();
		port.close();
	}

	function hear(message: FromPage | undefined) {
		if (message?.kind === 'message' && typeof message.text === 'string') {
			receive(message.text);
		} else if (message?.kind === 'document' && typeof message.id === 'string') {
			if (message.isOwn === true) documents.begin(message.id);
			gate.show(message.id);
		} else if (message?.kind === 'pasted') {
			const { id, from, before, after } = message;
			if ([id, before, after].every((text) => typeof text === 'string'))
				documents.paste(id, from, before, after);
		} else if (message?.kind === 'allow') void allow();
	}
	port.on('message', ({ data }) => {
		if (isOver) return;
		if (server) hear(data);
		else before.push(data);
	});
	port.on('close', close);
	port.start();

	async function start() {
		sayState();
		await documents.ready;
		if (!lean.isComplete(install)) return end(reasons.incomplete);
		const found = await lean.findConfinement(install);
		if (isOver) return;
		protection = typeof found === 'string' ? found : 'sandbox';
		onprotection?.(protection);
		let output = '';
		const started = await lean.start(
			install,
			typeof found === 'string' ? undefined : found,
			{
				onmessage(text) {
					hasAnswered = true;
					say({ kind: 'message', text });
					if (!text.includes('$/lean/fileProgress')) return;
					const { method, params } = JSON.parse(text);
					// Lean is over with it, or the process for this document has crashed (kind 2).
					const isDone = params.processing?.every((part: { kind?: number }) => part.kind === 2);
					if (method === '$/lean/fileProgress' && isDone)
						deadlines.done(params.textDocument.uri, params.textDocument.version);
				},
				onoutput(text) {
					output = (output + text).slice(-500);
					if (saysTooMuch(output)) end(reasons.memory(limits));
				},
				onend: () => end(hasAnswered ? reasons.ended : reasons.broken)
			},
			limits
		);
		if (isOver) return started?.stop();
		// What keeps Lean apart can be gone since it was found.
		if (!started) return end(reasons.broken);
		server = started;
		if (started.pid !== undefined) void watchMemory(started.pid);
		sayState();
		before.splice(0).forEach(hear);
	}
	start().catch((error) => {
		console.error(error);
		end(reasons.broken);
	});

	return { close };
}
export type Session = ReturnType<typeof startSession>;
