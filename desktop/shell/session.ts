import type { MessagePortMain } from 'electron';
import type { LeanServer } from '../../relay/leanServer.ts';
import type { FromPage, ToPage } from './bridge.ts';
import type { createDocuments } from './documents.ts';
import { createGate } from './gate.ts';
import { findConfinement, isComplete, startLean, type LeanInstall } from './lean.ts';

/** The page puts "Disconnected:" before these. In a narrow window only the first words are seen. */
const reasons = {
	ended: 'Lean stopped',
	broken: 'Lean does not start on this computer',
	incomplete: 'a part of Distill is missing, install it again'
};

export interface SessionOptions {
	install: LeanInstall;
	documents: ReturnType<typeof createDocuments>;
	/** Whether this document may run, although nothing holds it back. */
	askToRun: (protection: 'none' | 'unknown') => Promise<boolean>;
	/** Whether the person has just chosen this document, so that the question is part of opening it. */
	isExpected: (document: string | undefined) => boolean;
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
	{ install, documents, askToRun, isExpected }: SessionOptions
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
	const sayState = () => say({ kind: 'guard', protection, isHeld: gate.isHeld() });

	const gate = createGate({
		mayRun: (document) =>
			protection === 'sandbox' ||
			(documents.isTrusted(document) &&
				(protection === 'none' || (protection === 'unknown' && isAccepted))),
		toLean: (message) => server?.send(message),
		toPage: (text) => say({ kind: 'message', text }),
		onchange() {
			sayState();
			if (gate.isHeld() && isExpected(gate.document())) void allow();
		}
	});

	async function allow() {
		if (isAsking || isOver || !gate.isHeld()) return;
		if (protection !== 'none' && protection !== 'unknown') return;
		isAsking = true;
		try {
			const document = gate.document();
			if (document === undefined || !(await askToRun(protection))) return;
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
		server?.stop();
		port.close();
	}

	function hear(message: FromPage | undefined) {
		if (message?.kind === 'message' && typeof message.text === 'string') {
			receive(message.text);
		} else if (message?.kind === 'document' && typeof message.id === 'string') {
			if (message.isOwn === true) documents.begin(message.id);
			gate.show(message.id);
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
		if (!isComplete(install)) return end(reasons.incomplete);
		const found = await confinementFor(install);
		if (isOver) return;
		protection = typeof found === 'string' ? found : 'sandbox';
		const started = await startLean(install, typeof found === 'string' ? undefined : found, {
			onmessage(text) {
				hasAnswered = true;
				say({ kind: 'message', text });
			},
			onend: () => end(hasAnswered ? reasons.ended : reasons.broken)
		});
		if (isOver || !started) return started?.stop();
		server = started;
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
