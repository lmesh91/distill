import { NoAnswer, realDisk, type Disk } from './disk.ts';
import { CannotReplace } from './write.ts';

/**
 * The files of the author are read and written in a process of their own. A drive of another computer can hang for minutes, and then so does
 * whoever has asked it, and the system does not even let that process end. Here that is a helper which can be left alone, and the app goes on
 * writing drafts, opens other files, and ends when it is closed.
 */

type Call = { id: number; name: keyof Disk; values: unknown[] };
type Failure = { message: string; code?: string; isRisk?: boolean; cause?: Failure };
type Reply = { id: number; value?: unknown; failure?: Failure };

/** The process at the other side. */
export interface Helper {
	send(call: unknown): void;
	/** Calls `hear` for each answer, and `ended` when there is no process any more. */
	listen(hear: (reply: unknown) => void, ended: () => void): void;
	kill(): void;
}

const failureOf = (error: unknown): Failure => {
	const { message, code, cause } = error as NodeJS.ErrnoException;
	return {
		message,
		code,
		isRisk: error instanceof CannotReplace,
		cause: cause === undefined ? undefined : failureOf(cause)
	};
};
function errorOf({ message, code, isRisk, cause }: Failure): Error {
	if (isRisk) return new CannotReplace(message);
	const error = new Error(message, cause && { cause: errorOf(cause) });
	return code === undefined ? error : Object.assign(error, { code });
}

/** What the helper does with a call. */
export async function carryOut({ id, name, values }: Call, disk: Disk = realDisk): Promise<Reply> {
	try {
		const what = disk[name] as (...values: unknown[]) => Promise<unknown>;
		return { id, value: await what(...values) };
	} catch (error) {
		return { id, failure: failureOf(error) };
	}
}

/** Node reads and writes at most four things at once, so a helper with four calls that hang answers nothing any more. */
const mostStuck = 3;
const mostHelpers = 4;

/** A disk whose work is done by helpers. `stuckAfter`: how long a call may take before it counts as one that hangs. */
export function createFarDisk(start: () => Helper, stuckAfter = 2000): Disk & { end(): void } {
	type Waiting = { name: string; since: number } & PromiseWithResolvers<unknown>;
	class Side {
		readonly waiting = new Map<number, Waiting>();
		readonly helper = start();
		constructor() {
			this.helper.listen(
				(reply) => this.hear(reply as Reply),
				() => this.end()
			);
		}
		hear({ id, value, failure }: Reply) {
			const call = this.waiting.get(id);
			this.waiting.delete(id);
			if (failure) call?.reject(errorOf(failure));
			else call?.resolve(value);
			// One that was left alone, and has answered everything after all
			if (this !== sides.at(-1) && this.waiting.size === 0) this.end();
		}
		stuck = () =>
			[...this.waiting.values()].filter(({ since }) => performance.now() - since > stuckAfter)
				.length;
		isWriting = () => [...this.waiting.values()].some(({ name }) => name === 'write');
		end() {
			if (sides.includes(this)) sides.splice(sides.indexOf(this), 1);
			this.helper.kill();
			for (const call of this.waiting.values()) call.reject(new NoAnswer('The helper has ended'));
			this.waiting.clear();
		}
	}
	const sides: Side[] = [];
	let count = 0;

	/** The helper for the next call. One that hangs is left alone, since a file can still be written there. */
	function side(): Side {
		const now = sides.at(-1);
		if (now && now.stuck() < mostStuck) return now;
		if (sides.length >= mostHelpers) {
			const idle = sides.find((side) => !side.isWriting());
			if (!idle) throw new NoAnswer('Every drive hangs');
			idle.end();
		}
		const next = new Side();
		sides.push(next);
		return next;
	}

	const call =
		<Name extends keyof Disk>(name: Name) =>
		async (...values: Parameters<Disk[Name]>): Promise<Awaited<ReturnType<Disk[Name]>>> => {
			const at = side();
			const id = ++count;
			const result = Promise.withResolvers<unknown>();
			at.waiting.set(id, { name, since: performance.now(), ...result });
			at.helper.send({ id, name, values } satisfies Call);
			return result.promise as Promise<Awaited<ReturnType<Disk[Name]>>>;
		};

	return {
		// The bytes come as what the other process has made of them.
		read: async (path) => Buffer.from(await call('read')(path)),
		write: call('write'),
		remove: call('remove'),
		makeFolder: call('makeFolder'),
		move: call('move'),
		list: call('list'),
		real: call('real'),
		stamp: call('stamp'),
		end: () => [...sides].forEach((side) => side.end())
	};
}
