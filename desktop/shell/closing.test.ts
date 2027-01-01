import assert from 'node:assert/strict';
import { test } from 'node:test';
import { setTimeout } from 'node:timers/promises';
import { mayClose, type ClosingOptions, type Lost } from './closing.ts';

const [one, two] = [
	{ id: 'one', title: 'One' },
	{ id: 'two', title: 'Two' }
];

function setup(options: Partial<ClosingOptions>) {
	const did: string[] = [];
	const note = (what: string) => async () => void did.push(what);
	const all: ClosingOptions = {
		holdPage: async () => (did.push('page'), 'said' as const),
		askAboutCrash: async () => assert.fail('nothing has crashed'),
		isAsking: () => false,
		changes: () => 0,
		requestsAreDone: async () => {},
		hasRequests: () => false,
		hasFailedSince: () => false,
		filesAreSaved: note('files'),
		draftsAreWritten: note('drafts'),
		lost: async () => [],
		lostWithoutFiles: () => [],
		save: async () => assert.fail('nothing is saved'),
		askAboutLoss: async () => assert.fail('nothing is lost'),
		askToWait: async () => assert.fail('nothing takes long'),
		takesLong: () => setTimeout(50),
		...options
	};
	return { did, run: () => mayClose(all) };
}

test('the page says what it has, and files and drafts are written, before the window closes', async () => {
	const { did, run } = setup({});
	assert.equal(await run(), true);
	assert.deepEqual(did, ['page', 'files', 'drafts', 'page']);
});

test('what is typed while a save takes long is written, too', async () => {
	let changes = 1;
	const written: number[] = [];
	const { run } = setup({
		changes: () => changes,
		filesAreSaved: async () => {
			if (changes < 4) changes++;
		},
		draftsAreWritten: async () => void written.push(changes)
	});
	assert.equal(await run(), true);
	assert.equal(written.at(-1), 4);
});

test('it never closes with something that is not on the disk, unless the person says so', async () => {
	// A page that goes on although it is held: once for each round, and more often than that.
	for (const often of [20, 21, 40]) {
		for (const patient of [true, false]) {
			let typed = 0;
			let said = 0;
			let stored = 0;
			let agreed = 0;
			const { run } = setup({
				holdPage: async () => ((said = typed), 'said'),
				changes: () => said,
				draftsAreWritten: async () => {
					stored = said;
					if (typed < often) said = ++typed;
				},
				lost: async () => [],
				askToWait: async () => {
					if (!patient) agreed++;
					return patient ? 'wait' : 'close';
				}
			});
			assert.equal(await run(), true);
			assert.ok(stored === typed || agreed === 1, JSON.stringify({ often, typed, stored, agreed }));
		}
	}
	// The same with a page that says something else each time, for ever.
	let count = 0;
	let asked = 0;
	const endless = setup({
		changes: () => ++count,
		askToWait: async () => (++asked < 3 ? 'wait' : 'close')
	});
	assert.equal(await endless.run(), true);
	assert.equal(asked, 3, 'only the person ends it');
});

test('what was saved in the dialog is looked at again', async () => {
	let left: Lost[] = [one];
	const { did, run } = setup({
		lost: async () => left,
		askAboutLoss: async () => 'save',
		save: async () => {
			// It is saved, and another one cannot be written now.
			left = left[0] === one ? [two] : [];
			return true;
		}
	});
	assert.equal(await run(), true);
	assert.deepEqual(left, []);
	assert.equal(did.filter((what) => what === 'drafts').length, 3);
});

test('an error is no reason to close', async () => {
	const fail = async () => {
		throw new Error('the disk is gone');
	};
	for (const what of ['holdPage', 'filesAreSaved', 'draftsAreWritten', 'lost'] as const)
		await assert.rejects(setup({ [what]: fail }).run(), /the disk is gone/, what);
	await assert.rejects(
		setup({ lost: async () => [one], askAboutLoss: async () => 'save', save: fail }).run()
	);
});

test('text that cannot be kept is saved, given up, or stays open, for every document', async () => {
	for (const [choice, closes] of [
		['cancel', false],
		['discard', true],
		['save', true]
	] as const) {
		let left: Lost[] = [one, two];
		const asked: Lost[][] = [];
		const { run } = setup({
			lost: async () => left,
			askAboutLoss: async (lost) => {
				asked.push(lost);
				return choice;
			},
			save: async (id) => {
				left = left.filter((document) => document.id !== id);
				return true;
			}
		});
		assert.equal(await run(), closes, choice);
		assert.deepEqual(asked, [[one, two]], 'both are named, once');
		assert.deepEqual(left, choice === 'save' ? [] : [one, two]);
	}
	// The person closes the dialog that asks for a place.
	const { run } = setup({
		lost: async () => [one],
		askAboutLoss: async () => 'save',
		save: async () => false
	});
	assert.equal(await run(), false);
});

test('a slow disk or page is waited for as long as the person wants', async () => {
	// It is done when the person has waited twice, however fast this computer is.
	let asked = 0;
	let done = Promise.withResolvers<void>();
	const askToWait = async () => {
		if (++asked === 2) done.resolve();
		return 'wait' as const;
	};
	const slow = setup({ filesAreSaved: () => done.promise, askToWait });
	assert.equal(await slow.run(), true);
	assert.ok(asked >= 2, String(asked));

	// The last words are still in the page. They are written when it says them.
	asked = 0;
	done = Promise.withResolvers();
	let changes = 1;
	let written = 0;
	const busy = setup({
		holdPage: async () => {
			if (changes > 1) return 'said';
			await done.promise;
			changes = 2;
			return 'said';
		},
		changes: () => changes,
		draftsAreWritten: async () => void (written = changes),
		askToWait
	});
	assert.equal(await busy.run(), true);
	assert.ok(asked >= 2, String(asked));
	assert.equal(written, 2);

	const kinds: string[] = [];
	const never = () => new Promise<never>(() => {});
	const given = setup({
		holdPage: never,
		filesAreSaved: never,
		askToWait: async (what) => {
			kinds.push(what);
			return 'close';
		}
	});
	assert.equal(await given.run(), true);
	assert.deepEqual(kinds, ['page', 'files']);
	// A draft is a file, too.
	assert.deepEqual(given.did, []);
});

test('whatever hangs, the person can go back or close', async () => {
	const never = () => new Promise<never>(() => {});
	for (const what of ['holdPage', 'filesAreSaved', 'draftsAreWritten', 'lost', 'save'] as const)
		for (const choice of ['stay', 'close'] as const) {
			const asked: string[] = [];
			const { run } = setup({
				lost: async () => (what === 'save' ? [one] : []),
				[what]: never,
				// Nobody knows what is in the file, and there is no draft.
				lostWithoutFiles: () => [two],
				askToWait: async () => (asked.push('wait'), choice),
				askAboutLoss: async ([{ id }]) => (
					asked.push(id),
					what === 'save' && id === 'one' ? 'save' : 'discard'
				)
			});
			assert.equal(await run(), choice === 'close', `${what} ${choice}`);
			const isAboutFiles = what !== 'holdPage' && choice === 'close';
			assert.equal(asked.includes('two'), isAboutFiles, `${what}: ${asked}`);
		}
});

test('the question goes away when the answer comes, and then it does not matter', async () => {
	let isSettled = false;
	const answer = Promise.withResolvers<'said'>();
	const { run } = setup({
		holdPage: () => answer.promise,
		askToWait: (_what, signal) =>
			new Promise((resolve) => {
				answer.resolve('said');
				signal.addEventListener('abort', () => {
					isSettled = true;
					resolve('stay');
				});
			})
	});
	assert.equal(await run(), true);
	assert.ok(isSettled);
});

test('in every order of events, it closes only with what is on the disk or what the person gives up', async () => {
	const seeds = Number(process.env.SEEDS ?? 300);
	for (let seed = 1; seed <= seeds; seed++) {
		let state = seed;
		const random = (n: number) => {
			state = (Math.imul(state, 1103515245) + 12345) >>> 0;
			return (state >>> 16) % n;
		};
		/** What the page shows, what it has said, and what is in the draft. Each a number that grows. */
		let [shown, said, stored] = [1, 0, 0];
		let [isGone, hasSaid] = [false, false];
		/** What the person agrees to lose: what the page has not said, or everything that is not stored. */
		let agreed: 'nothing' | 'last words' | 'all' = 'nothing';
		const happened: string[] = [];
		const maybe = async (what: string, act: () => void) => {
			happened.push(what);
			if (random(6) === 0) shown++;
			if (random(12) === 0) await setTimeout(random(12));
			if (random(30) === 0) await new Promise(() => {});
			if (random(40) === 0) throw new Error('broken');
			act();
			// It is not held as it should be.
			if (random(10) === 0) said = ++shown;
		};
		const lost = () => (stored < said ? [one] : []);
		const { run } = setup({
			takesLong: () => setTimeout(4),
			holdPage: async () => {
				if (isGone) return 'gone';
				await maybe('hold', () => {
					said = shown;
					hasSaid = true;
				});
				if (random(15) === 0) isGone = true;
				return isGone && random(2) ? 'gone' : 'said';
			},
			askAboutCrash: async () => {
				const choice = (['stay', 'close'] as const)[random(2)];
				happened.push(`crash: ${choice}`);
				assert.ok(!hasSaid);
				// Only the last words, which nobody else has.
				if (choice === 'close') agreed = 'last words';
				return choice;
			},
			changes: () => said,
			filesAreSaved: () => maybe('files', () => {}),
			draftsAreWritten: () => maybe('drafts', () => random(4) > 0 && (stored = said)),
			lost: async () => (await maybe('lost', () => {}), lost()),
			lostWithoutFiles: lost,
			save: async () => (await maybe('save', () => (stored = said)), random(5) > 0),
			askToWait: async (what) => {
				const choice = (['wait', 'stay', 'close'] as const)[random(3)];
				happened.push(`${what}: ${choice}`);
				if (choice === 'close' && what === 'page') agreed = 'last words';
				return choice;
			},
			askAboutLoss: async () => {
				const choice = (['save', 'cancel', 'discard'] as const)[random(3)];
				happened.push(choice);
				if (choice === 'discard') agreed = 'all';
				return choice;
			}
		});
		const closes = await run().catch(() => false);
		if (!closes || (agreed as string) === 'all') continue;
		const all = `seed ${seed}: ${happened.join(', ')}`;
		assert.ok(stored >= said, all);
		if (agreed === 'nothing') assert.ok(hasSaid, all);
	}
});

test('a page that crashes before it has said its last words is not taken for one that has none', async () => {
	for (const choice of ['stay', 'close'] as const) {
		let asked = 0;
		const { run } = setup({
			holdPage: () => setTimeout(5, 'gone' as const),
			askAboutCrash: async () => (asked++, choice)
		});
		assert.equal(await run(), choice === 'close');
		assert.equal(asked, 1);
	}
	// It had said everything, and was held since.
	let held = 0;
	const after = setup({ holdPage: async () => (held++ ? 'gone' : 'said') });
	assert.equal(await after.run(), true);
});

test('the page has its own patience, and the files have another', async () => {
	const waitedFor: string[] = [];
	const { did, run } = setup({
		takesLong: async (what) => {
			waitedFor.push(what);
			return new Promise(() => {});
		}
	});
	assert.equal(await run(), true);
	// What has been asked for, the files, the drafts, and what would be lost
	assert.deepEqual(waitedFor, ['page', 'files', 'files', 'files', 'files', 'page']);
	assert.deepEqual(did, ['page', 'files', 'drafts', 'page']);
});

test('a page that has not heard the question is asked again', async () => {
	let held = 0;
	const { run } = setup({
		holdPage: () => (held++ ? Promise.resolve('said') : new Promise(() => {})),
		askToWait: async () => 'wait'
	});
	assert.equal(await run(), true);
});

test('nobody is told that saving takes long while they choose where to save', async () => {
	let left = [one];
	let isAsking = false;
	let times = 0;
	const chosen = Promise.withResolvers<void>();
	const { run } = setup({
		// It takes long three times while they choose, and never otherwise.
		async takesLong() {
			if (!isAsking) return new Promise(() => {});
			if (++times === 3) chosen.resolve();
			if (times >= 3) return new Promise(() => {});
		},
		lost: async () => left,
		askAboutLoss: async () => 'save',
		isAsking: () => isAsking,
		async save() {
			isAsking = true;
			await chosen.promise;
			isAsking = false;
			left = [];
			return true;
		}
	});
	assert.equal(await run(), true);
});

test('what the person has asked for comes first, and the window stays open if it is not done', async () => {
	for (const isDone of [true, false]) {
		let failedAt = -Infinity;
		const { did, run } = setup({
			async requestsAreDone() {
				did.push('request');
				if (!isDone) failedAt = performance.now();
			},
			hasFailedSince: (time) => failedAt >= time
		});
		assert.equal(await run(), isDone);
		// If not, nothing else is asked.
		const rest = isDone ? ['files', 'drafts', 'page'] : [];
		assert.deepEqual(did, ['page', 'request', ...rest]);
	}
});

test('something that the person asks for at the last moment is waited for, too', async () => {
	let isLate = true;
	let rounds = 0;
	const { run } = setup({
		requestsAreDone: async () => {
			if (++rounds > 1) isLate = false;
		},
		hasRequests: () => isLate
	});
	assert.equal(await run(), true);
	assert.equal(rounds, 2);
});

test('a request that fails while the page is asked keeps the window open', async () => {
	let failedAt = -Infinity;
	const { run } = setup({
		holdPage: async () => ((failedAt = performance.now()), 'said'),
		hasFailedSince: (time) => failedAt >= time
	});
	assert.equal(await run(), false);
});

test('who has given up on the files closes, whatever comes out of them', async () => {
	let asked = 0;
	let failedAt = -Infinity;
	const { run } = setup({
		requestsAreDone: () => new Promise(() => {}),
		hasRequests: () => true,
		hasFailedSince: (time) => failedAt >= time,
		askToWait: async () => (asked++, (failedAt = performance.now()), 'close')
	});
	assert.equal(await run(), true);
	assert.equal(asked, 1);
});

test('a request that fails while drafts are written keeps the window open, too', async () => {
	let failedAt = -Infinity;
	const { run } = setup({
		draftsAreWritten: async () => void (failedAt = performance.now()),
		hasFailedSince: (time) => failedAt >= time
	});
	assert.equal(await run(), false);
});
