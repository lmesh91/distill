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
		holdPage: note('page'),
		changes: () => 0,
		filesAreSaved: note('files'),
		draftsAreWritten: note('drafts'),
		lost: async () => [],
		save: async () => assert.fail('nothing is saved'),
		askAboutLoss: async () => assert.fail('nothing is lost'),
		askToWait: async () => assert.fail('nothing takes long'),
		patience: { page: 50, files: 50 },
		...options
	};
	return { did, run: () => mayClose(all) };
}

test('the page says what it has, and files and drafts are written, before the window closes', async () => {
	const { did, run } = setup({});
	assert.equal(await run(), true);
	assert.deepEqual(did, ['page', 'files', 'drafts']);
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
				holdPage: async () => void (said = typed),
				changes: () => said,
				draftsAreWritten: async () => {
					stored = said;
					if (typed < often) said = ++typed;
				},
				lost: async () => [],
				askToWait: async () => {
					if (!patient) agreed++;
					return patient;
				}
			});
			assert.equal(await run(), true);
			assert.ok(stored === typed || agreed === 1, JSON.stringify({ often, typed, stored, agreed }));
		}
	}
	// The same with a page that says something else each time, for ever.
	let count = 0;
	let asked = 0;
	const endless = setup({ changes: () => ++count, askToWait: async () => ++asked < 3 });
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
	let asked = 0;
	const askToWait = async () => ++asked < 10;
	const slow = setup({ filesAreSaved: () => setTimeout(180), askToWait });
	assert.equal(await slow.run(), true);
	assert.ok(asked >= 2, String(asked));

	// The last words are still in the page. They are written when it says them.
	asked = 0;
	let changes = 1;
	let written = 0;
	const busy = setup({
		holdPage: async () => {
			if (changes > 1) return;
			await setTimeout(180);
			changes = 2;
		},
		changes: () => changes,
		draftsAreWritten: async () => void (written = changes),
		askToWait
	});
	assert.equal(await busy.run(), true);
	assert.ok(asked >= 2, String(asked));
	assert.equal(written, 2);

	const kinds: string[] = [];
	const never = () => new Promise(() => {});
	const given = setup({
		holdPage: never,
		filesAreSaved: never,
		askToWait: async (what) => {
			kinds.push(what);
			return false;
		}
	});
	assert.equal(await given.run(), true);
	assert.deepEqual(kinds, ['page', 'files']);
	assert.deepEqual(given.did, ['drafts']);
});
