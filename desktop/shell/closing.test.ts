import assert from 'node:assert/strict';
import { test } from 'node:test';
import { setTimeout } from 'node:timers/promises';
import { mayClose, type ClosingOptions } from './closing.ts';

function setup(options: Partial<ClosingOptions>) {
	const did: string[] = [];
	const all: ClosingOptions = {
		askPage: async (what) => {
			did.push(what);
			return { draftId: 'open', isInFile: what === 'save' };
		},
		filesAreSaved: async () => void did.push('files'),
		writeDrafts: async () => [],
		askAboutLoss: async () => assert.fail('nothing is lost'),
		askToWait: async () => assert.fail('nothing takes long'),
		patience: { page: 50, files: 50 },
		...options
	};
	return { did, run: () => mayClose(all) };
}

test('the page writes down what it has, and files are saved, before the window closes', async () => {
	const { did, run } = setup({});
	assert.equal(await run(), true);
	assert.deepEqual(did, ['keep', 'files']);
});

test('text that cannot be kept is saved, given up, or stays open', async () => {
	for (const [choice, closes] of [
		['cancel', false],
		['discard', true],
		['save', true]
	] as const) {
		const { did, run } = setup({
			writeDrafts: async () => ['open'],
			askAboutLoss: async () => choice
		});
		assert.equal(await run(), closes, choice);
		assert.equal(did.includes('save'), choice === 'save');
	}
	// The person closes the dialog that asks for a place.
	const { run } = setup({
		writeDrafts: async () => ['open'],
		askAboutLoss: async () => 'save',
		askPage: async () => ({ draftId: 'open', isInFile: false })
	});
	assert.equal(await run(), false);
});

test('nobody is asked about a document that is in its file, but about the other ones', async () => {
	const askPage = async () => ({ draftId: 'open', isInFile: true });
	assert.equal(await setup({ writeDrafts: async () => ['open'], askPage }).run(), true);
	// One that is lost is enough, whether or not the open one has a draft.
	for (const unwritten of [['other'], ['open', 'other']]) {
		const { run } = setup({
			writeDrafts: async () => unwritten,
			askPage,
			askAboutLoss: async (whose) => {
				assert.equal(whose, 'others');
				return 'cancel';
			}
		});
		assert.equal(await run(), false);
	}
});

test('after the open document is saved, the person still hears of the others', async () => {
	const asked: string[] = [];
	const { run } = setup({
		writeDrafts: async () => ['open', 'other'],
		askAboutLoss: async (whose) => {
			asked.push(whose);
			return whose === 'open' ? 'save' : 'cancel';
		}
	});
	assert.equal(await run(), false);
	assert.deepEqual(asked, ['open', 'others']);
});

test('a slow disk is waited for as long as the person wants, and a page that hangs is not', async () => {
	let asked = 0;
	const slow = setup({
		filesAreSaved: () => setTimeout(180),
		askToWait: async () => ++asked < 10
	});
	assert.equal(await slow.run(), true);
	assert.ok(asked >= 2, String(asked));
	const given = setup({ filesAreSaved: () => new Promise(() => {}), askToWait: async () => false });
	assert.equal(await given.run(), true);
	const hanging = setup({ askPage: () => new Promise(() => {}) });
	assert.equal(await hanging.run(), true);
});
